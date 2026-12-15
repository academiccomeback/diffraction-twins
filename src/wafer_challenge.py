"""A fixed-library challenge at equal incident cost.

All conditions, including those that disagree with the template, are synthetic.
The decoder knows A, the local deletion and the nominal input dose. One of
nine copies has changed. A case is one shared setting, not 73,728 wafers.
See WAFER.md and results/wafer/protocol.md for the design and limitations.
"""
import argparse
from dataclasses import asdict, dataclass, replace
from pathlib import Path
import json
import numpy as np
from masks import require
from wafer_beam import Exposure, beam, geometry, exposures, simulate
from wafer_fdtd import context, edge_fill
from wafer_runs import bank, parameters
from wafer_pixels import moments, project, verify
from wafer_camera import (NEGATIVE, REPLICATES, Sensor, camera, frame_pair, pixels,
                          save as csv_save, DATA, rng)
from wafer_suite import D_PRINT, ROOT, save as json_save

N=8
DOSES=(10**9,10**10)
DELTA=25.   # prior-beam displacement in nm
PLANES=("beam","rough")
MODES=tuple(f"stress{j+1}" for j in range(N))


@dataclass(frozen=True)
class Focus(Exposure):
    # Signed propagation in nm from the beam waist to the oxide surface.
    defocus: float = 0.


@dataclass(frozen=True)
class Setting:
    tag: str
    exposure: Exposure
    ridge: float=2.
    x_fraction: float=.5
    offset: tuple=(0.,0.)
    dx: float=10.


def settings():
    for tag in PLANES:
        yield Setting(tag,dict(exposures())[tag],dx=D_PRINT)
    random=np.random.default_rng(230419)

    def levels(low,high):
        return low+(high-low)*((random.permutation(N)+.5)/N)

    # Midpoints of equal strata, independently permuted in each coordinate.
    p=np.stack([levels(*pair) for pair in (
        (1.98,2.02),(-2.,2.),(6.,10.),(1.,3.),(30.,50.),(2850.,3150.),
        (-8000.,8000.),(-150.,150.),(-150.,150.),(-.45,.45),(-.45,.45),(.45,.55))],axis=1)
    for j,name in enumerate(MODES):
        n,b,z,r,c,w,d,x,y,u,v,a=map(float,p[j])
        f=Focus(waist=w,shift=(x,y),blur=z,rms=r,correlation=c,seed=78101+j,
                bias=b,defocus=d)
        yield Setting(name,f,n,a,(u,v))


def cases(s):
    for label in NEGATIVE:
        yield label,label,s.exposure
    if s.tag in MODES:
        j=MODES.index(s.tag)
        p=s.exposure
        angle=2*np.pi*j/N
        x,y=p.shift
        yield "drift","cleanA",replace(p,shift=(float(x+DELTA*np.cos(angle)),
                                                float(y+DELTA*np.sin(angle))))
        yield "independent","cleanA",replace(p,seed=p.seed+N)


def checks():
    """Exercise the defocus sign convention and integration independently of OpenCL."""
    from wafer_beam import angular
    from wafer_beam_flux import rectangle
    t=dict(bank())["cleanA"]
    zero=Focus()
    a,b=beam(t,Exposure(),120,0)
    p=replace(zero,defocus=7000.)
    q=replace(p,defocus=-p.defocus)
    np.testing.assert_array_equal(a,beam(t,zero,120,0)[0])
    # The positive- and negative-z incident tangential spectra must be
    # conjugate. Use a second assembly at the actual staggered waist
    # plane for both axes, including the reflected contributions.
    w=12*t.panel*t.pitch
    maximum=0.
    for v in (p,q):
        for axis in (0,1):
            u,f,_,_,_,_,ph,s,r,rs,rp,_=angular(t,v,120,axis)
            g,_=beam(t,v,120,axis)
            on=2*np.arcsin(np.sin(np.pi/120)*120*t.dx/t.wavelength)
            # Field along the incident polarization at one Yee edge.
            x=(.5 if axis==0 else 0.)*t.dx
            y=(.5 if axis==1 else 0.)*t.dx
            k=2*np.pi/t.wavelength
            factors=np.exp(1j*((ph-on)*v.defocus/t.dx+k*(x*u[None,:]+y*u[:,None])))
            value=(f*factors*(s*s*(1+rs)+r*r*(1+rp))).sum()
            err=abs(g[axis,-1,t.grid(w/2),t.grid(w/2)]-value)
            maximum=max(maximum,float(err))
            require(err<1.5e-7,"defocus edge")
            w0=replace(v,nodes=64)
            h,z=beam(t,w0,120,axis)
            require(np.max(abs(h-g))<4e-6 and abs(z-b)<1e-9,"defocus quadrature")
    for s in settings():
        t=replace(t,dx=s.dx)
        u=s.exposure
        test=np.asarray([rectangle(t,u,j)for j in (0,1)])
        extra=np.asarray([rectangle(t,replace(u,nodes=64),j) for j in (0,1)])
        require(np.max(abs(test-extra))<1e-7,"beam fraction convergence")
    t=replace(t,dx=10.)
    # Only the original, in-focus fraction is used for area matching.
    require(.59268<rectangle(t,zero,0)<.59270,"incident normalization")
    print("Focus displacement and angular integration passed",maximum,flush=True)


def plain(v):
    return json.loads(json.dumps(v,allow_nan=False))


def read(path):
    return json.loads(path.read_text(encoding="utf8"))


def unit(work,ctx,s,key,label,illum):
    """Integrate every held-out site, retaining unaveraged polarizations."""
    t=replace(dict(bank())[label],dx=s.dx,ridge=s.ridge)
    name=f"{s.tag}_{key}_{s.dx:.5f}"
    sub=work/("focus" if s.tag in PLANES else "blind")
    sub.mkdir(exist_ok=True,parents=True)
    path=sub/(name+".json")
    dest=work/"readings"/(name+".json")
    maps=[sub/(name+f"_{i}.npz") for i in range(2)]
    if not (path.exists() and all(f.is_file()for f in maps)):
        simulate(path,ctx,label,t,illum,True)
    case=read(path)
    require(case["id"]==label and case["parameters"]==parameters(t)
            and case["exposure"]==plain(asdict(illum)) and case["cycles"]==[21,32,42]
            and case["interval"]==6,"challenge settings "+name)
    if illum.blur:
        require(case["geometry"].get("threshold")=="normal-cdf","threshold version "+name)
    if dest.exists():
        old=read(dest)
        require(old["case"]==case and old["setting"]==plain(asdict(s)),"changed input "+name)
        return
    if illum.blur:
        fill,stats=geometry(t,illum)
        require(case["geometry"]==stats,"perturbation statistics")
    else:
        shape=np.kron(t.pixels(),np.ones((t.grid(t.pitch),)*2,bool))
        fill=edge_fill(shape)[...,:3]
    rows=[]
    for axis in (0,1):
        with np.load(maps[axis],allow_pickle=False)as doc:
            m=moments(doc["total"],t,fill)
        err=verify(m,t,case["outputs"][axis][-1]["counts"])
        red=project(m,t,offset=s.offset)
        peak=float(np.max(abs(red-project(m,t,n=5,offset=s.offset))))
        require(peak<2e-15 and np.all(np.isfinite(red)) and np.all(red>0),"challenge quadrature")
        rows.append(dict(red=red.tolist(),reprojection=err,quadrature=peak))
        del m
    from wafer_beam_flux import rectangle
    obj=dict(case=case,setting=asdict(s),pixels=rows,
             footprint=[rectangle(t,illum,z) for z in (0,1)])
    dest.parent.mkdir(exist_ok=True,parents=True)
    tmp=dest.with_suffix(".tmp")
    tmp.write_text(json.dumps(obj,sort_keys=True,separators=(",",":"),allow_nan=False)+"\n",
                   encoding="utf8",newline="\n")
    tmp.replace(dest)
    print("projected",name,flush=True)


def collect(work,output):
    records={}
    for s in settings():
        for key,label,p in cases(s):
            name=f"{s.tag}_{key}_{s.dx:.5f}"
            obj=read(work/"readings"/(name+".json"))
            require(obj["case"]["id"]==label and obj["case"]["exposure"]==plain(asdict(p))
                    and obj["setting"]==plain(asdict(s)),"verified input "+name)
            records[s.tag+"_"+key]=obj
    require(len(records)==116,"all transfer settings")
    json_save(output/"challenge.json",records)

def flatfield(s):
    """Fixed response error on the sensor, shared by all labels and visits.

    Overlapping sites in the alternative layouts use the same residual.
    """
    from wafer_pixels import BLOCKS
    if s.tag in PLANES:
        return np.ones((9,25))
    _,j=np.unique(BLOCKS,axis=0,return_inverse=True)
    g=np.random.default_rng(49000+MODES.index(s.tag))
    response=1.+.002*g.standard_normal(int(j.max())+1)
    return response[j].reshape(9,25)


def study(archive,coarse,trials=REPLICATES):
    """Dose is fixed for a whole decision, including any reference exposure."""
    for s in settings():
        shift=s.tag in MODES
        field=flatfield(s)
        def powers(key):
            x,y=[np.asarray(r["red"])for r in archive[s.tag+"_"+key]["pixels"]]
            return (s.x_fraction*x+(1-s.x_fraction)*y)*field
        truth=np.array([powers(k)for k in NEGATIVE])
        ref=pixels(coarse,"beam" if shift else s.tag,10.)
        # Apply unmeasured response to the synthetic data. Only the
        # matched benchmark knows the resulting means. Pure illumination
        # error is independent across observations and common across sites.
        settings_sensor=Sensor(gain_sd=.005 if shift else 0.)
        def cond(description,source):
            return dict(test=s.tag+"-"+description,profile=s.tag,mesh=s.dx,
                        library=source,window="offset" if shift else "nominal")
        for total in DOSES:
            for mode,library in (("matched",truth),("transfer",ref)):
                yield from camera(truth[1:],library[1:],total,cond(mode,mode),trials,settings_sensor)
            if shift:
                for name,blank in (("before",truth[0]),("drift-before",powers("drift")),
                                   ("independent",powers("independent"))):
                    yield from frame_pair(truth[1:],ref[1:],ref[0],blank,total//2,
                                          cond(name,"beam-difference"),trials,settings_sensor)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("stage",choices=("checks","solve","collect","scores","all"))
    ap.add_argument("--work",type=Path,default=ROOT/"build/wafer-rerun")
    ap.add_argument("--output",type=Path,default=ROOT/"build/wafer-rerun/tables")
    ap.add_argument("--data",type=Path,default=DATA)
    ap.add_argument("--device",type=int,default=0)
    ap.add_argument("--sets",nargs="+",choices=PLANES+MODES)
    args=ap.parse_args()
    args.output.mkdir(exist_ok=True,parents=True)
    if args.stage in ("checks","solve","all"):
        checks()
    if args.stage in ("solve","all"):
        ctx=context(args.device)
        for s in settings():
            if args.sets and s.tag not in args.sets:continue
            for key,label,p in cases(s):
                unit(args.work,ctx,s,key,label,p)
    if args.stage in ("collect","all"):
        collect(args.work,args.output)
    if args.stage in ("scores","all"):
        src=args.output if args.stage=="all" else args.data
        csv_save(args.output/"challenge.csv",study(read(src/"challenge.json"),
                                                  read(src/"pixels.json")))


if __name__=="__main__":
    main()
