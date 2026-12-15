"""Reproduce the independent electromagnetic checks and finite camera powers.

No external data or network access is needed. A finite case is a 3 by 3
array with *one* changed site on a laterally uniform, unbounded substrate.
These are linear forward solves. Only the separate camera script samples noise.
"""
import argparse
import json
from dataclasses import asdict, replace
from pathlib import Path
from time import perf_counter

import numpy as np
from masks import require
from wafer_fdtd import Run, Test, context, direct

ROOT = Path(__file__).resolve().parents[1]
BASE = Test()
# The first four spots use the period, the last two a pitch of ten cells.
GRID = np.array([(1,0),(0,1),(1,1),(1,-1),(-1,0),(0,-1),(-1,-1),(-1,1)])
TILT = 25*np.arccos(1/16)/(2*np.pi)-6
SENSORS = np.array([(1/12,0),(0,1/12),(1/12,1/12),(1/12,-1/12),
                    (.1,0),(0,.1),(TILT,71*TILT)])
NAMES = ["x", "y", "xy", "x-y", "x10", "y10", "tilt"]
HALF_WIDTH = .018
NA = .8


def pupil(uv, n, halfwidth):
    """Gauss-Legendre product rule in transverse direction cosines."""
    x, w = np.polynomial.legendre.leggauss(n)
    offsets = np.stack(np.meshgrid(x, x),axis=-1).reshape(-1,2)
    beta = uv[:,None,:] + halfwidth * offsets
    require(np.max(np.linalg.norm(beta, axis=2)) < NA, "pupil clipping")
    return beta.reshape(-1,2), np.outer(w,w).ravel()*halfwidth**2


def signals(run, pol, a, fine):
    """Return normalized powers and independent checks of the reductions."""
    cfg=run.t
    moments=run.polarization(a, pol)
    if not cfg.panel:
        plane=run.flux_plane(a)
        di=plane[GRID[:,1],GRID[:,0]]
        phase=2*np.arcsin(np.sin(np.pi/run.period)/run.courant)
        spec=run.reflection+a[pol,-1].mean(dtype='D')*np.exp(1j*phase*(run.mon-run.z0))
        cross=a[1-pol,-1].mean(dtype='D')
        total=plane.sum()-plane[0,0]+abs(spec)**2+abs(cross)**2
        require(0 <= total <= 1+1e-6,"physical reflection")
        return dict(monitor=di.tolist(),radiated=direct(moments,cfg,pol).tolist(),
                    reflected=total,specular=abs(spec)**2+abs(cross)**2)
    # The sphere measure in direction cosines combines with the obliquity
    # factor in direct(). The reference flux is the irradiance times the
    # 3.6 um square nominal panel area. Specular bare-stack reflection falls
    # outside each window. The tilt is tested as an alternative single sensor.
    center=SENSORS*cfg.wavelength/cfg.pitch
    norm=(cfg.pitch*cfg.panel*12/cfg.wavelength)**2
    def window(n,w):
        pts,weights=pupil(center,n,w)
        return (norm*direct(moments,cfg,pol,pts).reshape(len(center),-1) @ weights).tolist()
    d=dict(centers=direct(moments,cfg,pol,center).tolist(),counts=window(5,HALF_WIDTH))
    if fine:
        d.update(check=window(7,HALF_WIDTH),narrow=window(5,HALF_WIDTH*.5),wide=window(7,.025))
    return d


def bank():
    # PML and time-step perturbations hold the entire patterned layer fixed.
    for tag,args in (
        ("empty",dict(layout="empty")),("film",dict(layout="full")),
        ("sA",dict(layout="A",ridge=1.46)),("sB",dict(layout="B",ridge=1.46)),
        ("nA",dict(layout="A")),("nB",dict(layout="B")),
        ("pmlA",dict(layout="A",pml=600.,backing=260.,air=460.)),
        ("pmlB",dict(layout="B",pml=600.,backing=260.,air=460.)),
        ("timeA",dict(layout="A",cfl=.4)),("timeB",dict(layout="B",cfl=.4)),
        ("gA",dict(layout="A",substrate=1.46+0j,ridge=1.6,wavelength=633.)),
        ("gB",dict(layout="B",substrate=1.46+0j,ridge=1.6,wavelength=633.))
    ):
        yield tag, replace(BASE, **args)
    for layout in ("A","B"):
        # Green's 300 K intrinsic silicon, linearly interpolated at 632.8 nm.
        alt=(3.879+.016444j)*.72+(3.861+.015432j)*.28
        yield "green"+layout, replace(BASE,layout=layout,substrate=alt)
        yield "nocap"+layout, replace(BASE,layout=layout,oxide=0.)
        yield "low"+layout, replace(BASE,layout=layout,ridge=1.89)
        yield "clean"+layout, replace(BASE,layout=layout,panel=3)
    for i in range(9):
        yield "hole"+str(i), replace(BASE,panel=3,fault=(2,2,i%3,i//3))
    for tag,x,y in [("addB",3,0),("dropB",4,4)]:
        yield tag, replace(BASE,panel=3,layout="B",fault=(x,y,2,2))
    for i in (0,4,8):
        yield "more"+str(i), replace(BASE,panel=3,fault=(2,2,i%3,i//3),
                                     pml=520.,air=400.,backing=240.,side_clear=680.)


def observation(test, name):
    if test.controls():
        return [18,36,56]
    if not test.panel:
        return [18,36,56,76]
    # At 10 nm keep a long baseline for the entire panel. On finer meshes
    # use a check at 42 periods and an extended hold-out at the center.
    if test.dx==10. and name[:4] not in ("beam","blur","edge","move","line","spot","film"):
        return [21,38,56]
    return [21,32,42,56] if name=="hole4" else [21,32,42]


def parameters(test):
    config=asdict(test)
    config['substrate']=[test.substrate.real,test.substrate.imag]
    return json.loads(json.dumps(config))


def simulate(path, ctx, name, dx, cfg, maps=False):
    t=perf_counter()
    test=replace(cfg,dx=dx)
    run=Run(test,ctx)
    print("begin",name,dx,run.metrics(),flush=True)
    config=parameters(test)
    windows=observation(test,name)
    report=dict(id=name,parameters=config,simulation=run.metrics(),interval=6,cycles=windows,
                device=run.device,outputs=[])
    for axis in range(1 if cfg.controls() else 2):
        series=[]
        for end,a in run.excite(axis,windows,length=6):
            last=end==windows[-1]
            s=signals(run,axis,a,last)
            series.append(s)
            key="counts" if cfg.panel else "monitor"
            print("check",name,dx,axis,end,round(s[key][1]*1e6,7),
                  "ppm",round(perf_counter()-t,1),flush=True)
            if last and maps:
                cube = a[:, :-1].copy()
                cube[axis] += run.background[run.top:run.z0+1,None,None]
                file = path.with_name(path.stem+"_"+str(axis)+".npz")
                np.savez_compressed(file,incident=run.background[run.top:run.z0+1],total=cube)
            del a
        report["outputs"].append(series)
    tmp=path.with_suffix(".tmp")
    tmp.write_text(json.dumps(report,sort_keys=True,separators=(",",":"),allow_nan=False)+"\n",
                   encoding="utf8",newline="\n")
    tmp.replace(path)
    print("finish",name,dx,round(perf_counter()-t,2),flush=True)


def execute():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--dx",type=float,required=True,help="uniform spacing in nm")
    p.add_argument("--cases",nargs="+",choices=list(dict(bank())),required=True)
    p.add_argument("--device",type=int,default=0)
    p.add_argument("--output",type=Path,default=ROOT/"build/yee")
    p.add_argument("--maps",action="store_true",help="also retain complex relief fields for plots")
    p.add_argument("--resume",action="store_true",help="skip any matching files already present")
    args=p.parse_args()
    ctx=context(args.device)
    args.output.mkdir(exist_ok=True,parents=True)
    for tag in args.cases:
        path=args.output/f"{tag}_{args.dx:.5f}.json"
        if args.resume and path.exists():
            test=replace(dict(bank())[tag],dx=args.dx)
            prior=json.loads(path.read_text(encoding='utf8'))
            require(prior['parameters']==parameters(test) and prior['cycles']==observation(test,tag)
                    and prior['id']==tag and len(prior['outputs'])==(1 if test.controls() else 2),
                    "existing file does not match "+path.name)
            if not args.maps or all(path.with_name(path.stem+"_"+str(n)+".npz").is_file()
                                    for n in range(len(prior['outputs']))):
                continue
        simulate(path,ctx,tag,args.dx,dict(bank())[tag],args.maps)


if __name__=="__main__":
    execute()
