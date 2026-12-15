"""Focused-beam and edge sensitivity of a single finite patterned panel.

This is a controlled numerical experiment. The illumination and manufacturing
inputs are stress cases, not fits to a wafer. Field amplitudes use the same
phase convention and admission factors as wafer_fdtd. Lengths are in nm.
"""
import argparse
import json
from pathlib import Path
from dataclasses import asdict, dataclass, replace
from time import perf_counter

import numpy as np
from masks import require
from wafer_fdtd import Run, Test, bare_wave, context, edge_fill
from wafer_runs import signals, parameters, BASE, SENSORS, bank

ROOT = Path(__file__).resolve().parents[1]


@dataclass(frozen=True)
class Exposure:
    waist: float = 3000.  # 1/e field radius of the untruncated scalar Gaussian
    shift: tuple = (0., 0.)
    truncation: float = .26  # half-width of a square in direction-cosine space
    nodes: int = 32
    blur: float = 0.
    rms: float = 0.
    correlation: float = 40.
    seed: int = 1729
    bias: float = 0.
    substep: float = 1.


def transfer(t, period, qx, qy):
    """Discrete TE and TM reflection, normalized by tangential E in air."""
    k = 2*np.pi/t.wavelength
    kd = 2*np.sin(np.pi/period)*period/t.wavelength
    x = 2*np.sin(k*t.dx*qx/2)/(kd*t.dx)
    y = 2*np.sin(k*t.dx*qy/2)/(kd*t.dx)
    n = np.hypot(x,y)
    require(np.all(n<1), "illuminating wave propagates in air")
    c = np.sqrt(1-n*n)
    ci = np.sqrt(t.film**2-n*n)
    cs = np.sqrt(t.substrate**2-n*n+0j)
    phase = lambda u: 2*np.arcsin(kd*t.dx*u/2)
    co = lambda u: np.cos(phase(u)/2)
    def reflection(a,b,d):
        ab = (a-b)/(a+b)
        bd = (b-d)/(b+d)*np.exp(2j*phase(ci)*t.grid(t.oxide))
        return (ab+bd)/(1+ab*bd)
    rs = reflection(c*co(c),ci*co(ci),cs*co(cs))
    rp = reflection(co(c)/c,co(ci)*t.film**2/ci,co(cs)*t.substrate**2/cs)
    return x,y,c,phase(c),rs,rp,c*co(c)/co(1.)


def angular(t, p, period, axis):
    """Plane-wave spectrum of a vector beam at the oxide surface.

    Transverse E points along axis at the nominal waist. Longitudinal E is
    recovered for each constituent wave from discrete transversality. The
    full incoming beam carries the same power as the unit reference plane
    wave crossing the 3.6 µm square. The reflected bare beam is confined
    strictly outside all collection windows in transverse wavevector space.
    """
    require(t.panel==3 and axis in (0,1) and p.waist>0 and p.nodes%2==0, "beam")
    x,w = np.polynomial.legendre.leggauss(p.nodes)
    q = p.truncation*x
    w *= p.truncation
    k = 2*np.pi/t.wavelength
    require(np.min(np.max(np.abs(SENSORS)*t.wavelength/t.pitch,axis=1))-.025>p.truncation,
            "exclude direct specular background")
    qx,qy = np.meshgrid(q,q)
    ex,ey,c,phase,rs,rp,flux = transfer(t,period,qx,qy)
    n = np.hypot(ex,ey)
    u,v = ex/n,ey/n
    te = -v if axis==0 else u
    radial = u if axis==0 else v
    # A(q) = pi w^2 / lambda^2 times the Gaussian. The common scale
    # cancels on normalization. The weights enter only once in the power.
    f = np.exp(-(.5*k*p.waist)**2*(qx*qx+qy*qy))
    target = (t.panel*12*t.pitch)**2
    density = (te**2+(radial/c)**2)*flux
    scale = t.wavelength**2 * np.sum(density*f*f*np.outer(w,w))
    f *= np.sqrt(target/scale)
    spectrum = f*np.outer(w,w)
    reflected = t.wavelength**2*np.sum((abs(rs*te)**2+abs(rp*radial/c)**2)*flux*f*f*np.outer(w,w))/target
    return q,spectrum,u,v,n,c,phase,te,radial,rs,rp,float(reflected)


def beam(t,p,period,axis):
    q,f,u,v,n,c,phase,te,radial,rs,rp,power = angular(t,p,period,axis)
    # Optional axial displacement of the waist, for the separate transfer
    # challenge. A common carrier phase cancels in the reported powers.
    axial=getattr(p, "defocus", 0.)
    if axial:
        on_axis=2*np.arcsin(np.sin(np.pi/period)*period*t.dx/t.wavelength)
        f=f*np.exp(1j*(phase-on_axis)*axial/t.dx)
    length = t.grid(12*t.pitch*t.panel)
    k = 2*np.pi/t.wavelength
    x0,y0 = p.shift
    loc = (np.arange(length)-length*.5)*t.dx
    mx = [np.exp(1j*k*q[:,None]*(loc + z*t.dx - x0)) for z in (0.,.5)]
    my = [np.exp(1j*k*q[:,None]*(loc + z*t.dx - y0)).T for z in (0.,.5)]
    height = t.grid(t.height)
    field = np.zeros((3,height+1,length,length),dtype='F')
    for i in range(height+1):
        inc = np.exp(1j*phase*(i-height))
        s = f*te*(inc+rs*inc.conj())
        r = f*radial*(inc+rp*inc.conj())
        field[0,i] = my[0] @ (u*r-v*s) @ mx[1]
        field[1,i] = my[1] @ (v*r+u*s) @ mx[0]
        if i<height:
            hz = np.exp(1j*phase*(i+.5-height))
            normal = f*radial*n/c*(-hz+rp*hz.conj())
            field[2,i] = my[0] @ normal @ mx[0]
    return field, power


def overlap_matrix(width,n,center):
    """Integrate a periodic 1D step function over n uniform bins exactly.

    Bin edges are represented in units of 1/(2n) of a source pixel, so the
    same deterministic geometry works even on a 20/3 nm or 2.5 nm mesh.
    Center 0 averages from the left edge to the right. Center 1 shifts the
    averaging interval by half a bin to the previous edge of a Yee cell.
    """
    from scipy.sparse import csr_matrix
    rows,columns,values=[],[],[]
    for i in range(n):
        left=(2*i-center)*width
        right=left+2*width
        for j in range(left//(2*n),(right-1)//(2*n)+1):
            span=min(right,2*n*(j+1))-max(left,2*n*j)
            rows.append(i)
            columns.append(j%width)
            values.append(span/(2*width))
    matrix=csr_matrix((values,(rows,columns)),shape=(n,width))
    require(np.max(abs(matrix.sum(axis=1)-1.))<1e-12 and
            np.max(abs(matrix.sum(axis=0)-n/width))<1e-12,"geometric overlap")
    return matrix


def geometry(t,p,return_raster=False):
    """Return edge statistics and three effective Yee contrasts in the relief.

    Blur the union of the squares and shift the threshold with a stationary
    correlated random field. The input rms is the nominal lateral displacement
    for a long straight edge to first order, not measured output roughness.
    A common seed produces a paired control with the same random background.
    """
    from scipy.ndimage import gaussian_filter
    step=round(t.pitch/p.substep)
    require(0<p.substep<=t.dx and abs(step*p.substep-t.pitch)<1e-7,"geometry grid")
    mask=np.repeat(np.repeat(t.pixels().astype('f'), step, axis=0), step, axis=1)
    width=mask.shape[0]
    if p.blur:
        signal=gaussian_filter(mask,p.blur/p.substep,mode="constant")
        normal=p.bias
        if p.rms:
            noise=np.random.default_rng(p.seed).standard_normal(mask.shape,dtype=np.float32)
            # A Gaussian filter with std L/sqrt(2) gives correlation exp(-d²/(2L²)).
            gaussian_filter(noise,p.correlation/(np.sqrt(2)*p.substep),mode='wrap',output=noise)
            noise-=noise.mean(dtype='d')
            noise*=p.rms/noise.std(dtype='d')
            normal+=noise
        # For a Gaussian-blurred half-plane the response at distance d
        # outward from the edge is Phi(-d/sigma). Its linearization can
        # leave [0,1] and create islands even in a clear region. Use the
        # full response for a displacement field in nm.
        from scipy.special import ndtr
        base=ndtr(-normal/p.blur)
        require(np.min(base)>0 and np.max(base)<1,"threshold bounds")
        printed=signal>=base
    else:
        require(p.rms==0 and abs(p.bias)<50, "square bias")
        if p.bias:
            from scipy.ndimage import maximum_filter,minimum_filter
            count=round(abs(p.bias)/p.substep)
            require(abs(count*p.substep-abs(p.bias))<1e-7, "bias grid")
            fun=maximum_filter if p.bias>0 else minimum_filter
            printed=fun(mask,2*count+1,mode="constant")>.5
        else:
            printed=mask>.5
    changes=int((printed!=(mask>.5)).sum())
    metrics=dict(printed_area_nm2=float(printed.sum()*p.substep**2),
                 edited_area_nm2=float(changes*p.substep**2))
    if p.blur:
        metrics["threshold"]="normal-cdf"
        # Diagnostic only. Mark every changed raster pixel farther than
        # 25 nm in the Chebyshev metric from the design boundary. The
        # 1 nm lattice has four 25 by 25 nm tiles along a nominal cell.
        if step==100 and p.substep==1.:
            from scipy.ndimage import maximum_filter,minimum_filter
            design=np.repeat(np.repeat(t.pixels().astype('u1'),4,axis=0),4,axis=1)
            high=maximum_filter(design,3,mode="constant")
            low=minimum_filter(design,3,mode="constant")
            delta=(printed!=(mask>.5)).reshape(width//25,25,width//25,25)
            by_tile=delta.sum(axis=(1,3))
            metrics['remote_nm2']=int(by_tile[low==high].sum())
    if return_raster:
        return printed,metrics
    n=t.grid(max(t.panel,1)*12*t.pitch)
    cell=overlap_matrix(width,n,0)
    edge=overlap_matrix(width,n,1)
    # Along each edge use a harmonic mean in its own direction and
    # an arithmetic mean in the other. D_z is parallel to the sidewall.
    # The two other components use only the half volumes at top and bottom.
    density=1.+(1/t.ridge**2-1)*printed.astype('f')
    x=(edge@(1/(cell@density.T)).T-1)/(t.ridge**2-1)
    y=((edge@(1/(cell@density)).T).T-1)/(t.ridge**2-1)
    z=(edge@(edge@printed).T).T
    fill=np.stack([x,y,z],axis=-1).astype('f')
    require(abs(z.sum()*t.dx**2-metrics['printed_area_nm2']) < 1e-5,"fill area")
    fill[abs(fill)<1e-12]=0
    return np.clip(fill,0,1),metrics

def controls():
    # An unperturbed subpixel description must reduce to the original
    # homogeneous-volume update, including the half-cells on straight edges.
    for dx in (10.,20/3,5.,4.,2.5):
        t=replace(BASE,dx=dx)
        blocks=np.kron(t.pixels(),np.ones((t.grid(t.pitch),)*2,bool))
        expected=edge_fill(blocks)[...,:3]
        actual,stats=geometry(t,Exposure())
        require(np.max(abs(actual-expected))<1e-7,"aligned fill")
        require(stats['printed_area_nm2']==270000 and stats['edited_area_nm2']==0,"aligned area")
    for dx in (10.,5.):
        t=replace(BASE,panel=3,dx=dx)
        period=t.samples*int(np.ceil(t.wavelength/(t.dx*t.samples*t.cfl)))
        v=transfer(t,period,0.,0.)
        ref=bare_wave(t,t.grid(1200.),t.grid(600.),period,t.wavelength/period/t.dx)[2]
        require(max(abs(v[4]-ref),abs(v[5]-ref))<1e-12,"normal Fresnel transfer")
    # Doubling the illumination quadrature and adding a beam offset should
    # recover the same complex incident plus reflected field on every edge.
    t=replace(BASE,panel=3)
    p=Exposure(shift=(150.,-100.))
    a,p1=beam(t,p,120,0)
    b,p2=beam(t,replace(p,nodes=64),120,0)
    err=np.max(np.abs(a-b))
    require(err<3e-6 and abs(p1-p2)<1e-9,"illumination quadrature")
    print("aligned fill, Fresnel and beam quadrature",err,abs(p1-p2),flush=True)
    for name in ("cleanA","hole0","hole4","hole8"):
        t=dict(bank())[name]
        f,stats=geometry(t,Exposure(blur=8.,rms=2.))
        print("rough",name,stats,flush=True)


def exposures():
    base=Exposure()
    yield 'flat',replace(base,waist=0.)
    yield 'beam',base
    yield 'move',replace(base,shift=(150.,-100.))
    yield 'round',replace(base,blur=8.)
    yield 'rough',replace(base,blur=8.,rms=2.)
    yield 'moved',replace(base,blur=8.,rms=2.,shift=(150.,-100.))
    yield 'other',replace(base,blur=8.,rms=2.,seed=2701)
    yield 'trial',replace(base,blur=8.,rms=2.,seed=7823,shift=(-105.,135.))
    yield 'minus',replace(base,waist=0.,bias=-2.)
    yield 'plus',replace(base,waist=0.,bias=2.)


def simulate(file,ctx,label,t,p,maps=False):
    clock=perf_counter()
    focus=bool(p.waist)
    f,features=geometry(t,p) if p.rms or p.blur or p.bias else (None,None)
    run=Run(t,ctx,custom_fill=f,profiled=focus)
    print("begin",file.stem,run.metrics(),flush=True)
    windows=[21,32,42] if t.panel else [18,36,56,76]
    report=dict(id=label,parameters=parameters(t),exposure=asdict(p),geometry=features,
                simulation=run.metrics(),interval=6,cycles=windows,device=run.device,
                outputs=[],bare_beam=[])
    for axis in (0,1):
        if focus:
            field,background=beam(t,p,run.period,axis)
            run.set_profile(field)
            report['bare_beam'].append(background)
            del field
        series=[]
        for end,a in run.excite(axis,windows,length=6):
            last=end==windows[-1]
            item=signals(run,axis,a,last)
            series.append(item)
            key="counts" if t.panel else "monitor"
            print("check",file.stem,axis,end,round(item[key][1]*1e6,7),
                  "ppm",round(perf_counter()-clock,1),flush=True)
            if last and maps:
                cube=a[:,:-1].copy()
                if focus:
                    cube+=run.profile
                else:
                    cube[axis]+=run.background[run.top:run.z0+1,None,None]
                np.savez_compressed(file.with_name(file.stem+f"_{axis}.npz"),total=cube)
            del a
        report['outputs'].append(series)
    tmp=file.with_suffix(".tmp")
    tmp.write_text(json.dumps(report,sort_keys=True,separators=(",",":"),allow_nan=False)+"\n",
                   encoding="utf8",newline="\n")
    tmp.replace(file)
    print("finish",file.stem,round(perf_counter()-clock,2),flush=True)


def execute():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--controls',action='store_true')
    ap.add_argument('--device',type=int,default=0)
    ap.add_argument('--dx',type=float,default=10.)
    ap.add_argument('--output',type=Path,default=ROOT/'build/focus')
    ap.add_argument('--cases',nargs='+',choices=list(dict(bank())))
    ap.add_argument('--profiles',nargs='+',choices=list(dict(exposures())))
    ap.add_argument('--maps',action='store_true')
    ap.add_argument('--resume',action='store_true')
    args=ap.parse_args()
    if args.controls:
        controls()
        return
    require(args.cases and args.profiles,"choose cases and profiles")
    ctx=context(args.device)
    args.output.mkdir(exist_ok=True,parents=True)
    for name in args.profiles:
        profile=dict(exposures())[name]
        for label in args.cases:
            target=args.output/f"{name}_{label}_{args.dx:.5f}.json"
            t=replace(dict(bank())[label],dx=args.dx)
            require((t.panel>0)==(bool(profile.waist) or name=="flat"),
                    "periodic bias or illuminated panel")
            if args.resume and target.exists():
                doc=json.loads(target.read_text(encoding='utf8'))
                require(doc['id']==label and doc['parameters']==parameters(t)
                        and doc['exposure']==json.loads(json.dumps(asdict(profile))),
                        "existing simulation arguments "+target.name)
                if profile.blur:
                    require(doc['geometry'].get('threshold')=='normal-cdf',"incompatible geometry "+target.name)
                if not args.maps or all(target.with_name(target.stem+f"_{i}.npz").exists() for i in (0,1)):
                    continue
            simulate(target,ctx,label,t,profile,args.maps)


if __name__=="__main__":
    execute()
