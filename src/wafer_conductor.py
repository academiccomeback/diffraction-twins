"""Independent optical experiment with a conducting and absorbing relief.

Use exactly the 1 nm masks from the finite sheet test. The electromagnetic
calculation omits the electrical terminals. The two Fourier rules are compared
at multiple lateral cutoffs. The z profile approximates the two tabulated
surface indices and is separately tested at different slice counts.
"""
import argparse
import csv
from dataclasses import dataclass, asdict, replace
import gc
import json
import time
from pathlib import Path

import numpy as np
from masks import require
from wafer_rcwa import (WAVELENGTH, PERIOD, OXIDE, SILICON, ORDERS, epsilon_matrix,
                        transverse_eps, coupons)
from wafer_contact import BASE_INDEX, SURFACE, UNDER, HEIGHT, FORMS, KEYS, mask, ROOT


@dataclass(frozen=True)
class Model:
    form: str="ideal"
    height: float=HEIGHT
    oxide: float=UNDER
    layers: int=11
    profile: str="n"


def indices(cfg):
    # Depth measured from the exposed ITO surface. Use midpoint slices.
    t=(np.arange(cfg.layers)+.5)/cfg.layers
    if cfg.profile=="n":
        return (1-t)*SURFACE+t*BASE_INDEX
    require(cfg.profile=="eps","interpolation profile")
    return np.sqrt((1-t)*SURFACE**2+t*BASE_INDEX**2)


def flat(cfg,oxide=OXIDE,silicon=SILICON):
    """Normal-incidence recursion independent of the Fourier eigensystem."""
    n=[1.,*indices(cfg),oxide,silicon]
    d=[0.]+[cfg.height/cfg.layers]*cfg.layers+[cfg.oxide,0.]
    r,t=0j,1.+0j
    for j in range(len(n)-2,-1,-1):
        a,b=n[j:j+2]
        z=(a-b)/(a+b)
        phase=np.exp(2j*np.pi*b*d[j+1]/WAVELENGTH)
        back=r*phase**2
        den=1+z*back
        t=t*(1+z)*phase/den
        r=(z+back)/den
    R=abs(r)**2
    T=silicon.real*abs(t)**2
    return np.array([R,T,1-R-T])


def projector(h):
    # Cell centers use the coordinates of wafer_rcwa, with origin at
    # the center of the first 100 nm cell. Integrate 1 nm bins exactly.
    r=np.arange(-2*h,2*h+1)[:,None]
    x=(np.arange(1200)+.5-50.)/PERIOD
    return np.sinc(r/PERIOD)*np.exp(-2j*np.pi*r*x)/PERIOD


def operators(picture,g,h,inverse):
    """Precompute Fourier factors for a binary relief of variable index."""
    P=projector(h)
    require(picture.shape==(1200,1200),"1 nm mask")
    cells=picture.T.astype(float)
    F=P@cells@P.T
    u,v=g.T
    def apart(a):
        return a[:,None]-a+2*h
    fill=F[apart(u),apart(v)]
    E=np.eye(len(g))
    if not inverse:
        def direct(index):
            eps=E+(index**2-1.)*fill
            return eps,np.kron(np.eye(2),eps)
        return direct

    def strip(normal,other,m):
        # Equal strips are factored only once. Group by the transverse
        # coordinate, project along the normal and invert the truncated
        # reciprocal matrix for that strip. Finally project transversely.
        stripes,j=np.unique(m.astype(bool),axis=1,return_inverse=True)
        j=j.ravel()
        groups=np.zeros((len(P),stripes.shape[1]),dtype=complex)
        for k in range(stripes.shape[1]):
            groups[:,k]=P[:,j==k].sum(1)
        phase=P@stripes
        vec=np.arange(2*h+1)
        slab=phase[apart(vec)].transpose(2,0,1)
        I=np.eye(2*h+1)
        order=apart(other)
        def compute(n):
            r=np.linalg.inv(I+(1/n**2-1.)*slab)
            # Project the contrast. This keeps unpatterned air exactly
            # equal to identity through the degenerate eigensystem.
            c=np.einsum("an,nij->aij",groups,r-I,optimize=True)
            return E+c[order,normal[:,None]+h,normal+h]
        return compute
    x=strip(u,v,cells)
    y=strip(v,u,cells.T)
    def layered(index):
        A=np.zeros((2*len(g),2*len(g)),complex)
        A[:len(g),:len(g)]=y(index)
        A[len(g):,len(g):]=x(index)
        return E+(index**2-1.)*fill,A
    return layered


def solve(picture,cfg,h,rule,oxide=OXIDE,silicon=SILICON,offsets=None):
    import grcwa
    from grcwa import rcwa
    require(rule in ("inverse","direct"),"Fourier rule")
    m=grcwa.obj((2*h+1)**2,[PERIOD,0],[0,PERIOD],1/WAVELENGTH,0.,0.,verbose=0)
    m.Add_LayerUniform(0.,1.)
    for j in range(cfg.layers):
        m.Add_LayerFourier(cfg.height/cfg.layers,None)
    m.Add_LayerUniform(cfg.oxide,oxide**2)
    m.Add_LayerUniform(0.,silicon**2)
    m.Init_Setup(Gmethod=1)
    require(m.nG==(2*h+1)**2 and not m.G[0].any(),"square truncation")
    if offsets is None:
        eps=operators(picture,m.G,h,rule=="inverse")
    else:
        require(picture.shape==(12,12)and len(offsets)==cfg.layers,"sidewall profile")
    for j,index in enumerate(indices(cfg),1):
        if offsets is None:
            z,v=eps(index)
        else:
            # Piecewise vertical slices, exact horizontal rectangle integrals.
            b=offsets[j-1]
            z=epsilon_matrix(picture,m.G,h,index,b)
            v=(transverse_eps(picture,m.G,h,index,b) if rule=="inverse"
               else np.kron(np.eye(2),z))
        kp=rcwa.MakeKPMatrix(m.omega,1,np.linalg.inv(z),m.kx,m.ky)
        m.kp_list[j]=kp
        m.q_list[j],m.phi_list[j]=rcwa.SolveLayerEigensystem(m.omega,m.kx,m.ky,kp,v)
        del v,z
    last=len(m.q_list)-1
    s11,_,s21,_=rcwa.GetSMatrix(0,last,m.q_list,m.phi_list,m.kp_list,m.thickness_list)
    locations={tuple(g):i for i,g in enumerate(m.G)}
    pick=[locations[k]for k in ORDERS+[(0,0)]]
    def flux(j,a,b):
        return rcwa.GetZPoyntingFlux(a,b,m.omega,m.kp_list[j],m.phi_list[j],m.q_list[j],byorder=1)
    out=[]
    for p in (1.,0.):
        m.MakeExcitationPlanewave(p,0.,1-p,0.)
        r=-flux(0,m.a0,s21@m.a0)[1].real*m.normalization
        t=flux(last,s11@m.a0,m.bN)[0].real*m.normalization
        require(abs(r[pick].sum()-r.sum())<1e-8 and np.min(r)>-1e-8,
                "outgoing orders")
        R,T=r.sum(),t.sum()
        loss=1.-R-T
        require(min(R,T,loss)>-1.e-9,"passive layers")
        out.append(np.r_[r[pick],R,T,loss])
    return np.asarray(out)

def controls():
    h=4
    g=np.array(list(itertools_product(h)))
    err=0.
    n=indices(Model())[3]
    for profile,bias in [("ideal",0.),("plus",2.),("minus",-2.)]:
        for symbol,pixels in zip(KEYS,coupons()[[0,109]]):
            image=mask(symbol,profile)
            x,y=operators(image,g,h,True)(n)
            plain=epsilon_matrix(pixels,g,h,n,bias)
            alt=transverse_eps(pixels,g,h,n,bias)
            err=max(err,float(abs(x-plain).max()),float(abs(y-alt).max()))
    require(err<2e-12,"strip matrices vs analytical square integrals")
    peak=0.
    for rule in ("direct","inverse"):
        for cfg in [Model(),Model(layers=4,profile="eps"),Model(layers=1)]:
            val=solve(np.ones((1200,1200),bool),cfg,3,rule)
            peak=max(peak,float(abs(val[:,-3:]-flat(cfg)).max()))
            require(val[:,:8].max()<1e-14,"no flat film diffraction")
        z=solve(np.zeros((1200,1200),bool),Model(layers=2),3,rule)
        require(abs(z[:,-1]).max()<2e-11,"empty pattern")
    require(peak<2e-10,"graded-film reflection, transmission and absorption")
    print("Mask Fourier coefficients and planar film maximum deviation",err,peak,flush=True)
    return dict(operators=err,flat=peak,planar=flat(Model()).tolist())


def itertools_product(h):
    return ((i,j)for i in range(-h,h+1)for j in range(-h,h+1))


def cases():
    for cutoff in (7,9,11,13,15):
        for f in FORMS:
            if cutoff==15 and f not in ("ideal","plus"):continue
            yield cutoff,f,Model(form=f)
        if cutoff==9:
            for k in (1,5,21):
                yield cutoff,"depth"+str(k),Model(layers=k)
            yield cutoff,"eps",Model(profile="eps")
            for d in (-1.,1.):
                yield cutoff,"oxide"+str(int(UNDER+d)),Model(oxide=UNDER+d)
                yield cutoff,"height"+str(int(HEIGHT+d)),Model(height=HEIGHT+d)


def specs(cutoffs=None,select=None):
    for h,name,cfg in cases():
        if cutoffs and h not in cutoffs:continue
        for rule in ("direct","inverse"):
            if select and select!=rule:continue
            for label in KEYS:
                yield h,name,cfg,rule,label


def signature(h,name,cfg,rule,label):
    return dict(h=h,name=name,rule=rule,label=label,**asdict(cfg))


def filename(work,h,name,rule,label):
    return work/f"ito_{name}_{h}_{rule}_{label}.json"


def compute(work,h,name,cfg,rule,label,resume):
    key=signature(h,name,cfg,rule,label)
    dest=filename(work,h,name,rule,label)
    if resume and dest.exists():
        d=json.loads(dest.read_text("ascii"))
        require(d["setup"]==key and len(d["rows"])==2,"cached results")
        return
    t=time.monotonic()
    print("start",h,name,rule,label,flush=True)
    cells=mask(label,cfg.form)
    rows=solve(cells,cfg,h,rule)
    src=dict(setup=key,area_nm2=int(cells.sum()),rows=rows.tolist())
    temp=dest.with_suffix(".tmp")
    temp.write_text(json.dumps(src,sort_keys=True,allow_nan=False)+"\n",
                    encoding="ascii",newline="\n")
    temp.replace(dest)
    print("end",h,name,rule,label,"order",round(rows[:,1].mean()*1e6,5),
          "absorbed",round(rows[:,-1].mean(),6),"seconds",round(time.monotonic()-t,2),flush=True)
    gc.collect()


def collect(work,dest,ctrl):
    dest.mkdir(parents=True,exist_ok=True)
    data=[]
    fields=["R"+str(j)for j in range(1,9)]+["R0","reflected","entered","absorbed"]
    for h,name,cfg,rule,label in specs():
        record=json.loads(filename(work,h,name,rule,label).read_text("ascii"))
        key=signature(h,name,cfg,rule,label)
        require(record["setup"]==key and len(record["rows"])==2,"experiment "+name)
        for pol,row in zip("ps",record["rows"]):
            require(len(row)==12 and row[-1]>0.,"lossy patterned film")
            data.append(dict(**key,polarization=pol,area_nm2=record["area_nm2"],
                             **{k:f"{v:.13e}"for k,v in zip(fields,row)}))
    with (dest/"conductor.csv").open("w",encoding="ascii",newline="")as f:
        writer=csv.DictWriter(f,fieldnames=list(data[0]),lineterminator="\n")
        writer.writeheader()
        writer.writerows(data)
    (dest/"graded.json").write_text(json.dumps(ctrl,indent=2,allow_nan=False)+"\n",
                                    encoding="ascii",newline="\n")
    print("Recorded",len(data),"input polarizations.",flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("stage",choices=("solve","collect","controls","all"))
    ap.add_argument("--output",type=Path,default=ROOT/"build/wafer-rerun/tables")
    ap.add_argument("--work",type=Path,default=ROOT/"build/wafer-rerun/conductor")
    ap.add_argument("--resume",action="store_true")
    ap.add_argument("--cutoffs",nargs="+",type=int)
    ap.add_argument("--rule",choices=("direct","inverse"))
    a=ap.parse_args()
    ctrl=controls()
    if a.stage in ("solve","all"):
        a.work.mkdir(parents=True,exist_ok=True)
        for args in specs(a.cutoffs,a.rule):
            compute(a.work,*args,a.resume)
    if a.stage in ("collect","all"):
        collect(a.work,a.output,ctrl)
