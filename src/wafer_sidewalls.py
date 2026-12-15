"""Sidewall sensitivity of graded ITO. See results/wafer/sidewalls.md.

A square dilation of the entire drawing at a prescribed offset in each
depth band gives a union of axis-aligned prisms. The two solvers construct
their own horizontal partitions. Optical coordinates use (x,y) with the
first cell centered at (0,0). Electrical coordinates use (z,y,x) with the
first cell's upper left corner at (0,0). All lengths here are in nm.
"""
import argparse
from dataclasses import replace
import gc
import json
from pathlib import Path
from time import perf_counter

import numpy as np
from masks import require
from wafer_conductor import Model,solve,coupons
from wafer_contact import ROOT,HEIGHT,R_SHEET,KEYS,BASE,terminals

PROFILES={"plain":(0.,0.),"full":(2.,2.),"foot":(0.,2.),
          "bottom":(-2.,2.),"cap":(2.,-2.)}
RULES=("direct","inverse")


def offsets(case,layers,quantum):
    """Nearest step on a regular grid, using symmetric midpoint samples."""
    a,b=PROFILES[case]
    d=a+(b-a)*(np.arange(layers)+.5)/layers
    if not quantum:return d
    q=d/quantum
    require(np.all(np.abs(q-np.floor(q)-.5)>1.e-9),"offset ties")
    v=quantum*np.rint(q)
    require(v[0]==a and v[-1]==b and abs(v.mean()-.5*(a+b))<1.e-12,"profile")
    return v


def light_specs():
    for h in (7,9,11):
        for name in PROFILES:
            if h==11 and name not in ("plain","foot"):continue
            for label in KEYS:
                for rule in RULES:
                    yield dict(name=name,label=label,rule=rule,h=h,layers=16,quantum=.5)
    for name in ("foot","bottom","cap"):
        for label in KEYS:
            for rule in RULES:
                yield dict(name=name,label=label,rule=rule,h=9,layers=16,quantum=0.)


def light(name,label,rule,h,layers,quantum):
    b=offsets(name,layers,quantum)
    pixels=coupons()[0 if label=="A"else 109]
    require(np.array_equal(pixels.T,replace(BASE,layout=label).pixels()),"optical orientation")
    v=solve(pixels,Model(layers=layers),h,rule,offsets=b)
    require(v.shape==(2,12) and np.min(v[:,-1])>0.,"wall loss")
    return dict(offsets=b.tolist(),orders=v.tolist())


def compute(work,task,specs,fn,resume,select=None):
    work.mkdir(exist_ok=True,parents=True)
    for i,params in enumerate(specs()):
        if select is not None and not select(params):continue
        path=work/f"{task}_{i:03}.json"
        if path.exists() and resume:
            stored=json.loads(path.read_text("ascii"))
            require(stored["inputs"]==params,"saved sidewall inputs")
            continue
        print("start",task,i,params,flush=True)
        start=perf_counter()
        result=fn(**params)
        path.write_text(json.dumps({"inputs":params,"results":result},allow_nan=False)+"\n",
                        encoding="ascii",newline="\n")
        value=(float(5.e5*sum(x[1]for x in result["orders"]))
               if task=="light" else result["ohms"])
        print("done",task,i,value,"elapsed",round(perf_counter()-start,2),flush=True)
        gc.collect()


def collect(work,out):
    out.mkdir(exist_ok=True,parents=True)
    for task,specs in (("light",light_specs),("electrical",current_specs),("grade",grade_specs),
                       ("power",power_specs)):
        rows=[]
        for i,params in enumerate(specs()):
            raw=json.loads((work/f"{task}_{i:03}.json").read_text("ascii"))
            require(raw["inputs"]==params,"fixed sidewall inputs")
            rows.append(raw)
        path=out/f"sidewall_{task}.json"
        path.write_text(json.dumps(rows,allow_nan=False,separators=(",",":"))+"\n",
                        encoding="ascii",newline="\n")
        print("Recorded",task,len(rows),flush=True)



def horizontal(b,step):
    def grid(left,n,extras):
        x=left+100.*np.arange(n+1)
        borders=np.r_[left-20,left+100*n+20,np.ravel(x[None,:]+b[:,None]),
                      np.ravel(x[None,:]-b[:,None]),x,extras]
        x=np.unique(borders)
        return np.r_[np.concatenate([np.linspace(i,j,int(np.ceil((j-i)/step))+1)[:-1]
                                      for i,j in zip(x,x[1:])]),x[-1]]
    return (grid(300,6,[310,330,870,890]),
            grid(100,9,[100+i*100+d for i in [0,2,4,5,6,7,8] for d in (20,80)]))


def material(label,b,step,nz):
    """All adjacent layers share the same rectangular face partition."""
    from scipy.ndimage import label as components
    require(nz%len(b)==0,"geometry bands")
    X,Y=horizontal(b,step)
    dx,dy=np.diff(X),np.diff(Y)
    x,y=X[:-1]+.5*dx,Y[:-1]+.5*dy
    pad=terminals()[np.ix_(y.astype(int),x.astype(int))]
    pattern=replace(BASE,layout=label).pixels()
    grid=np.arange(12)*100.+50.
    def slice_at(offset):
        xs=(abs(x[:,None]-grid)<50.+abs(offset)).astype(float)
        ys=(abs(y[:,None]-grid)<50.+abs(offset)).astype(float)
        src=pattern if offset>=0 else ~pattern
        active=(ys@src.astype(float)@xs.T)>.5
        return active if offset>=0 else ~active
    images={a:slice_at(a)for a in np.unique(b)}
    fill=np.asarray([images[k]for k in np.repeat(b,nz//len(b))],bool)
    require(np.all(fill[0][pad!=0]),"top contacts")
    area=dy[:,None]*dx
    for sign,n in ((1,5),(-1,4)):
        require(abs(area[pad==sign].sum()-n*1200.)<1.e-6,"pad area")
    # Only side-adjacent cells can conduct. Recompute connectivity in 3D.
    tags,count=components(fill)
    joined=np.intersect1d(tags[0][pad==1],tags[0][pad==-1])
    require(len(joined)<=1 and not np.any(joined==0),"spanning components")
    volume_nm3=float(sum((float(area[v].sum())for v in fill))*HEIGHT/nz)
    ids=np.full(fill.shape,-1,np.int32)
    if len(joined):
        live=tags==joined[0]
        ids[live]=np.arange(np.count_nonzero(live),dtype=np.int32)
    return dict(ids=ids,dx=dx,dy=dy,X=X,Y=Y,pad=pad,fill=fill,volume_nm3=volume_nm3,
                components=int(count))


def edges(ids,dx,dy,sigma,dz,axis):
    """Face conductance in units of reciprocal sheet resistance."""
    a,b=[slice(None)]*3,[slice(None)]*3
    a[axis]=slice(None,-1)
    b[axis]=slice(1,None)
    p,q=ids[tuple(a)],ids[tuple(b)]
    both=(p>=0)&(q>=0)
    sx=dx[None,None,:]
    sy=dy[None,:,None]
    sz=sigma[:,None,None]
    if axis==2:
        G=(2.*dz/HEIGHT)*sz*sy/(sx[:,:,:-1]+sx[:,:,1:])
    elif axis==1:
        G=(2.*dz/HEIGHT)*sz*sx/(sy[:,:-1]+sy[:,1:])
    else:
        G=sx*sy*(2./(HEIGHT*dz))/(1./sz[:-1]+1./sz[1:])
    require(G.shape==both.shape,"face conductances")
    return p[both],q[both],G[both]


def system(geo,nz,grade,transfer_nm=0.):
    from scipy.sparse import coo_matrix
    ids,dx,dy=geo["ids"],geo["dx"],geo["dy"]
    depth=(np.arange(nz)+.5)/nz
    sigma=1./(1.+grade*(1.-depth))
    sigma/=sigma.mean()
    size=int(ids.max())+1
    dz=HEIGHT/nz
    # Form one triangle, using each face exactly once.
    off=None
    for axis in range(3):
        i,j,g=edges(ids,dx,dy,sigma,dz,axis)
        lap=coo_matrix((-g,(i,j)),shape=(size,size)).tocsr()
        off=lap if off is None else off+lap
        del i,j,g,lap
    M=off+off.T
    del off
    pad=geo["pad"]
    top=(ids[0]>=0)&(pad!=0)
    contact=ids[0][top]
    source=pad[top]==1
    area=(dx*dy[:,None])[top]
    # An interface with rho_c=R_sheet*L^2 adds L^2/area in sheet units.
    require(transfer_nm>=0 and grade>-1,"material inputs")
    if transfer_nm:
        g=area/(HEIGHT*dz/(2.*sigma[0])+transfer_nm**2)
    else:
        g=area*(2.*sigma[0]/(HEIGHT*dz))
    diag=-np.asarray(M.sum(axis=1)).ravel()
    diag[contact]+=g
    M.setdiag(diag)
    M.sort_indices()
    shift=g[source].sum()/g.sum()
    rhs=np.zeros(size)
    rhs[contact]=g*(source-shift)
    return M,rhs,contact,source,g,sigma,dz,float(shift)


def current(name,label,dx,nz,layers,quantum,grade=.5,method="amg",transfer_nm=0.,measure=False):
    b=offsets(name,layers,quantum)
    geo=material(label,b,dx,nz)
    ids=geo["ids"]
    top=(ids[0]>=0)&(geo["pad"]!=0)
    out={k:geo[k]for k in ("volume_nm3","components")}
    out.update(offsets=b.tolist(),cells=int(ids.max())+1)
    if not out["cells"]:
        out["ohms"]=None
        return out
    M,rhs,contact,source,g,sigma,dz,shift=system(geo,nz,grade,transfer_nm)
    it=[0]
    if method=="direct":
        from scipy.sparse.linalg import spsolve
        u=spsolve(M.tocsc(),rhs,permc_spec="MMD_AT_PLUS_A",use_umfpack=False)
    else:
        from scipy.sparse.linalg import cg
        from pyamg import ruge_stuben_solver
        ml=ruge_stuben_solver(M,max_coarse=36,keep=False)
        def step(_):
            it[0]+=1
        u,info=cg(M,rhs,M=ml.aspreconditioner(cycle="V"),rtol=2.e-10,maxiter=800,
                  atol=0.,callback=step)
        require(info==0,"convergence on tapered geometry")
        del ml
    u-=g@u[contact]/g.sum()
    residual=float(np.linalg.norm(M@u-rhs)/np.linalg.norm(rhs))
    del M,rhs
    u+=shift
    require(u.min()>-1.e-6 and u.max()<1.+1.e-6,"voltage bounds")
    d=source-u[contact]
    enter=g*d
    flow=enter[source].sum()
    require(flow>0,"positive current")
    power=[]
    for axis in range(3):
        i,j,v=edges(ids,geo["dx"],geo["dy"],sigma,dz,axis)
        power.append(float(v@(u[i]-u[j])**2))
        del i,j,v
    power[0]+=float(enter@d)
    # Integrate the normal current separately at the x=400 nm cut.
    j=int(np.flatnonzero(geo["X"]==400.)[0])
    left,right=ids[:,:,j-1],ids[:,:,j]
    keep=(left>=0)&(right>=0)
    conductance=(2.*dz/HEIGHT)*sigma[:,None]*geo["dy"]/(geo["dx"][j-1]+geo["dx"][j])
    face=(np.where(keep,u[left]-u[right],0.)*conductance)
    across=face.sum(axis=1)/flow
    require(np.max(np.abs(face[~keep]),initial=0.)==0.,"no flow through gaps")
    balance=max(abs(enter.sum()/flow),abs(sum(power)/flow-1.),abs(across.sum()-1.))
    require(residual<1.e-7 and balance<1.e-6,"charge and energy")
    out.update(ohms=float(R_SHEET/sum(power)),iterations=it[0],residual=residual,
               balance=float(balance),vertical=power[0]/sum(power),
               cut=across.tolist(),upper=float(across[:nz//2].sum()),
               active_area=float((geo["dy"][:,None]*geo["dx"])[top].sum()))
    if measure:
        require(transfer_nm==0.,"ideal contacts for depth diagnostics")
        parts=depth_loss(geo,u,sigma,dz,float(enter@d))
        require(np.max(abs(parts.sum(axis=0)-power))<1.e-9,"independent axis totals")
        out["depth_fraction"]=(parts/sum(power)).tolist()
    if transfer_nm:
        ratio=transfer_nm**2/(HEIGHT*dz/(2.*sigma[0])+transfer_nm**2)
        out["interface"]=float((enter@d)*ratio/sum(power))
    return out

def current_specs():
    for dx,nz in ((8,16),(4,32),(2,32)):
        for name in PROFILES:
            for label in KEYS:
                yield dict(name=name,label=label,dx=dx,nz=nz,layers=16,quantum=.5)
    for layers,quantum in ((8,1.),(32,.25)):
        for name in ("foot","bottom","cap"):
            yield dict(name=name,label="B",dx=2,nz=32,layers=layers,quantum=quantum)
    for name in ("foot","bottom","cap"):
        yield dict(name=name,label="B",dx=2,nz=64,layers=16,quantum=.5)


def grade_specs():
    # A sensitivity test on the two matched-volume devices. Reuse the
    # original graded ideal-contact pair, already in current_specs().
    for dx,nz in ((4,32),(2,32),(2,64)):
        for length in (0.,100.):
            for grade in (0.,-1./3.,.1,.2,.3,.4,.5):
                if grade==.5 and length==0.:continue
                if (length or nz==64)and grade not in (-1./3.,0.,.5):continue
                for name in ("bottom","cap"):
                    yield dict(name=name,label="B",dx=dx,nz=nz,layers=16,quantum=.5,
                               grade=grade,transfer_nm=length)


def power_specs():
    # Repeat the two ideal-contact pairs to recover energy per depth cell.
    for dx in (4,2):
        for name in ("bottom","cap"):
            for grade in (0.,.5):
                yield dict(name=name,label="B",dx=dx,nz=32,layers=16,quantum=.5,
                           grade=grade,measure=True)


def depth_loss(geo,u,sigma,dz,top):
    """Joule loss inside each film layer for ideal top contacts.

    This pass uses the voltage array on successive cross sections instead
    of the edge index lists used in the sparse solve. Horizontal resistors
    stay in one depth cell. The two sides of a vertical face are in series.
    Their losses are proportional to their half-cell resistances.
    """
    ids=geo["ids"]
    dy,dx=geo["dy"],geo["dx"]
    pad=geo["pad"]
    n=len(sigma)
    part=np.zeros((n,3))
    for k in range(n):
        live=ids[k]>=0
        v=u[ids[k]]
        if k==0:
            valid=live & (pad!=0)
            face=pad==1
            part[k,0]=np.sum(np.where(valid,(v-face)**2*dy[:,None]*dx,0.))*(
                           2.*sigma[k]/(dz*HEIGHT))
            require(abs(part[0,0]-top)<1.e-9,"surface energy")
        else:
            valid=live & was
            half=dz*HEIGHT/(2.*sigma[k])
            prior=dz*HEIGHT/(2.*sigma[k-1])
            factor=np.sum(np.where(valid,(v-before)**2*dy[:,None]*dx,0.))/(half+prior)**2
            part[k,0]+=half*factor
            part[k-1,0]+=prior*factor
        for a,h in enumerate((dy,dx)):
            distance=(h[:-1]+h[1:])*.5
            g=(dx/distance[:,None] if a==0 else dy[:,None]/distance)*(sigma[k]*dz/HEIGHT)
            valid=(live[:-1]&live[1:]) if a==0 else (live[:,:-1]&live[:,1:])
            part[k,a+1]=np.sum(np.where(valid,g*np.diff(v,axis=a)**2,0.))
        was=live
        before=v
    return part

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("stage",choices=("light","electrical","grade","power","collect","all"))
    p.add_argument("--work",type=Path,default=ROOT/"build/wafer-rerun/sidewalls")
    p.add_argument("--output",type=Path,default=ROOT/"build/wafer-rerun/tables")
    p.add_argument("--resume",action="store_true")
    p.add_argument("--rule",choices=RULES)
    p.add_argument("--level",nargs="+",type=float)
    a=p.parse_args()
    if a.stage in ("light","all"):
        compute(a.work,"light",light_specs,light,a.resume,
                lambda p:a.rule is None or p["rule"]==a.rule)
    if a.stage in ("electrical","all"):
        compute(a.work,"electrical",current_specs,current,a.resume,
                lambda p:a.level is None or p["dx"]in a.level)
    if a.stage in ("grade","all"):
        compute(a.work,"grade",grade_specs,current,a.resume,
                lambda p:a.level is None or p["dx"]in a.level)
    if a.stage in ("power","all"):
        compute(a.work,"power",power_specs,current,a.resume,
                lambda p:a.level is None or p["dx"]in a.level)
    if a.stage in ("collect","all"):
        collect(a.work,a.output)
