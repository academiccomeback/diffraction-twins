"""Top contacts on an extruded ITO resistor.

Cell-centered, conservative finite volumes with a prismatic grid fitted to
every sidewall and contact perimeter. All lengths are in nm inside the solver.
This experiment studies sensitivity to vertical flow and contact physics,
separately from the sheet model with through-thickness terminals.
"""
from pathlib import Path
from time import perf_counter
import argparse
import csv
import json
import gc

import numpy as np
from masks import require
from wafer_contact import ROOT, HEIGHT, RHO, R_SHEET, links, mask, terminals

# Specific contact resistances in ohm square metres. 3e-7 is the scale
# measured for a DIFFERENT ITO/Ag interface, doi:10.1016/j.tsf.2024.140398.
# It is a limiting test, not an estimate for the simulated pads.
CONTACTS={"uniform":(0.,0.),"graded":(.5,0.),"transfer100":(.5,R_SHEET*(100e-9)**2),
          "resistive":(.5,3.e-7)}
CASES=(("ideal","A"),("plus","A"),("plus","B"))


def grid(pattern,pads,step,refine=False,display=None):
    """Partition each constant strip. No coarsening across any boundary."""
    def cuts(a,b):
        changes=((a[1:]!=a[:-1])|(b[1:]!=b[:-1])).any(1)
        x=np.r_[0,np.flatnonzero(changes)+1,len(a)]
        t=np.r_[np.concatenate([np.linspace(i,j,int(np.ceil((j-i)/step))+1)[:-1]
                                     for i,j in zip(x,x[1:])]),float(x[-1])]
        if not refine:return t
        # On the 2 nm baseline grid, halve the horizontal widths near
        # every line supporting a sidewall or pad edge.
        center=(t[1:]+t[:-1])*.5
        near=(abs(x[:,None]-center).min(0)<=5.)
        return np.sort(np.r_[t,center[near]])
    X=cuts(pattern.T,pads.T)
    Y=cuts(pattern,pads)
    def widths(x):
        return np.diff(x),((x[:-1]+x[1:])*.5).astype(int)
    dx,x=widths(X)
    dy,y=widths(Y)
    m=pattern[np.ix_(y,x)]
    k=pads[np.ix_(y,x)]
    tags,_,_,_,span=links(m,k)
    require(len(span)==1,"one connecting component")
    live=tags==span[0]
    n=int(live.sum())
    cells=np.full(live.shape,-1,dtype=np.int32)
    cells[live]=np.arange(n)
    if display is not None:
        display.update(X=X,Y=Y,live=live,cells=cells)
    widths,heights=np.broadcast_arrays(dx[None,:],dy[:,None])
    a=(widths*heights)[live]
    reference=links(pattern,pads)
    require(len(reference[4])==1,"topology")
    kept=reference[0]==reference[4][0]
    require(abs(a.sum()-kept.sum())<1.e-7,"area")
    contact=k[live]
    for sign in (1,-1):
        require(abs(a[contact==sign].sum()-(kept&(pads==sign)).sum())<1.e-7,"pad area")
    from scipy.sparse import coo_matrix
    rows=[]
    for j,u,v in [(cells,widths,heights),(cells.T,heights.T,widths.T)]:
        sel=(j[:,:-1]>=0)&(j[:,1:]>=0)
        i0=j[:,:-1][sel]
        i1=j[:,1:][sel]
        conductance=2.*v[:,:-1][sel]/(u[:,:-1]+u[:,1:])[sel]
        rows.append(np.array([i0,i1,conductance]))
    i,j,g=np.hstack(rows)
    off=coo_matrix((-g,(i.astype(np.int32),j.astype(np.int32))),shape=(n,n)).tocsr()
    off=off+off.T
    off.setdiag(-np.asarray(off.sum(axis=1)).ravel())
    off.sort_indices()
    return off,a,contact


def volume(lap,area,pads,nz,depth,grade,rho_c):
    """Return the energy matrix scaled by sheet resistance at this depth.

    A linear resistivity grade runs from 1 + grade at the top to 1 at
    the bottom. Rescale to conserve the mean conductivity. Neighboring
    half-cell resistances add in series. Uncontacted faces are insulating.
    """
    from scipy.sparse import diags,kron
    h=np.full(nz,depth/nz) if np.isscalar(nz)else np.asarray(nz)
    require(np.all(h>0)and abs(h.sum()-depth)<1.e-10,"depth partition")
    z=np.cumsum(h)-.5*h
    r=1.+grade*(1.-z/depth)
    sigma=1./r
    sigma/=((sigma@h)/depth)
    # Resistances of two neighboring half layers per unit area.
    mid=.5*h/sigma
    w=1./((mid[1:]+mid[:-1])*depth)
    vertical=diags([-w,np.r_[w,0.]+np.r_[0.,w],-w],[-1,0,1],format="csr")
    C=kron(diags(sigma*h/depth),lap,format="csr")
    C+=kron(vertical,diags(area),format="csr")
    film=mid[0]
    interface=rho_c/(RHO*1.e-9)
    g=np.where(pads!=0,area/(depth*(film+interface)),0.)
    return C,g,interface/(film+interface),sigma


def solve(lap,area,pads,nz,depth,grade,rho_c,method="amg",show=False,display=None):
    # Only one spanning component. Center the equation on its weighted
    # contact potential for the very large interface-resistance case.
    M,g,portion,sigma=volume(lap,area,pads,nz,depth,grade,rho_c)
    size=M.shape[0]
    n=len(area)
    source=(pads==1)
    c=g[source].sum()/g.sum()
    rhs=np.zeros(size)
    rhs[:n]=g*(source-c)
    diag=M.diagonal()
    diag[:n]+=g
    M.setdiag(diag)
    M.sort_indices()
    it=[0]
    if method=="direct":
        from scipy.sparse.linalg import spsolve
        ans=spsolve(M.tocsc(),rhs,permc_spec="MMD_AT_PLUS_A",use_umfpack=False)
    else:
        from scipy.sparse.linalg import cg
        from pyamg import ruge_stuben_solver
        ml=ruge_stuben_solver(M,max_coarse=36,keep=False)
        def step(x):
            it[0]+=1
        if show:print(ml,flush=True)
        ans,info=cg(M,rhs,M=ml.aspreconditioner(cycle="V"),rtol=1.e-10,
                    maxiter=500,atol=0.,callback=step)
        require(info==0,"multigrid convergence")
        del ml
    # A constant shift enforces exact overall zero net terminal current.
    ans-=(g@ans[:n])/g.sum()
    err=float(np.linalg.norm(M@ans-rhs)/np.linalg.norm(rhs))
    h=np.full(nz,depth/nz) if np.isscalar(nz)else np.asarray(nz)
    v=ans.reshape(len(h),n)+c
    if display is not None:
        display.update(v=v,current=g*(source-v[0]),area=area,h=h,sigma=sigma)
    d=source-v[0]
    current=g*d
    flow=current[source].sum()
    received=-current[~source].sum()
    # Positive edge sums avoid catastrophic cancellation in v^T L v
    # when the potential is nearly constant and contacts set the scale.
    from scipy.sparse import triu
    edge=triu(lap,1,format="coo")
    lateral=np.array([((a[edge.row]-a[edge.col])**2)@(-edge.data)for a in v])
    along=float((sigma*h)@lateral/depth)
    half=.5*h/sigma
    across=float((((v[1:]-v[:-1])**2)@area)@(1./((half[:-1]+half[1:])*depth)))
    ends=float((d**2)@g)
    diss=along+across+ends
    balance=max(abs(received-flow),abs(diss-flow))/flow
    if show:print("mesh",size,"steps",it[0],"equations",err,"balance",balance,flush=True)
    require(flow>0 and v.min()>-1.e-7 and v.max()<1.+1.e-7,"positive voltage")
    require(balance<2.e-7 and err<1.e-7,"power balance")
    resistance=RHO/(depth*1.e-9)/diss
    return dict(cells=size,iterations=it[0],residual=err,balance=balance,
                area_nm2=int(round(area.sum())),active_left=int(round(area[source].sum())),
                active_right=int(round(area[pads<0].sum())),ohms=float(resistance),
                horizontal=along/diss,vertical=(across+ends*(1.-portion))/diss,
                contacts=ends*portion/diss,top_bottom=float(np.max(abs(v[0]-v[-1]))))


def save_section(root,d,result):
    """Potential and current across a slice through the first active pads."""
    X,Y=d["X"],d["Y"]
    j=np.searchsorted(Y,150.,side="right")-1
    ids=d["cells"][j]
    mask1=ids>=0
    line=ids[mask1]
    xx=X[np.r_[mask1,False] | np.r_[False,mask1]]
    require(len(xx)==len(line)+1 and xx[0]==300. and xx[-1]==900.,"first stripe")
    v=d["v"][:,line]
    h=d["h"]
    texture=dict(x=(xx-300.).tolist(),y=[float(Y[j]-100.),float(Y[j+1]-100.)],
                 z=np.r_[0.,h.cumsum()].tolist(),voltage=v.tolist(),
                 conductivity=d["sigma"].tolist(),current=d["current"][line].tolist(),
                 ohms=result["ohms"])
    (root/"spread.json").write_text(json.dumps(texture,allow_nan=False)+"\n",
                                    encoding="ascii",newline="\n")


def controls():
    # Two 2 nm cubes. An exact three-resistor circuit, including two
    # resistances across the top half-cells.
    m=np.ones((2,4),bool)
    p=np.tile([1,1,-1,-1],(2,1))
    mesh=grid(m,p,2.)
    for rc in (0.,3.4e-14):
        r=solve(*mesh,1,2.,0.,rc,"direct")
        exact=RHO/2.e-9*2+2.*rc/4.e-18
        require(abs(r["ohms"]/exact-1.)<1.e-12,"two cubes")
    # Check the independently assembled through-film graph by imposing
    # the same pad potential in every layer of a uniform prism.
    from scipy.sparse.linalg import spsolve
    from wafer_contact import analyze
    m=np.ones((10,23),bool)
    m[5:,5:10]=False
    p=np.zeros_like(m,dtype=int)
    p[1:5,1:3]=1
    p[2:9,19:22]=-1
    lap,a,k=grid(m,p,1.)
    expected=analyze(m,p)["dimensionless"]
    for grade in (0.,.5):
        L,_,_,_=volume(lap,a,k,5,9.,grade,0.)
        live=np.tile(k,5)
        u=(live>0).astype(float)
        I=live==0
        u[I]=spsolve(L[I][:,I],-(L@u)[I])
        require(abs(((L@u)@u)/expected-1.)<1.e-10,"through electrodes")
    for rc in (0.,2.e-13):
        s=solve(lap,a,k,5,9.,.5,rc,"direct")
        r=solve(lap,a,k,5,9.,.5,rc)
        for k1 in ("ohms","horizontal","vertical","contacts","top_bottom"):
            require(abs(s[k1]-r[k1])<1.e-7,"direct and multigrid "+k1)
    print("Two cubes, sheet reduction and sparse direct controls passed.",flush=True)


def sequence():
    for dx in (8,4,2,1):
        for form,label in CASES:
            for contact,(grade,specific) in CONTACTS.items():
                if dx==1 and contact!="graded":continue
                yield dict(level_nm=dx,form=form,label=label,contact=contact,
                           grading=grade,specific=specific)


def path(folder,case):
    return folder/"{form}_{label}_{contact}_{level_nm}.json".format(**case)


def sample_planes(d,case,result):
    """Sample the solution on the display grid without interpolating across a gap.

    At every 1 nm lateral sample take the value of its containing finite
    volume, retaining only three full horizontal planes and one vertical
    section. The stored 16-bit levels include two reserved codes.
    """
    import zlib
    import base64
    from wafer_contact import REGION
    from scipy.ndimage import label
    def encode(v):
        return base64.b64encode(zlib.compress(v.astype("<u2").tobytes(),7)).decode("ascii")
    def locate(a,indices):
        return np.searchsorted(a,np.asarray(indices)+.5,side="right")-1
    def codes(v):
        return (2+np.rint(np.clip(v,0.,1.)*65533)).astype(np.uint16)
    px,py=locate(d["X"],np.arange(280,920)),locate(d["Y"],np.arange(80,1020))
    ids=d["cells"][np.ix_(py,px)]
    m=mask(case["label"],case["form"])[REGION]
    p=terminals()[REGION]
    labels,_=label(m)
    left=np.unique(labels[p==1])
    right=np.unique(labels[p==-1])
    span=np.intersect1d(left,right)
    require(span.size==1 and np.array_equal(ids>=0,labels==span[0]),"connected area on display")
    chart=m.astype(np.uint16)
    chart[np.isin(labels,left)]=65535
    chart[np.isin(labels,right)]=2
    v=d["v"]
    z=np.r_[0.,np.cumsum(d["h"])]
    steps=locate(z,[0,44,87])
    images=[]
    active=ids>=0
    for layer in steps:
        a=chart.copy()
        a[active]=codes(v[layer,ids[active]])
        images.append(a)
    # A common physical section through y=150.5 nm of the period.
    line=ids[70]
    profile=np.tile(chart[70],(88,1))
    columns=line>=0
    profile[:,columns]=codes(v[np.ix_(locate(z,np.arange(88)),line[columns])])
    require(all(np.array_equal(images[i][70],profile[j])
                for i,j in enumerate((0,44,87))),"section intersections")
    require(abs(float(np.abs(images[0].astype(float)-images[2]).max()/65533)
                -result["top_bottom"])<=1./65533,"surface range")
    return dict(x_nm=280,y_nm=80,row_nm=150.5,level_nm=case["level_nm"],ohms=result["ohms"],
                depth_nm=((z[steps]+z[steps+1])*.5).tolist(),xz=encode(profile),
                top=encode(images[0]),middle=encode(images[1]),base=encode(images[2]))


def planes_path(folder,case):
    return folder/("planes_"+path(folder,case).name)


def study(root,args):
    root.mkdir(exist_ok=True,parents=True)
    for case in sequence():
        dx=case["level_nm"]
        if args.mesh and dx not in args.mesh:continue
        dest=path(root,case)
        need_view=dx==1 and case["form"]=="ideal" and not (root/"spread.json").exists()
        need_plane=dx<=2 and not planes_path(root,case).exists()
        if args.resume and dest.exists() and not need_view and not need_plane:continue
        fine=dx==1
        display={} if dx<=2 else None
        mesh=grid(mask(case["label"],case["form"]),terminals(),max(dx,2),fine,display)
        start=perf_counter()
        depth=np.r_[np.ones(12),np.full(38,2.)] if fine else int(HEIGHT/dx)
        print("start",dest.stem,len(mesh[1])*(50 if fine else depth),flush=True)
        result=solve(*mesh,depth,HEIGHT,case["grading"],case["specific"],display=display)
        if display is not None:
            if fine and case["form"]=="ideal":save_section(root,display,result)
            planes=sample_planes(display,case,result)
            planes_path(root,case).write_text(json.dumps(planes,allow_nan=False)+"\n", encoding="ascii",newline="\n")
            del display
        tmp=dest.with_suffix(".tmp")
        record={**case,**result}
        tmp.write_text(json.dumps(record,allow_nan=False)+"\n",encoding="ascii",newline="\n")
        tmp.replace(dest)
        print("done",dest.stem,result["ohms"],result["balance"],
              round(perf_counter()-start,2),flush=True)
        gc.collect()


def collect(folder,out):
    rows=[]
    for case in sequence():
        data=json.loads(path(folder,case).read_text("ascii"))
        require(all(data[k]==v for k,v in case.items()),"volume case")
        rows.append(data)
    out.mkdir(exist_ok=True,parents=True)
    with (out/"volume.csv").open("w",encoding="ascii",newline="")as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]),lineterminator="\n")
        w.writeheader()
        w.writerows(rows)
    (out/"spread.json").write_bytes((folder/"spread.json").read_bytes())
    images={}
    for case in sequence():
        if case["level_nm"]>2:continue
        k=case["form"]+"_"+case["label"]+"_"+("fine" if case["level_nm"]==1 else case["contact"])
        images[k]=json.loads(planes_path(folder,case).read_text("ascii"))
    require(len(images)==15,"plane count")
    (out/"planes.json").write_text(json.dumps(images,sort_keys=True,indent=1,allow_nan=False)+"\n",
                                   encoding="ascii",newline="\n")
    print("Recorded",len(rows),"three-dimensional resistor solutions and",len(images),"sets of planes.")


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("stage",choices=("controls","solve","collect","all"))
    ap.add_argument("--output",type=Path,default=ROOT/"build/wafer-rerun/tables")
    ap.add_argument("--work",type=Path,default=ROOT/"build/wafer-rerun/volume")
    ap.add_argument("--resume",action="store_true")
    ap.add_argument("--mesh",type=int,nargs="+",choices=(1,2,4,8))
    opt=ap.parse_args()
    if opt.stage in ("solve","controls","all"):
        controls()
    if opt.stage in ("solve","all"):
        study(opt.work,opt)
    if opt.stage in ("collect","all"):
        collect(opt.work,opt.output)
