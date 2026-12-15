"""Model a patterned transparent conductive oxide, in nm unless stated.

Optical constants use a small numerical extract of the graded ITO file by
M. Schiek, S. Hollweger, A. Hertwig, E. Ermilova, M. Weise and O. Erdene-Ochir,
doi:10.5281/zenodo.10790102 v1 (2024), Creative Commons Attribution 4.0.
The rows bracketing 632.8 nm are included below. Interpolation, masks,
electrical terminals and all simulations are new here. See WAFER.md.
"""
import argparse
import base64
import csv
import itertools
import json
import time
import zlib
from dataclasses import replace
from pathlib import Path

import numpy as np
from masks import require
from wafer_runs import BASE
from wafer_beam import Exposure, geometry

ROOT=Path(__file__).resolve().parents[1]
D=ROOT/"results/wafer"
# wavelength nm, n_top, k_top, n_bottom, k_bottom
RAW=np.array([[631.36737,1.84054,.01204,1.65329,.02688],
              [632.96338,1.83934,.01214,1.65097,.02712]])
NT,KT,NB,KB=(np.interp(632.8,RAW[:,0],a) for a in RAW.T[1:])
SURFACE=complex(NT,KT)
BASE_INDEX=complex(NB,KB)
RHO=2.3e-6      # ohm metres. Four-wire bulk-equivalent value, Table 1, wafer.
HEIGHT=88.     # nm
UNDER=1009.    # thermal oxide, nm
R_SHEET=RHO/(HEIGHT*1e-9)
FORMS=("minus","ideal","plus","round","rough")
KEYS=("A","B")
REGION=(slice(80,1020),slice(280,920))
SEEDS=tuple(range(100000,100064))


def mask(which,form):
    """One 1.2 um period at 1 nm. The same bitmap feeds both models."""
    require(which in KEYS and form in FORMS,"mask")
    base=replace(BASE,layout=which)
    e=Exposure(waist=0.,blur=8. if form in ("round","rough") else 0.,
               rms=2. if form=="rough" else 0.,bias=dict(plus=2.,minus=-2.).get(form,0.))
    pixels,record=geometry(base,e,return_raster=True)
    require(pixels.shape==(1200,1200) and record.get("remote_nm2",0)==0,"printed mask")
    require(pixels[REGION].sum()==pixels.sum(),"guard")
    return pixels


def terminals():
    """Nine 20 by 60 nm pads supported on unedited common contact sites."""
    m=np.zeros((1200,1200),np.int8)
    for label in KEYS:
        x=replace(BASE,layout=label).pixels()[1:10,3:9]
        require(np.flatnonzero(x[:,0]).tolist()==[0,2,4,6,8] and
                np.flatnonzero(x[:,-1]).tolist()==[0,2,5,7],"contacts")
    for row in [0,2,4,6,8]:
        m[120+row*100:180+row*100,310:330]=1
    for row in [0,2,5,7]:
        m[120+row*100:180+row*100,870:890]=-1
    return m


def links(m,pad):
    from scipy.ndimage import label
    require(m.shape==pad.shape and not (pad[~m]!=0).any(),"pad must fit")
    tags,count=label(m)
    src=np.unique(tags[pad>0])
    dst=np.unique(tags[pad<0])
    span=np.intersect1d(src,dst)
    return tags,int(count),src,dst,span


def analyze(m,pad,field=False):
    """Finite-volume sheet with insulating gaps and specified ideal pads.

    Every edge between side-adjacent conducting pixels has conductance
    1/R_SHEET. One-sided islands are equipotential. Floating islands make
    no contribution and are omitted. Voltages are normalized to [0,1].
    """
    from scipy.sparse import coo_matrix
    from scipy.sparse.linalg import spsolve
    tags,count,a,b,span=links(m,pad)
    active=np.isin(tags,span)
    left=active & (pad==1)
    right=active & (pad==-1)
    free=active & (pad==0)
    size=int(free.sum())
    u=np.zeros(active.shape)
    u[left]=1.
    report=dict(components=count,crossing_components=len(span),unknowns=size,area=int(m.sum()),
                dimensionless=0.,ohms=None,amps_1mv=0.,residual=0.,balance=0.)
    if len(span):
        require(size>0,"separated pads")
        number=np.full(m.shape,-1,np.int32)
        number[free]=np.arange(size,dtype=np.int32)
        degree=np.zeros(size)
        rhs=np.zeros(size)
        ii,jj=[],[]
        # Each undirected edge contributes (u_i-u_j)^2 to dissipation.
        for l,r in [(np.s_[:,:-1],np.s_[:,1:]),(np.s_[:-1,:],np.s_[1:,:])]:
            for i,j in [(l,r),(r,l)]:
                mark=free[i]&active[j]
                a1,b1=number[i][mark],number[j][mark]
                degree[a1]+=1.
                rhs[a1]+=u[j][mark]
                inner=b1>=0
                ii.append(a1[inner])
                jj.append(b1[inner])
        i=np.concatenate(ii)
        j=np.concatenate(jj)
        L=coo_matrix((-np.ones(len(i)),(i,j)),shape=(size,size)).tocsc()
        L.setdiag(degree)
        L.sort_indices()
        sol=spsolve(L,rhs,permc_spec="MMD_AT_PLUS_A",use_umfpack=False)
        residual=float(np.max(np.abs(L@sol-rhs)))
        require(residual<5e-10 and np.max(sol)<=1+1e-8 and np.min(sol)>=-1e-8,
                "sheet equation")
        u[free]=sol
        energy=outgoing=incoming=0.
        for l,r in [(np.s_[:,:-1],np.s_[:,1:]),(np.s_[:-1,:],np.s_[1:,:])]:
            edge=active[l]&active[r]
            flow=(u[l]-u[r])*edge
            energy+=float((flow**2).sum())
            outgoing+=float(flow[left[l]].sum()-flow[left[r]].sum())
            incoming+=float(flow[right[r]].sum()-flow[right[l]].sum())
        balance=max(abs(energy-outgoing),abs(energy-incoming))/energy
        require(energy>0 and balance<1e-7,"terminal and dissipated power")
        report.update(dimensionless=energy,ohms=R_SHEET/energy,
                      amps_1mv=energy*1e-3/R_SHEET,residual=residual,balance=balance)
    if field:
        # -1 denotes the insulating gap. -2 denotes floating material.
        u[~active & m]=-2.
        u[~m]=-1.
        u[np.isin(tags,np.setdiff1d(a,span))]=1.
        u[np.isin(tags,np.setdiff1d(b,span))]=0.
        if np.any(active):
            u[active]=np.clip(u[active],0.,1.)
        return report,u
    return report


def controls():
    p=np.zeros((21,105),np.int8)
    p[:,:5]=1
    p[:,-5:]=-1
    block=np.ones_like(p,dtype=bool)
    check,v=analyze(block,p,True)
    require(abs(check["dimensionless"]-21/96)<1e-11,"rectangular resistor")
    np.testing.assert_allclose(v[:,4:101],np.tile(np.linspace(1,0,97),(21,1)),atol=1e-11)
    block[:,51]=False
    require(analyze(block,p)["ohms"] is None,"gap")
    block[:,:]=False
    block[:10,:51]=True
    block[10:,51:]=True
    p[~block]=0
    require(analyze(block,p)["ohms"] is None,"no diagonal contacts")
    block[10,50]=True
    require(analyze(block,p)["ohms"] is not None,"neck")
    print("Rectangular resistor, gap, point contact and narrow bridge controls passed.",flush=True)

def tile(a,sub):
    return a if sub==1 else np.repeat(np.repeat(a,sub,0),sub,1)


def pack(a):
    b=np.ascontiguousarray(a,dtype='<f4')
    return dict(shape=list(b.shape),voltage=base64.b64encode(zlib.compress(b.tobytes(),6)).decode("ascii"))


def compute(dest,sub,form,label):
    """Refine the potential while keeping every physical boundary fixed."""
    start=time.monotonic()
    result=dest/f"{form}_{label}_{sub}.json"
    a=mask(label,form)[REGION]
    pad=terminals()[REGION]
    report,v=analyze(tile(a,sub),tile(pad,sub),field=True)
    require(report["area"]==sub*sub*a.sum(),"fixed physical raster")
    report.update(form=form,label=label,spacing_nm=1/sub)
    if sub==1:
        report.update(pack(v))
    result.write_text(json.dumps(report,sort_keys=True,allow_nan=False)+"\n",encoding="ascii",newline="\n")
    print(form,label,sub,report["ohms"],report["balance"],"seconds",
          round(time.monotonic()-start,2),flush=True)


def sensitivity(dest):
    """Hold the correlated field fixed across signed shifts and layouts.

    All noise draws use the same raster size and origin as geometry().
    This is a binary four-neighbor diagnostic, separate from current solves.
    """
    from scipy.ndimage import gaussian_filter
    from scipy.special import ndtr
    blurred={}
    p=terminals()
    for label in KEYS:
        m=mask(label,"ideal").astype('f')
        blurred[label]=gaussian_filter(m,8.,mode="constant")
        require(np.array_equal(blurred[label]>=.5,mask(label,"round")),"smooth geometry")
    samples=[]
    for j,seed in enumerate((1729,)+SEEDS):
        noise=np.random.default_rng(seed).standard_normal(p.shape,dtype=np.float32)
        gaussian_filter(noise,40/np.sqrt(2),mode="wrap",output=noise)
        noise-=noise.mean(dtype='d')
        noise*=2./noise.std(dtype='d')
        for bias in (-2.,0.,2.):
            threshold=ndtr(-(bias+noise)/8.)
            require(np.min(threshold)>0 and np.max(threshold)<1,"threshold bounds")
            row=[int(seed),int(bias)]
            for label in KEYS:
                m=blurred[label]>=threshold
                if seed==1729 and bias==0:
                    require(np.array_equal(mask(label,"rough"),m),"geometry control")
                _,c,_,_,span=links(m,p)
                row+=[int(m.sum()),int(c),int(len(span))]
            samples.append(row)
        if j%16==0:
            print("edge tests",j,flush=True)
    with (dest/"contacts.csv").open("w",encoding="ascii",newline="")as f:
        t=csv.writer(f,lineterminator="\n")
        t.writerow(["seed","bias","area_A","parts_A","spanning_A","area_B","parts_B","spanning_B"])
        t.writerows(samples)
    for b in (-2,0,2):
        print("band",b,[sum(v[a]>0 for v in samples if v[0]!=1729 and v[1]==b)for a in (4,7)],flush=True)


def schedule():
    for sub in (1,2):
        for kind in FORMS:
            for label in KEYS:
                yield sub,kind,label


def collect(work,out):
    out.mkdir(exist_ok=True,parents=True)
    rows=[]
    maps={}
    for sub,k,l in schedule():
        data=json.loads((work/f"{k}_{l}_{sub}.json").read_text(encoding="ascii"))
        require((data["label"],data["form"],data["spacing_nm"])==(l,k,1/sub),"identity")
        if sub==1:
            maps[k+"_"+l]={key:data.pop(key)for key in ["shape","voltage"]}
        rows.append(data)
    (out/"sheet.json").write_text(json.dumps(rows,indent=2,allow_nan=False)+"\n",
                                  encoding="ascii",newline="\n")
    (out/"voltage.json").write_text(json.dumps(maps,sort_keys=True)+"\n",
                                    encoding="ascii",newline="\n")
    (out/"contacts.csv").write_bytes((work/"contacts.csv").read_bytes())


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("stage",choices=("controls","solve","sample","collect","all"))
    ap.add_argument("--output",type=Path,default=ROOT/"build/wafer-rerun/tables")
    ap.add_argument("--work",type=Path,default=ROOT/"build/wafer-rerun/contact")
    ap.add_argument("--resume",action="store_true")
    ap.add_argument("--sub",type=int,choices=[1,2])
    opt=ap.parse_args()
    controls()
    opt.work.mkdir(parents=True,exist_ok=True)
    if opt.stage in ("solve","all"):
        for sub,k,l in schedule():
            if opt.sub and opt.sub!=sub:continue
            if opt.resume and (opt.work/f"{k}_{l}_{sub}.json").exists():continue
            compute(opt.work,sub,k,l)
    if opt.stage in ("sample","all"):
        sensitivity(opt.work)
    if opt.stage in ("collect","all"):
        collect(opt.work,opt.output)
