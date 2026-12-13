"""Finite-volume comparison with full-height ideal external electrodes.

Each square is subdivided into m by m equal square control volumes.
Unit thickness. Cell centers communicate through two half-cell resistors
in series. The whole left edge is held at 0, the whole right edge at 1.
No flux is allowed through the upper and lower edges.
"""
import os
for name in ("OMP_NUM_THREADS","MKL_NUM_THREADS","OPENBLAS_NUM_THREADS"):
    os.environ[name]="1"
from pathlib import Path
import csv
import json
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import spsolve
from masks import EXAMPLES, repeated, require

OUT = Path(__file__).resolve().parents[1]/"results"


def solve(k):
    h,w = k.shape
    num=h*w
    ids=np.arange(num,dtype=np.int32).reshape(h,w)
    i=np.r_[ids[:,:-1].ravel(),ids[:-1,:].ravel()]
    j=np.r_[ids[:,1:].ravel(),ids[1:,:].ravel()]
    a,b=k.ravel()[i],k.ravel()[j]
    link=2*a*b/(a+b)
    c=np.r_[ids[:,0],ids[:,-1]]
    contact=2*k.ravel()[c]
    mat=coo_matrix((np.r_[link,link,-link,-link,contact],
                    (np.r_[i,j,i,j,c],np.r_[i,j,j,i,c])),shape=(num,num)).tocsr()
    rhs=np.zeros(num)
    rhs[ids[:,-1]]=2*k[:,-1]
    u=spsolve(mat,rhs)
    residual=float(abs(mat@u-rhs).max())
    U=u.reshape(h,w)
    left,right=U[:,0],1-U[:,-1]
    il=float(np.sum(2*k[:,0]*left))
    ir=float(np.sum(2*k[:,-1]*right))
    energy=float(np.sum(link*(u[i]-u[j])**2) +
                 np.sum(2*k[:,0]*left**2 + 2*k[:,-1]*right**2))
    error=max(abs(il-energy),abs(ir-energy))/energy
    require(np.all(np.isfinite(u)) and u.min()>-1.e-7 and u.max()<1+1.e-7,"maximum principle")
    require(residual<1.e-9 and error<0.001,"current/energy or residual failure")
    return energy,error,residual,U


def field(shape,pattern,eps,m):
    w,h,d=shape
    require(d==1,"2D only")
    k=np.array([1. if ch=="#" else eps for ch in pattern]).reshape(h,w)
    return k.repeat(m,0).repeat(m,1)


def controls():
    out={}
    for label,k,expected in [
            ("uniform",np.full((9,17),0.08),0.08*9/17),
            ("series",np.tile([1.,0.05,0.5,0.02],(5,1)),5/(1+20+2+50)),
            ("parallel",np.tile([1.,0.003,0.7,0.2],(9,1)).T,(1+.003+.7+.2)/9)]:
        value=solve(k)[0]
        require(abs(value-expected)<1.e-11,"uniform or layer check")
        out[label]={"theory":expected,"estimate":value}
    for label in ("plane","repeater","strip"):
        shape,a,b=EXAMPLES[label]
        for tag,chars in [("A",a),("B",b)]:
            k=field(shape,chars,0.007,3)
            value=solve(k)[0]
            error=max(abs(solve(t)[0]/value-1) for t in (k[:,::-1],k[::-1,:],k[::-1,::-1]))
            require(error<1.e-10,"reflection check")
            out[label+"_"+tag]=error
    return out


def main():
    tests=controls()
    data=[]
    for label,example,mmax,r,s in [
            ("strip",EXAMPLES["strip"],64,1,1),
            ("repeater",EXAMPLES["repeater"],32,3,3),
            ("plane",EXAMPLES["plane"],64,0,0),
            ("long",repeated(3,10),16,3,10)]:
        shape,a,b=example
        w,h,d=shape
        for m in (1,2,4,8,16,32,64):
            if m>mmax: continue
            for exponent in range(7):
                eps=10.**(-exponent)
                A,ea,ra,_=solve(field(shape,a,eps,m))
                B,eb,rb,_=solve(field(shape,b,eps,m))
                require(eps*h/w*(1-1.e-7)<=min(A,B) and max(A,B)<=h/w*(1+1.e-7),"monotonicity")
                if r:
                    require(A>=r/w*(1-1.e-7) and B<=h*eps/s*(1+1.e-7),"barrier bound")
                data.append(dict(design=label,w=w,h=h,mesh=m,epsilon=eps,GA=A,GB=B,ratio=A/B,
                                 certified_lower=(s/(3*w*eps) if s else ""),
                                 relative_current_error=max(ea,eb),max_node_residual=max(ra,rb)))
            print(label,m,"smallest epsilon",data[-1]["ratio"],flush=True)
    with (OUT/"conductance.csv").open("w",newline="",encoding="ascii") as f:
        wr=csv.DictWriter(f,fieldnames=list(data[0]),lineterminator="\n")
        wr.writeheader()
        wr.writerows(data)
    summary=dict(rows=len(data),controls=tests,checks=dict(
        relative_current_error=max(t["relative_current_error"] for t in data),
        maximum_residual=max(t["max_node_residual"] for t in data)))
    (OUT/"conductance_checks.json").write_text(json.dumps(summary,indent=2)+"\n","utf-8")
    print(summary)


if __name__ == "__main__":
    main()
