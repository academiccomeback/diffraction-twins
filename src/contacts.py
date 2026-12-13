"""Independent graph experiment for the cross-shaped replacement tile.

Columns run along the final array index. The reference dilations allow
every Moore-neighbour contact (8 or 26). Costs count flipped sites,
including those at the electrodes. There are no periodic edges.
"""
import os
for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[key]="1"
from pathlib import Path
import csv
import numpy as np
from scipy import ndimage as ndi
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

from masks import EXAMPLES, signature, require

OUT=Path(__file__).resolve().parents[1]/"results"


def raw(dim,text):
    w,h,d=dim
    return np.fromiter((k=="#" for k in text),bool).reshape((d,h,w) if d>1 else (h,w))


def lift(field,m):
    if m==0:
        return field
    idx=np.indices((3*m,)*field.ndim)
    inside=(idx>=m)&(idx<2*m)
    tile=inside.sum(0)>=field.ndim-1
    require(int(tile.sum()) == (2*field.ndim+1)*m**field.ndim,"tile size")
    return np.kron(field,tile)


def cost(a,corner=False,suppress=None):
    """Distance by repeated reachability closures, without a shortest-path solver."""
    step=ndi.generate_binary_structure(a.ndim,a.ndim if corner else 1)
    if suppress is not None:
        step=np.moveaxis(step,suppress,0).copy()
        step[0]=False
        step[-1]=False
        step=np.moveaxis(step,0,suppress)
    side=np.zeros_like(a)
    side[...,0]=True
    seen=side&a
    for price in range(a.shape[-1]+1):
        seen=ndi.binary_propagation(seen,step,mask=seen|a)
        if seen[...,-1].any():
            return price
        seen=ndi.binary_dilation(seen,step)|side
    raise RuntimeError("bad distance bound")


def cut_value(mask):
    n=int(mask.sum())
    ids=np.zeros(mask.shape,dtype=np.int32)
    ids[mask]=np.arange(n,dtype=np.int32)
    start,finish=2*n,2*n+1
    base=np.arange(n,dtype=np.int32)
    left=ids[...,0][mask[...,0]]
    right=ids[...,-1][mask[...,-1]]
    u=[base,np.full_like(left,start),right+n]
    v=[base+n,left,np.full_like(right,finish)]
    for axis in range(mask.ndim):
        m=np.moveaxis(mask,axis,0)
        x=np.moveaxis(ids,axis,0)
        both=m[1:]&m[:-1]
        i,j=x[:-1][both],x[1:][both]
        u+=[i+n,j+n]
        v+=[j,i]
    rows,cols=np.concatenate(u),np.concatenate(v)
    edges=np.full_like(rows,n+1)
    edges[:n]=1
    network=coo_matrix((edges,(rows,cols)),shape=(2*n+2,2*n+2)).tocsr()
    return int(maximum_flow(network,start,finish,method="dinic").flow_value)


def test():
    out=[]
    for label in ("plane","slim","spatial","forced","corners"):
        dim,a,b=EXAMPLES[label]
        for m in (0,1,2,3,4):
            A,B=(lift(raw(dim,w),m) for w in (a,b))
            require(np.array_equal(A[...,0],B[...,0]) and np.array_equal(A[...,-1],B[...,-1]),"contact")
            # For small lifts, a direct integer spectrum test independent
            # of the general common-tile argument.
            if m<=1:
                def support(x):
                    idx=np.argwhere(x)
                    return [tuple(map(int,t[::-1]))+(0,)*(3-x.ndim) for t in idx]
                require(signature(support(A))==signature(support(B)),"lifted spectrum")
            k=cut_value(A)
            face,king=cost(B),cost(B,True)
            zfree=cost(A,True,0) if A.ndim==3 else None
            yfree=cost(A,True,1) if A.ndim==3 else None
            if m:
                require(k>=2*m**(A.ndim-1) and face>=king>=m,"tile bound")
                if label in ("spatial","forced"):
                    require(min(zfree,yfree)>=m,"all-axis loss")
                if label=="forced":
                    require(k==2*m*m,"wire cut")
            row=dict(mask=label,m=m,width=A.shape[-1],height=A.shape[-2],
                     depth=A.shape[0] if A.ndim==3 else 1,active=int(A.sum()),
                     kappa_face=k,lambda_face=face,lambda_corner=king,
                     add_A_without_z_corner=zfree,add_A_without_y_corner=yfree)
            out.append(row)
            print(label,m,k,face,king,zfree,yfree,flush=True)
    with (OUT/"contacts.csv").open("w",encoding="ascii",newline="") as f:
        w=csv.DictWriter(f,fieldnames=list(out[0]),lineterminator="\n")
        w.writeheader()
        w.writerows(out)


if __name__=="__main__":
    test()
