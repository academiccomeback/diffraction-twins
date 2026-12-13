"""Independent distance audit using direct shifts and a Euclidean tree.

Run with NumPy and SciPy. No spectral normalization is implicit because
all signed offsets are included. The enumeration source is tests/returns.py.
"""
from pathlib import Path
import numpy as np
from scipy.spatial import cKDTree
from returns import products
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"src"))
from masks import EXAMPLES

root=Path(__file__).resolve().parents[1]
rows={}
for line in (root/"results"/"margin.txt").read_text().splitlines()[1:]:
    _,r,g,m,c,*other=line.split()
    rows[int(r),int(g)]=(int(m),int(c))


def distances(dim, sample, r):
    # The packed digits are powers of 2^6. Group four digits in a 24-bit word.
    data=[value.to_bytes(141,"little") for value,_ in products(dim,sample,r)]
    q=np.frombuffer(b"".join(data),np.uint8).astype(np.int32).reshape(-1,47,3)
    p=q[:,:,0]+(q[:,:,1]<<8)+(q[:,:,2]<<16)
    hist=np.stack([(p>>(6*i))&63 for i in range(4)],axis=-1).reshape(-1,188)[:,:187]
    if np.any(hist!=hist[:,::-1]):
        raise ValueError("asymmetric histogram")
    return hist


def run():
    dim,a,b=EXAMPLES["plane"]
    for r in (1,2,3):
        A,B=distances(dim,a,r),distances(dim,b,r)
        for g,(u,v) in enumerate(((A,A),(B,B),(A,B))):
            sq,n=rows[r,g]
            # Include ties, then recompute the actual integer distance to each result.
            # A missing closer pair would require an error of at least 0.01 in a tree
            # bound. All inputs are small integers exactly representable in binary64.
            tree=cKDTree(v,leafsize=64)
            near=tree.query_ball_point(u, r=sq**.5+.01, workers=5)
            count=0
            for i,js in enumerate(near):
                for j in js:
                    if g<2 and i<=j:continue
                    if g==2 and i==j==0:continue
                    observed=int(((u[i]-v[j])**2).sum())
                    if observed!=sq:
                        raise ValueError((r,g,observed))
                    count+=1
            if count!=n:raise ValueError((r,g,n,count))
            print("radius",r,"group",g,"minimum squared",sq,"pairs",count,flush=True)


if __name__=="__main__":
    run()
