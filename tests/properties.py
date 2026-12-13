"""Direct tests of the numerical examples in the text. Standard library only.

The small tilings are illustrations. These tests are not the existence proof
for arbitrary k. That argument is given on pages 21--24 of the paper.
"""
from itertools import product
from pathlib import Path
from math import comb
import json
import sys

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0,str(ROOT/"src"))
from masks import EXAMPLES, path, points, repeated, signature, sites, require
from returns import products


def full_labels(name, r, expected):
    dim,a,b=EXAMPLES[name]
    seen=set()
    n=0
    for word in (a,b):
        for spectrum,edits in products(dim,word,r):
            if not edits and word==b:
                require(spectrum in seen,"clean pair does not match")
            else:
                require(spectrum not in seen,"duplicate label")
            seen.add(spectrum)
            n+=1
    require(n==expected==len(seen)+1==2*sum(comb(len(a),j) for j in range(r+1)),"label count")
    print(name,n,"labels,",len(seen),"different complete spectra")


def detector():
    dim,a,b=EXAMPLES["plane"]
    # Coefficients of 1 and zeta in the sixth cyclotomic field.
    basis=((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
    def read(mask):
        u=sum(basis[y%6][0] for x,y,z in mask)
        v=sum(basis[y%6][1] for x,y,z in mask)
        return u*u+u*v+v*v
    A,B=points(a,dim),points(b,dim)
    require(read(A)==read(B)==49,"clean at 1/6")
    for m,levels in [(A,{36,43,57,64}),(B,{37,39,48,52,61,63})]:
        require({read(m^{p}) for p in sites(dim)}==levels,"detector levels")
    ac=signature(A)
    require(len(ac)==173 and sum(ac.values())==729 and signature(B)==ac,"signed lags")
    def change(m,indices):
        return m^{sites(dim)[i] for i in indices}
    x,y=change(A,[0,47]),change(B,[0,47])
    u,v=signature(x),signature(y)
    diff={p:u[p]-v[p] for p in u.keys()|v.keys() if u[p]!=v[p]}
    manual={(s*p,s*q,0):c for p,q,c in [(-3,1,1),(2,8,1),(2,4,-1),(3,3,-1)] for s in (-1,1)}
    require(manual==diff and sum(d*d for d in diff.values())==8,"RMS midpoint")
    x,y=change(A,[2,3,27,32]),change(B,[20,21,45,50])
    require(signature(x)==signature(y)!=ac and path(x,dim) and not path(y,dim),"four edits")
    require(all(p[0] not in (0,5) for p in x^y),"four-edit contacts")
    rows=(ROOT/"results"/"margin.txt").read_text("ascii").splitlines()
    require(rows[0]==f"pairs {comb(52580,2)-1}" and len(rows)==10,"margin manifest")
    masks=(A,B)
    for row,(radius,group) in zip(rows[1:],product(range(1,4),range(3)),strict=True):
        tag,r,g,val,count,left,key,right,other=row.split()
        require((tag,int(r),int(g))==("gap",radius,group) and int(count)>0,"margin format")
        def label(source,bits):
            mask=int(bits,16)
            require(mask.bit_length()<=54 and mask.bit_count()<=radius,"edit radius")
            return signature(change(masks[int(source)],[j for j in range(54) if mask>>j&1]))
        u,v=label(left,key),label(right,other)
        require((int(left) if left==right else 2)==group,"margin class")
        require(sum((u[p]-v[p])**2 for p in u.keys()|v.keys())==int(val)==
                ((28,24,16) if radius==1 else (20,20,8))[group],"margin values")
    print("Plane detector, integer lags, all nine distance witnesses and four-edit identity passed")


def cross():
    dim,a,b=EXAMPLES["forced"]
    fine=tuple(3*i for i in dim)
    arms=[k for k in product(range(3),repeat=3) if k.count(1)>=2]
    def lift(word):
        return {(3*x+i,3*y+j,3*z+l) for x,y,z in points(word,dim) for i,j,l in arms}
    A,B=lift(a),lift(b)
    inserted={(2,8,0),(8,5,0)}
    require(not B&inserted and signature(A)==signature(B),"cross tiles")
    require(not path(B,fine,diagonal=True) and path(B|inserted,fine,diagonal=True),"sharp bridge")
    require(all(not path(B|{p},fine,diagonal=True) for p in inserted),"no single bridge")
    left={p for p in A if p[0]==0}
    require(len(left)==2 and path(A,fine) and not path(A-left,fine),"sharp cut")
    print("Explicit sharpness witnesses for the lifted 3D example passed")


def layout():
    small,a,b=repeated(1,1)
    n=4
    dim=(12*n,9*n,1)
    seedA,seedB=points(a,small),points(b,small)
    for i,j,l,t in product((0,1),repeat=4):
        d,s=(0,i,j,0),(1,l,t,1)
        def assembly(seed,reverse):
            board=set()
            for col,extra in enumerate(d):
                for row,used in enumerate(s):
                    if not used:continue
                    for dy in range(extra+1):
                        dx=12*(n-1-col if reverse else col)
                        offset=9*row+3+(-3 if reverse else 3)*dy
                        tile={(x+dx,y+offset,0) for x,y,z in seed}
                        require(not board&tile,"overlap")
                        board.update(tile)
            return board
        A,B=assembly(seedA,False),assembly(seedB,True)
        require((A|B)<=set(sites(dim)) and signature(A)==signature(B),"small coded layout")
        require(all(x not in (0,dim[0]-1) for x,y,z in A^B),"coded contacts")
        require(all(all((x,9*row+4,0) in A for x in range(dim[0]))
                    for row in range(n) if s[row]),"coded wire")
        require(all(x%12!=5 for x,y,z in B),"coded gaps")
    print("All 16 length-four test layouts have the stated contacts, paths, gaps and clean equality")


def constrained():
    atlas=json.loads((ROOT/"results"/"atlas.json").read_text("utf-8"))
    for i in (82,146):
        item=atlas[i-1]
        dim=tuple(item["shape"])
        A,B=(points(item[t],dim) for t in ("on","off"))
        if i==82:
            x,y=({p for p in word if p[2]!=2} for word in (A,B))
        else:
            x=A^{sites(dim)[j] for j in (1,6,7,13,15,18,19,25,44,62)}
            y=B^{sites(dim)[j] for j in (2,6,8,14,15,18,20,26,44,62)}
        require(max(len(A^x),len(B^y))=={82:9,146:10}[i],"retained radius")
        require(path(x,dim) and not path(y,dim) and all(t[0] not in (0,5) for t in x^y),"states")
        require(signature(x)==signature(y),"retained optics")
    print("Both constrained-return witnesses printed in the paper passed")


if __name__=="__main__":
    detector()
    cross()
    layout()
    constrained()
    full_labels("plane",3,52580)
    full_labels("repeater",2,54992)
