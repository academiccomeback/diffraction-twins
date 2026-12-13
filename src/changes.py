"""Minimum simultaneous edit radius for diffraction coincidences.

For each *known* candidate source, independently edit 0..r positions. Exclude
only the clean/clean event. Compare all cross-source pairings at once using
a homomorphic projection of the two Laurent products. Every key collision is
verified by the complete integer histogram. No random or probabilistic step.
"""
from itertools import combinations
from collections import Counter
from pathlib import Path
import json, argparse
from masks import EXAMPLES, points, sites, signature, path, require

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/"results"
MOD=2**61-1
RADIX=1847


def collision_table(dim,a,b,radius):
    w,h,d=dim
    board=sites(dim)
    L=[pow(RADIX,x+(2*w-1)*(y+(2*h-1)*z),MOD) for x,y,z in board]
    H=[pow(l,-1,MOD) for l in L]
    def keys(m):
        pre=sum(x for x,t in zip(L,m) if t=="#")%MOD
        post=sum(x for x,t in zip(H,m) if t=="#")%MOD
        X=[x if t=="." else -x for x,t in zip(L,m)]
        Y=[y if t=="." else -y for y,t in zip(H,m)]
        yield pre*post%MOD,()
        for i in range(len(m)):
            yield (pre+X[i])*(post+Y[i])%MOD,(i,)
        for i,j in combinations(range(len(m)),2):
            yield (pre+X[i]+X[j])*(post+Y[i]+Y[j])%MOD,(i,j)
        if radius>=3:
            for i,j,k in combinations(range(len(m)),3):
                yield (pre+X[i]+X[j]+X[k])*(post+Y[i]+Y[j]+Y[k])%MOD,(i,j,k)
        if radius>=4:
            for i,j,k,l in combinations(range(len(m)),4):
                yield (pre+X[i]+X[j]+X[k]+X[l])*(post+Y[i]+Y[j]+Y[k]+Y[l])%MOD,(i,j,k,l)
    index={}
    for f,T in keys(a):
        index.setdefault(f,[]).append(T)
    results=[]
    A,B=points(a,dim),points(b,dim)
    for f,U in keys(b):
        if f not in index:
            continue
        for T in index[f]:
            if not (T or U):
                continue
            aa=A^{board[i] for i in T}
            bb=B^{board[i] for i in U}
            if signature(aa)!=signature(bb):
                continue
            results.append(dict(toggles_A=T,toggles_B=U,
                                contacts=all(p[0] not in (0,w-1) for p in aa^bb),
                                on=bool(path(aa,dim)),off=not path(bb,dim)))
    return results


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--preliminary",action="store_true")
    arg=ap.parse_args()
    folder=ROOT/"build" if arg.preliminary else OUT
    atlas=json.loads((folder/"atlas.json").read_text("utf8"))
    full=[]
    for i,m in enumerate(atlas):
        dim=tuple(m["shape"])
        pairs=collision_table(dim,m["on"],m["off"],3)
        full.append(dict(case=i+1,collisions=pairs))
    sample=collision_table(*EXAMPLES["plane"],4)
    sizes=lambda q:(len(q["toggles_A"]),len(q["toggles_B"]))
    require(Counter(sizes(q)for q in sample)=={(4,4):12},"unexpected plane returns")
    require(sum(q["on"] and q["off"] and q["contacts"] for q in sample)==2,"outcomes")
    require(Counter(sizes(q)for m in full for q in m["collisions"])=={(3,3):3480},"atlas edits")
    require(sum(bool(row["collisions"])for row in full)==241,"radius three count")
    print("minimum plane",Counter(sizes(q)for q in sample),sample[:2])
    print("entire atlas",Counter(sizes(q)for m in full for q in m["collisions"]))
    print("classes by first return",Counter(min((max(sizes(q))for q in m["collisions"]),default=0)for m in full))
    print("preserved outcome and contacts",sum(any(q["on"] and q["off"] and q["contacts"] for q in m["collisions"])for m in full))
    (folder/"changes.json").write_text(json.dumps({"plane_radius4":sample,"atlas_radius3":full},separators=(",",":"))+"\n","utf8")


if __name__=="__main__":
    main()
