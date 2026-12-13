"""Check the closest electrically distinct returns for the two exceptional cases.

The -DNEARBY search enumerates the same signed-factor superset on each tight
subbox. Any crossing suffices, and no robustness is required after editing.
Each job reports only one nearest positive-distance witness per template.
"""
from collections import Counter
from itertools import product
import json
import argparse
from pathlib import Path
from masks import sites, require, points, path, signature
from return_audit import ROOT, OUT


def subboxes():
    shapes=set();jobs=set()
    for h in range(2,7):
        for d in range(1,min(h,3)+1):
            n=6,h,d
            if h*d>12:continue
            shapes.add(n)
            for j,t in enumerate(n):
                if t>=4:jobs.add((*n,j,0,0,0))
            for v in product(range(3,7),range(1,h+1),range(1,d+1)):
                if sum(t>1 for t in v)>=2 and sum(a>b for a,b in zip(n,v))>=2:
                    jobs.add((*n,-1,*v))
    return shapes,jobs


def maps(h,d):
    for case,H,D in [(82,4,3),(146,6,2)]:
        for swap in (False,True):
            u,v=(D,H)if swap else (H,D)
            for y0,z0,flags in product(range(u-h+1),range(v-d+1),range(8)):
                place=[]
                for x,y,z in sites((6,h,d)):
                    if flags&1:x=5-x
                    if flags&2:y=h-1-y
                    if flags&4:z=d-1-z
                    y+=y0
                    z+=z0
                    if swap:y,z=z,y
                    place.append(x+6*(y+H*z))
                yield case,place


def measure(pathfile,folder):
    atlas=json.loads((folder/"atlas.json").read_text("utf-8"))
    tight,jobs=subboxes()
    table={n:list(maps(n[1],n[2])) for n in tight}
    best={82:(73,),146:(73,)}
    counts=Counter()
    used=set()
    rest = 0
    for row in pathfile.read_text("ascii").splitlines():
        c=row.split()
        if c[0]=="near":
            require(rest == 0,"truncated job")
            # The final counter counts candidates, not printed records.
            job=tuple(map(int,c[1:8]))
            require(job in jobs,"unexpected job")
            jobs.remove(job)
            rest = len({i for i,_ in table[job[:3]]}) if int(c[-1]) else 0
            counts.update(jobs=1,generated=int(c[-4]),examined=int(c[-3]),
                          equal=int(c[-2]),eligible=int(c[-1]),printed=rest)
            used=set()
            continue
        require(rest > 0,"extra witness")
        rest -= 1
        n=tuple(map(int,c[1:4]))
        require(c[0]=="closest" and n==job[:3],"unexpected witness")
        num,cost,ix=map(int,c[4:7])
        case,perm=table[n][ix]
        require(num==case and case not in used,"wrong case")
        used.add(case)
        design=atlas[case-1]
        d=tuple(design["shape"])
        a,b=(points(design[t],d) for t in ("on","off"))
        def place(word):
            require(len(word)==len(perm) and set(word)<={".","#"},"bit string")
            return {sites(d)[p] for p,w in zip(perm,word) if w=="#"}
        m,t=map(place,c[-2:])
        require(all(p[0] not in (0,5) for p in m^t),"wrong contacts")
        require(path(m,d) and not path(t,d) and signature(m)==signature(t),"invalid return")
        ua,ub=[tuple(i for i,p in enumerate(sites(d)) if p in edited) for edited in (m^a,t^b)]
        require(max(len(ua),len(ub))==cost and cost>0,"distance")
        best[case]=min(best[case],(cost,ua,ub))
    require(not jobs and not rest,"omitted subboxes or witnesses")
    require({i:row[0] for i,row in best.items()}=={82:9,146:10},"constrained radii")
    print("Subbox census",len(tight),dict(counts))
    print("Minima",best)
    return dict(summary=counts,solutions=best)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--preliminary",action="store_true")
    opt=p.parse_args()
    folder=ROOT/"build" if opt.preliminary else OUT
    result=measure(OUT/"nearby.txt",folder)
    (folder/"constrained.json").write_text(json.dumps(result,indent=1)+"\n","utf-8")
