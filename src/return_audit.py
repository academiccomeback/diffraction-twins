"""Check and summarize the first cross-source return in the full atlas.

The native filter surveys larger edit balls only for the 21 exceptional pairs.
The 5 still unmatched through radius 4 were run through radius 6, including all
smaller radii. The projected keys are filters, not evidence of equality.
"""
from collections import Counter
from pathlib import Path
from math import comb
import argparse
import json
import subprocess
from masks import points, sites, path, signature, require

ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/"results"


def records(folder):
    raw=json.loads((folder/"changes.json").read_text("utf-8"))
    atlas=json.loads((folder/"atlas.json").read_text("utf-8"))
    need=[]
    for i,(item,r) in enumerate(zip(atlas,raw["atlas_radius3"],strict=True),1):
        require(r["case"]==i,"order")
        if not r["collisions"]:
            need.append((i,*item["shape"],item["on"],item["off"],
                         6 if i in (5,82,85,97,146) else 4))
    require(len(need)==21,"exception list")
    return atlas,raw,need


def native(binary,folder,dest):
    data="".join(" ".join(map(str,t))+"\n" for t in records(folder)[2])
    with Path(dest).open("wb") as f:
        subprocess.run([binary],input=data.encode("ascii"),stdout=f,check=True)


def unpack(hexword,n):
    code=int(hexword,16)
    seq=[]
    while code:
        seq.append((code&127)-1)
        code>>=7
    require(all(0<=v<n for v in seq) and sorted(set(seq),reverse=True)==seq,"edit encoding")
    return tuple(reversed(seq))


def normalize(m):
    start=tuple(map(min,zip(*m)))
    return frozenset((x-start[0],y-start[1],z-start[2]) for x,y,z in m)


def summarize(folder, filename):
    atlas,record,expected=records(folder)
    data={t["case"]:{(tuple(q["toggles_A"]),tuple(q["toggles_B"])) for q in t["collisions"]}
          for t in record["atlas_radius3"]}
    lines=iter(filename.read_text("ascii").splitlines())
    for i,w,h,d,a,b,r in expected:
        count=0
        for line in lines:
            fields=line.split()
            require(int(fields[1])==i,"case order")
            if fields[0]=="checked":
                require(list(map(int,fields[2:]))==[r,sum(comb(w*h*d,z) for z in range(r+1)),count],
                        "missing comparison")
                require(len(data[i])==count and count>0,"duplicate or no return")
                break
            require(fields[0]=="return","bound log format")
            u,v=(unpack(hx,w*h*d) for hx in fields[2:])
            require(len(u)==len(v)==r,"unexpected earlier return")
            data[i].add((u,v));count+=1
        else:
            raise ValueError("truncated log")
    require(next(lines,None) is None,"extra rows")
    counts=Counter()
    rows=[]
    for i,m in enumerate(atlas,1):
        n=tuple(m["shape"])
        pts=sites(n)
        A,B=points(m["on"],n),points(m["off"],n)
        require(bool(data[i]),"no first return")
        radius=min(max(len(s),len(t)) for s,t in data[i])
        summary=Counter()
        for s,t in data[i]:
            edited_a=A^{pts[j] for j in s}
            edited_b=B^{pts[j] for j in t}
            require(signature(edited_a)==signature(edited_b),"not homometric")
            inv={tuple(-x for x in p) for p in edited_b}
            trivial=normalize(edited_a) in (normalize(edited_b),normalize(inv))
            contacts=all(p[0] not in (0,n[0]-1) for p in edited_a^edited_b)
            outcomes=bool(path(edited_a,n)) and not path(edited_b,n)
            summary["returns"]+=1
            summary["trivial"]+=trivial
            summary["same_contacts"]+=contacts
            summary["retained_states"]+=outcomes
            summary["both"]+=contacts and outcomes
        counts[radius]+=1
        rows.append(dict(case=i,radius=radius,**summary))
    require(counts=={3:241,4:16,6:5},"distribution")
    require({t["case"] for t in rows if not t["both"]}=={82,146},"two exceptions")
    for r in sorted(counts):
        valid=[row for row in rows if row["radius"]==r]
        a={x:sum(z[x] for z in valid)for x in ("returns","trivial","same_contacts","retained_states","both")}
        print("radius",r,len(valid),"classes,",sum(t["both"]>0 for t in valid),"retain contacts and states,",a)
    (folder/"first_returns.json").write_text(json.dumps(rows,indent=1)+"\n","utf-8")


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--preliminary",action="store_true")
    p.add_argument("--run",type=Path,help="path to compiled radius binary")
    options=p.parse_args()
    dest=ROOT/"build" if options.preliminary else OUT
    file=dest/"radius.txt"
    if options.run:native(options.run.resolve(),dest,file)
    summarize(dest,file)
