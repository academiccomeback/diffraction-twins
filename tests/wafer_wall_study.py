"""Recheck the sign of the electrical comparison on seven wall representations.

These runs were chosen after seeing the original mesh sensitivity. Each
mirror has identical volume and the same multiset of cross sections.
We report signed differences, including any change in order. With --solve
we add 20 calculations to 8 existing results. See results/wafer/sidewalls.md.
"""
from pathlib import Path
import argparse
import gc
import json
import math
import sys
import time

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(HERE))
from wafer_sidewall import DATA,area,geometry,extract,require

WALLS=[(n,8./n,2,32)for n in [8,16,32]]+[
    (8,0.,2,32),(16,0.,2,32),(32,0.,2,64),(32,0.,1,64)]
SHAPES=("bottom","cap")


def specs():
    for n,q,d,z in WALLS:
        for grade in (0.,.5):
            if q and (n==16 or grade==.5):
                continue
            for name in SHAPES:
                yield dict(name=name,label="B",dx=d,nz=z,layers=n,quantum=q,grade=grade)


def run(i,p,work,resume):
    dest=work/f"pair_{i:02d}.json"
    if resume and dest.is_file():
        row=json.loads(dest.read_text("ascii"))
        require(row["inputs"]==p,"cached refinement inputs")
        return
    from wafer_sidewalls import current
    t=time.monotonic()
    print("Starting paired check",i,p,flush=True)
    result=current(**p)
    row=dict(inputs=p,results=result)
    check(row)
    work.mkdir(parents=True,exist_ok=True)
    tmp=dest.with_suffix(".running")
    tmp.write_text(json.dumps(row,allow_nan=False)+"\n",encoding="ascii",newline="\n")
    tmp.replace(dest)
    gc.collect()
    print("Finished paired check",i,result["cells"],"cells",result["iterations"],"iterations",
          result["ohms"],"ohms",round(time.monotonic()-t,2),"s",flush=True)


def check(row):
    u,r=row["inputs"],row["results"]
    off=geometry(row)
    height=88./len(off)
    v=sum(area("B",b)*height for b in off)
    require(abs(v-r["volume_nm3"])<1.e-6,"paired volume")
    require(0<r["ohms"]<1000 and 0<r["vertical"]<1 and 0<r["cells"]<2**31,
            "connected path and vertical loss")
    require(r["residual"]<1.e-7 and r["balance"]<1.e-6,"charge and energy")
    a=r["cut"]
    require(len(a)==u["nz"] and abs(sum(a)-1)<1.e-6 and min(a)>-1.e-8,"crossing current")
    require(abs(sum(a[:len(a)//2])-int(u["name"]=="cap"))<1.e-6,"half with the neck")
    require(all(math.isfinite(x)for x in a),"finite layer currents")


def collect(work,output):
    rows=[json.loads((work/f"pair_{i:02d}.json").read_text("ascii"))for i in range(20)]
    require([r["inputs"]for r in rows]==list(specs()),"all planned refinements")
    for r in rows:
        check(r)
    output.mkdir(parents=True,exist_ok=True)
    (output/"sidewall_refinement.json").write_text(
        json.dumps(rows,allow_nan=False,separators=(",",":"))+"\n",encoding="ascii",newline="\n")


def records(root=DATA):
    extra=extract(root,"refinement")
    require(len(extra)==20 and [r["inputs"]for r in extra]==list(specs()),"additional rows")
    if root!=DATA:
        for a,b in zip(extra,extract(DATA,"refinement"),strict=True):
            require(a["inputs"]==b["inputs"],"repeated inputs")
            for k in ("ohms","vertical","upper","volume_nm3"):
                require(math.isclose(a["results"][k],b["results"][k],rel_tol=1.e-7,
                                     abs_tol=1.e-7),"repeated "+k)
    bank={}
    for row in extract(root,"electrical")+extract(root,"grade")+extra:
        u=row["inputs"]
        if u["name"] not in SHAPES or u["label"]!="B"or u.get("transfer_nm",0):
            continue
        g=u.get("grade",.5)
        s=u["layers"],u["quantum"],u["dx"],u["nz"]
        if s not in WALLS or g not in (0.,.5):
            continue
        k=s,g,u["name"]
        require(k not in bank,"one per wall, profile and shape")
        check(row)
        bank[k]=row["results"]
    require(len(bank)==28,"seven comparisons per material")
    summary=[]
    for s in WALLS:
        cell=[]
        for g in (0.,.5):
            lo,hi=(bank[s,g,name]for name in SHAPES)
            require(lo["offsets"]==hi["offsets"][::-1],"mirrored geometry")
            require(abs(lo["volume_nm3"]-hi["volume_nm3"])<1.e-6,"equal volume")
            cell.extend([lo["ohms"],hi["ohms"],hi["ohms"]-lo["ohms"]])
        print(s,*(f"{x:.5f}"for x in cell))
        summary.append(cell)
    return summary


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--solve",action="store_true")
    p.add_argument("--case",type=int,choices=range(20))
    p.add_argument("--collect",action="store_true")
    p.add_argument("--resume",action="store_true")
    p.add_argument("--work",type=Path,default=ROOT/"build/wafer-rerun/refinement")
    p.add_argument("--output",type=Path,default=ROOT/"build/wafer-rerun/tables")
    p.add_argument("--data",type=Path,default=DATA)
    args=p.parse_args()
    if args.solve or args.case is not None:
        for i,case in enumerate(specs()):
            if args.case is None or i==args.case:
                run(i,case,args.work,args.resume)
    if args.collect or args.solve:
        collect(args.work,args.output)
    elif args.case is None:
        records(args.data)
