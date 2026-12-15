"""Compare the retained high-cutoff orders against a second transfer solve.

Use --solve to regenerate volume-integrated dissipation and powers. The
default checks all archived comparisons without a Maxwell solver or NumPy.
"""
import argparse
import csv
import json
import math
import os
from pathlib import Path
import time

ROOT=Path(__file__).resolve().parents[1]
DEST=ROOT/"results"/"wafer"
KEYS=["R"+str(x)for x in range(1,9)]+["R0","reflected","entered","absorbed"]


def settings():
    for name,h in (("ideal",7),("rough",13),("ideal",15),("plus",15)):
        for label in ("A","B"):
            for rule in ("direct","inverse"):
                yield name,h,label,rule


def check(ok,msg):
    if not ok:raise ValueError(msg)


def solve(arg):
    from wafer_ito_transfer import Model,transfer,mask
    import numpy as np
    arg.work.mkdir(exist_ok=True,parents=True)
    hits=[]
    for name,h,label,rule in settings():
        if arg.cutoff and h not in arg.cutoff:continue
        key=f"{name}_{h}_{label}_{rule}"
        path=arg.work/(key+".json")
        if not (arg.resume and path.exists()):
            start=time.monotonic()
            print("start",key,flush=True)
            a=transfer(mask(label,name),Model(form=name),h,rule,quadrature=8)
            err=float(abs(a[:,-3:].sum(1)-1.).max())
            print("end",key,"loss",a[:,-1],"balance",err,"seconds",round(time.monotonic()-start,2),flush=True)
            check(a.min()>-1.e-9 and err<1.e-8,"power and absorption")
            tmp=path.with_suffix(".part")
            tmp.write_text(json.dumps(dict(key=key,powers=a.tolist()),allow_nan=False)+"\n",
                           encoding="ascii",newline="\n")
            tmp.replace(path)
        record=json.loads(path.read_text("ascii"))
        check(record["key"]==key,"cache "+key)
        for pol,v in zip("ps",record["powers"],strict=True):
            hits.append(dict(name=name,h=h,label=label,rule=rule,polarization=pol,
                             **{k:f"{x:.13e}" for k,x in zip(KEYS,v,strict=True)}))
    arg.output.mkdir(exist_ok=True,parents=True)
    with (arg.output/"dissipation.csv").open("w",encoding="ascii",newline="")as f:
        w=csv.DictWriter(f,fieldnames=list(hits[0]),lineterminator="\n")
        w.writeheader()
        w.writerows(hits)


def compare(source=DEST,independent=DEST,cutoff=None):
    def read(path):
        with path.open(encoding="ascii",newline="")as f:
            data=list(csv.DictReader(f))
        rows={(r["name"],int(r["h"]),r["label"],r["rule"],r["polarization"]):
              [float(r[k]) for k in KEYS] for r in data}
        check(len(data)==len(rows),"unique cases")
        return rows
    a=read(source/"conductor.csv")
    b=read(independent/"dissipation.csv")
    expected={(*key,p)for key in settings()for p in "ps" if not cutoff or key[1] in cutoff}
    check(set(b)==expected and expected<=set(a),"dissipation coverage")
    largest=[0.]*13
    for key,y in b.items():
        x=a[key]
        check(min(y)>-1.e-10 and all(math.isfinite(t)for t in x+y),"transfer powers")
        errors=[abs(r-s) for r,s in zip(x,y)]+[abs(sum(y[-3:])-1.)]
        largest=list(map(max,errors,largest))
    print(len(expected),"independent polarized wave solves, maximum deviations")
    print("order",max(largest[:9]),"reflected",largest[9],"entered",largest[10],
          "absorption",largest[11],"energy",largest[12],flush=True)
    check(max(largest)<1.e-8,"transfer deviation")
    return largest


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--solve",action="store_true")
    ap.add_argument("--resume",action="store_true")
    ap.add_argument("--cutoff",type=int,nargs="+",choices=(7,13,15))
    ap.add_argument("--source",type=Path,default=DEST)
    ap.add_argument("--work",type=Path,default=ROOT/"build/wafer-rerun/integral")
    ap.add_argument("--output",type=Path)
    ap.add_argument("--defer",action="store_true",help="record only while the reference solver runs")
    a=ap.parse_args()
    if not a.output:a.output=ROOT/"build/wafer-rerun/tables"if a.solve else DEST
    if a.solve:
        for k in ["MKL_NUM_THREADS","OPENBLAS_NUM_THREADS","OMP_NUM_THREADS"]:
            os.environ[k]="1"
        solve(a)
    if not a.defer:compare(a.source,a.output,a.cutoff)
