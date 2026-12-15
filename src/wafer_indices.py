"""Isolate two optical-constant substitutions in the ideal ITO stack.

The nominal data live in conductor.csv. Use a full two-by-two design, with
no refitting. These alternative constants describe other materials from the
literature. They do not supply a probability law for this wafer.
"""
import argparse
import csv
import gc
import itertools
import json
from pathlib import Path
import time

import numpy as np
from masks import require
from wafer_contact import ROOT, mask
from wafer_conductor import Model, solve, flat, OXIDE, SILICON

# M. White et al., J. Appl. Phys. 113, 243509, Table IV (2013).
# https://doi.org/10.1063/1.4812497 . Thermally grown oxide at 620 and 640 nm.
WHITE=.36*1.463065+.64*1.462437
# M. A. Green, Sol. Energy Mater. Sol. Cells 92 (2008).
# https://doi.org/10.1016/j.solmat.2008.06.009 . Si at 630 and 640 nm.
GREEN=.72*(3.879+.016444j)+.28*(3.861+.015432j)
CASES={"oxide":(WHITE,SILICON),"silicon":(OXIDE,GREEN),"both":(WHITE,GREEN)}


def planar():
    err=0.
    full=np.ones((1200,1200),bool)
    for ox,si in CASES.values():
        target=flat(Model(),ox,si)
        for rule in ("direct","inverse"):
            r=solve(full,Model(),2,rule,ox,si)
            err=max(err,float(abs(target-r[:,-3:]).max()))
    require(err<1.e-10,"planar wafer indices")
    print("Alternative-index planar check",err,flush=True)


def study(work,out,resume):
    start=time.monotonic()
    work.mkdir(parents=True,exist_ok=True)
    out.mkdir(parents=True,exist_ok=True)
    rows=[]
    fields=["R"+str(j) for j in range(1,9)]+["R0","reflected","entered","absorbed"]
    for h,case,rule,k in itertools.product((9,13),CASES,("direct","inverse"),"AB"):
        cache=work/f"{case}_{rule}_{k}_{h}.json"
        ox,si=CASES[case]
        params=dict(h=h,case=case,rule=rule,label=k,oxide=ox,n=si.real,k=si.imag)
        if resume and cache.exists():
            data=json.loads(cache.read_text("utf8"))
            require(data["params"]==params,"cached settings")
            values=np.asarray(data["power"])
        else:
            print("start",cache.stem,flush=True)
            values=solve(mask(k,"ideal"),Model(),h,rule,ox,si)
            data=dict(params=params,power=values.tolist())
            tmp=cache.with_suffix(".tmp")
            tmp.write_text(json.dumps(data,allow_nan=False)+"\n",encoding="utf8",newline="\n")
            tmp.replace(cache)
        require(values.shape==(2,12) and np.isfinite(values).all(),"polarized powers")
        for pol,v in zip("ps",values):
            rows.append(dict(**params,polarization=pol,
                             **{a:f"{b:.13e}" for a,b in zip(fields,v)}))
        print("completed",cache.stem,"order ppm",round(values[:,1].mean()*1e6,4),
              "elapsed",round(time.monotonic()-start,2),flush=True)
        gc.collect()
    with (out/"indices.csv").open("w",encoding="ascii",newline="") as f:
        w=csv.DictWriter(f,list(rows[0]),lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--work",type=Path,default=ROOT/"build/wafer-rerun/indices")
    ap.add_argument("--output",type=Path,default=ROOT/"build/wafer-rerun/tables")
    ap.add_argument("--resume",action="store_true")
    a=ap.parse_args()
    planar()
    study(a.work,a.output,a.resume)
