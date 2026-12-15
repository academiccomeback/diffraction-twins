"""Portability check on a fixed ten-exposure camera library.

Devices are not calibration samples. Retain separate polarized powers for
each device, not just a comparison of the scalar end scores.
"""
import argparse
import hashlib
import json
from math import sqrt, isfinite
from pathlib import Path
import subprocess
import sys
from masks import require

ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT/"results/wafer"
KEYS=["cleanA"]+["hole"+str(j)for j in range(9)]


def read(p):
    return json.loads(p.read_text(encoding="utf8"))


def generate(d,path):
    sub=path/f"g{d}"
    def call(module,*args):
        subprocess.run([sys.executable,"-u","-B",str(ROOT/"src"/module),*map(str,args)],
                       cwd=ROOT,check=True)
    call("wafer_beam.py","--dx",10,"--device",d,"--profiles","beam","--cases",*KEYS,
         "--maps","--resume","--output",sub/"focus")
    call("wafer_pixels.py","--dx",10,"--input",sub/"focus","--output",sub/"pixels",
         "--cases",*["beam_"+k for k in KEYS],"--resume","--check")


def stamp(v):
    names="cycles exposure geometry id interval parameters".split()
    obj={k:v[k]for k in names}
    return hashlib.sha256(json.dumps(obj,sort_keys=True,allow_nan=False).encode("ascii")).hexdigest()


def scan(path,d):
    props={}
    sub=path/f"g{d}"
    device=None
    for k in KEYS:
        n=f"beam_{k}_10.00000.json"
        raw=read(sub/"focus"/n)
        values=read(sub/"pixels"/n)
        require(device is None or raw["device"]==device,"device changed")
        device=raw["device"]
        require(raw["id"]==k and raw["exposure"]["waist"]==3000.,"fixed sample")
        props[k]={"stamp":stamp(raw),"sites":values,
                  "windows":[a[-1]["counts"]for a in raw["outputs"]]}
    return {"device":device,"cases":props}


def values(library):
    return [v for k in KEYS for x in library[k]["sites"]for row in x["nominal"]for v in row]


def changes(library):
    def mean(k):
        x,y=[r["nominal"]for r in library[k]["sites"]]
        return [sum(p+q for p,q in zip(a,b,strict=True))*.5 for a,b in zip(x,y,strict=True)]
    clean=mean("cleanA")
    return [v-c for k in KEYS[1:]for v,c in zip(mean(k),clean)]


def metrics(one,two):
    a,b=values(one),values(two)
    require(len(a)==len(b)==4500 and all(isfinite(v) and 0<v<1 for v in a+b),"site powers")
    delta=max(abs(p-q)for p,q in zip(a,b))
    x,y=changes(one),changes(two)
    require(len(x)==len(y)==81,"window changes")
    relative=sqrt(sum((v-w)**2 for v,w in zip(x,y))/sum(v**2 for v in x))
    return {"site_abs":delta,"l2_change":relative,"max_change":max(abs(v-w)for v,w in zip(x,y))}


def summary(sets):
    out={}
    for i,a in enumerate(sets):
        for j in range(i+1,len(sets)):
            out[f"{i}-{j}"]=metrics(a["cases"],sets[j]["cases"])
    return out


def controls(sets,bank,reference):
    require(sets and len({d["device"]for d in sets})==len(sets),"unique OpenCL devices")
    for group in sets:
        require(set(group["cases"])==set(KEYS),"complete balanced set")
        for k,row in group["cases"].items():
            name=f"beam_{k}_10.00000"
            require(row["stamp"]==stamp(bank[name]),"hardware inputs")
            seq=row["sites"]
            require(len(row["windows"])==len(seq)==2,"two inputs")
            for weights,pulses in zip(row["windows"],bank[name]["outputs"],strict=True):
                require(len(weights)==7 and all(abs(x-y)<2.e-10+abs(y)*5.e-5
                        for x,y in zip(weights,pulses[-1]["counts"],strict=True)),"aperture agreement")
            for axis,base in zip(seq,reference[name],strict=True):
                require(0<=axis["reprojection"]<1.e-13 and
                        0<=axis["quadrature"]<2.e-15,"field checks")
                matrix=axis["nominal"]
                require(len(matrix)==9 and all(len(m)==25 for m in matrix),"site shape")
                for p,q in zip(matrix,base["nominal"],strict=True):
                    for a,b in zip(p,q,strict=True):
                        require(0<a<1 and abs(a-b)<=5.e-12+5.e-5*abs(b),"same camera trial")


def verify(source):
    obj=read(source/"devices.json")
    sets=obj["runs"]
    require(len(sets)==3,"three-run hardware comparison")
    controls(sets,read(source/"panels.json"),read(source/"pixels.json"))
    diffs=summary(sets)
    for pair,stats in diffs.items():
        for k,v in stats.items():
            require(abs(obj["pairs"][pair][k]-v)<=1.e-12*abs(v)+1.e-20,"hardware contrast")
    print("Hardware comparison verified for",len(sets),"devices and",len(values(sets[0]["cases"])),
          "site powers each.")
    return diffs


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("action",choices=["solve","compare","collect","verify"])
    p.add_argument("--work",type=Path,default=ROOT/"build/device-rerun")
    p.add_argument("--data",type=Path,default=DATA)
    p.add_argument("--output",type=Path,default=ROOT/"build/device-rerun")
    p.add_argument("--device",type=int,nargs="+",default=[0])
    a=p.parse_args()
    if a.action=="verify":
        print(verify(a.data))
        return
    if a.action=="solve":
        for d in a.device:generate(d,a.work.resolve())
        return
    runs=[scan(a.work,d)for d in a.device]
    controls(runs,read(a.data/"panels.json"),read(a.data/"pixels.json"))
    diffs=summary(runs)
    print(diffs)
    if a.action=="collect":
        require(len(runs)==3,"complete reference bank")
        a.output.mkdir(exist_ok=True,parents=True)
        (a.output/"devices.json").write_text(json.dumps({"runs":runs,"pairs":diffs},
            separators=(",",":"),sort_keys=True,allow_nan=False)+"\n",encoding="ascii",newline="\n")
        verify(a.output)


if __name__=="__main__":main()
