"""Rerun or collect the independent electromagnetic and camera simulations.

The archive excludes volumetric fields. For a fresh run, --stage maxwell
regenerates them and integrates the camera sites as each batch completes.
--stage waves uses CPU grcwa and --stage counts uses the archived powers.
See WAFER.md for the exact units, assumptions and hardware requirements.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
DATA=ROOT/"results/wafer"
NARROW="empty film nA nB"
PER=NARROW+" sA sB"
PER10=PER+" gA gB pmlA pmlB timeA timeB"
PER5=PER10+" greenA greenB nocapA nocapB lowA lowB"
SUBSET="cleanA hole0 hole4 hole8"
KEYS=SUBSET+" hole1 hole2 hole3 hole5 hole6 hole7"
WIDER=SUBSET+" cleanB addB dropB"
FINITE=KEYS+" cleanB addB dropB"
PANEL10=FINITE+" more0 more4 more8"
D=20/3
# Preserve the decimal passed by the shell for the first periodic and focused runs.
D_PRINT=6.66666666666667
assert 0 < D_PRINT-D < 4e-15


def forward():
    """Yield spacing, exposure, sample names, camera projection, group."""
    for dx,keys in [(10,PER10),(D_PRINT,PER),(5,PER5),(4,PER),(2.5,PER)]:
        yield dx,"plane",keys,False,"periodic"
    for dx in (10,5):
        for name in ("minus","plus"):
            yield dx,name,"nA nB",False,"periodic"
    for dx,keys in [(10,PANEL10),(D,WIDER),(5,FINITE),(4,SUBSET)]:
        yield dx,"plane",keys,dx==5,"panels"
    for name in ("flat","beam","move","rough","moved","other","trial"):
        yield 10,name,KEYS,True,"panels"
    yield 10,"round",SUBSET,False,"panels"
    for name in ("beam","rough"):
        yield D_PRINT,name,SUBSET,False,"panels"


def stem(name,dx,exposure):
    return ("" if exposure=="plane" else exposure+"_")+f"{name}_{dx:.5f}"


def call(module,*args):
    print(">",module,*args,flush=True)
    subprocess.run([sys.executable,"-B",str(HERE/module),*map(str,args)],cwd=ROOT,check=True)


def save(path,records):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('w',encoding='utf8',newline='\n') as stream:
        stream.write("{\n")
        for i,key in enumerate(sorted(records)):
            if i:
                stream.write(",\n")
            value=json.dumps(records[key],sort_keys=True,separators=(",",":"),allow_nan=False)
            stream.write(json.dumps(key)+":"+value)
        stream.write("\n}\n")
    print("saved",path,len(records))


def field_slices(dir,out):
    # x-polarized input, Ex at the midpoint of the 80 nm relief. Store
    # little-endian complex float32 values without phase or color mapping.
    import numpy as np
    out.mkdir(exist_ok=True,parents=True)
    with (out/"fields.bin").open("wb") as f:
        for key in ("sA","nA"):
            file=dir/"yee"/f"{key}_4.00000_0.npz"
            with np.load(file,allow_pickle=False) as source:
                total=source["total"]
                assert total.shape==(3,21,300,300)
                values=total[0,10]
                if not np.all(abs(values)<3.2):
                    raise ValueError("field outside the chosen display scale")
                f.write(values.astype('<c8').tobytes())


def edges(out):
    """A 1 nm view of the central copy for diagnosing process input."""
    import base64
    import numpy as np
    from wafer_beam import exposures,geometry
    from wafer_runs import bank
    out.mkdir(exist_ok=True,parents=True)
    samples={}
    for name in ("round","rough"):
        p=dict(exposures())[name]
        for key in ("cleanA","hole4"):
            t=dict(bank())[key]
            img,metrics=geometry(t,p,return_raster=True)
            assert img.shape==(3600,3600) and p.substep==1.
            tile=img[1240:2260,1440:2160]
            samples[name+"_"+key]=dict(stats=metrics,
                data=base64.b64encode(np.packbits(tile).tobytes()).decode("ascii"))
    save(out/"edges.json",samples)


def collect(dir,out):
    records={"periodic":{},"panels":{},"pixels":{}}
    def read(path):
        return json.loads(path.read_text(encoding="utf8"))
    for dx,mode,labels,pixels,bucket in forward():
        for name in labels.split():
            key=stem(name,dx,mode)
            path=dir/("yee" if mode=="plane" else "focus")/(key+".json")
            rep=read(path)
            if not (rep["id"]==name and abs(rep["parameters"]["dx"]-dx)<1e-8 and key not in records[bucket]):
                raise ValueError("inconsistent experiment "+key)
            records[bucket][key]=rep
            if pixels:
                site=read(dir/"pixels"/(key+".json"))
                fields=["nominal","reprojection","quadrature"]
                if mode=="plane":
                    fields.extend(["offsetX","offsetY","offsetXY"])
                records["pixels"][key]=[{k:axis[k] for k in fields} for axis in site]
    field_slices(dir,out)
    edges(out)
    call("wafer_pupil.py","--input",dir/"focus","--output",out)
    for group,entries in records.items():
        save(out/(group+".json"),entries)


def simulate(a):
    if a.stage in ["all","waves"]:
        for extra in ([],["--inverse"]):
            call("wafer_rcwa.py","--output",a.output,*extra)
        call("wafer_conductor.py","all","--work",a.work/"conductor","--output",a.output,"--resume")
        call("wafer_indices.py","--work",a.work/"indices","--output",a.output,"--resume")
        call("../tests/wafer_dissipation.py","--solve","--resume","--work",a.work/"integral",
             "--source",a.output,"--output",a.output)
    if a.stage in ["all","contacts"]:
        call("wafer_contact.py","all","--work",a.work/"contact","--output",a.output,"--resume")
        call("wafer_volume.py","all","--work",a.work/"volume","--output",a.output,"--resume")
        call("wafer_sidewalls.py","all","--work",a.work/"sidewalls","--output",a.output,"--resume")
        call("../tests/wafer_wall_study.py","--solve","--resume","--work",a.work/"refinement",
             "--output",a.output)
    if a.stage in ["all","maxwell"]:
        call("wafer_beam.py","--controls")
        for dx,mode,labels,pixels,bucket in forward():
            focus=mode!="plane"
            src=a.work/("focus" if focus else "yee")
            extra=["--profiles",mode] if focus else []
            if pixels or (mode=="plane" and dx==4 and bucket=="periodic") or (dx==D_PRINT and mode in ("beam","rough")):
                extra.append("--maps")
            call("wafer_beam.py" if focus else "wafer_runs.py","--resume",
                 "--device",a.device,"--dx",dx,"--output",src,"--cases",*labels.split(),*extra)
            if pixels:
                keys=[stem(k,dx,mode).rsplit("_",1)[0] for k in labels.split()]
                flags=["--check","--alignment"] if mode=="plane" else ["--check"]
                call("wafer_pixels.py","--input",src,"--output",a.work/"pixels","--resume",
                     "--dx",dx,"--cases",*keys,*flags)
        for module in ("wafer_challenge.py","wafer_refine.py"):
            call(module,"solve","--device",a.device,"--work",a.work)
    if a.stage in ["all","maxwell","collect"]:
        collect(a.work,a.output)
        for module in ("wafer_challenge.py","wafer_refine.py"):
            call(module,"collect","--work",a.work,"--output",a.output)
    if a.stage in ["all","counts"]:
        for module in ("wafer_challenge.py","wafer_refine.py"):
            call(module,"scores","--data",a.output if a.stage=="all" else a.data,"--output",a.output)
        call("wafer_intact.py","--data",a.output if a.stage=="all" else a.data,
             "--scores",a.output,"--output",a.output)
        call("wafer_example.py","--data",a.output if a.stage=="all" else a.data,"--output",a.output)
        call("wafer_explain.py","--data",a.output if a.stage=="all" else a.data,"--output",a.output)
        call("wafer_camera.py","--data",a.output if a.stage=="all" else a.data,
             "--output",a.output)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--stage",choices=["all","waves","contacts","maxwell","collect","counts"],required=True)
    ap.add_argument("--device",type=int,default=0)
    ap.add_argument("--work",type=Path,default=ROOT/"build/wafer-rerun")
    ap.add_argument("--output",type=Path,default=ROOT/"build/wafer-rerun/tables")
    ap.add_argument("--data",type=Path,default=DATA)
    ap.add_argument("-j",type=int,default=1)
    a=ap.parse_args()
    for k in ["MKL_NUM_THREADS","OPENBLAS_NUM_THREADS","OMP_NUM_THREADS"]:
        os.environ[k]=str(a.j)
    a.output=a.output.resolve()
    a.work=a.work.resolve()
    a.data=a.data.resolve()
    simulate(a)
