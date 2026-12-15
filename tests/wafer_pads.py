"""Hold the finest contact mesh fixed and switch off the material gradient.

A supplemental control for the first-row cross section. Repeat it on the
same locally refined grid as the graded joint, with the same sheet resistance.
"""
from pathlib import Path
import argparse
import csv
import json
import sys
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"src"))
from masks import require
DATA=ROOT/"results/wafer"


def solve():
    import numpy as np
    import wafer_volume as v
    graphics={}
    mesh=v.grid(v.mask("A","ideal"),v.terminals(),2,True,graphics)
    h=np.r_[np.ones(12),np.full(38,2.)]
    print("Uniform control",len(mesh[1])*len(h),"unknowns",flush=True)
    r=v.solve(*mesh,h,v.HEIGHT,0.,0.,display=graphics)
    with TemporaryDirectory()as temp:
        v.save_section(Path(temp),graphics,r)
        section=json.loads((Path(temp)/"spread.json").read_text(encoding="ascii"))
    return dict(solution=r,section=section)


def check(row,folder):
    graded=json.loads((folder/"spread.json").read_text(encoding="ascii"))
    s=row["solution"]
    p=row["section"]
    with (folder/"volume.csv").open(encoding="ascii",newline="") as f:
        records={(int(x["level_nm"]),x["contact"]):x for x in csv.DictReader(f)
                 if x["label"]=="A" and x["form"]=="ideal"}
    first=records[1,"graded"]
    require(all(p[q]==graded[q]for q in ("x","y","z")),"identical section grid")
    require(s["cells"]==int(first["cells"])==3252000,"same number of cells")
    require(s["contacts"]==0 and p["ohms"]==s["ohms"]>0 and
            s["active_left"]==s["active_right"]==2400,"ideal top contacts")
    require(abs(s["vertical"]+s["horizontal"]-1)<2.e-7 and
            max(s["balance"],s["residual"])<2.e-7,"power and current balance")
    require(len(p["z"])==51 and p["z"][-1]==88 and len(p["voltage"])==50 and
            len(p["conductivity"])==50 and all(abs(q-1.)<1.e-12 for q in p["conductivity"]),
            "unit conductivity relative to the mean")
    require(len(p["current"])+1==len(p["x"]) and len(graded["voltage"])==len(p["voltage"])
            and all(len(z)==len(p["current"]) and min(z)>=0 and max(z)<=1
                    for z in p["voltage"]),"voltage coverage")
    old=[float(records[2,t]["ohms"])for t in ("uniform","graded")]
    new=[s["ohms"],graded["ohms"]]
    require(0<new[0]<new[1] and 0<old[0]<old[1],"comparison")
    print("Fixed meshes, uniform then graded",old,new,
          "changes in ohms",[b-a for a,b in (old,new)])


def records(folder=DATA):
    q=json.loads((folder/"uniform.json").read_text(encoding="ascii"))
    check(q,folder)
    return q


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--save",type=Path)
    args=parser.parse_args()
    row=solve()
    check(row,DATA)
    if args.save:
        args.save.mkdir(exist_ok=True,parents=True)
        (args.save/"uniform.json").write_text(json.dumps(row,allow_nan=False,separators=(",",":"))+
                                              "\n","ascii",newline="\n")
        return
    import numpy as np
    ref=records()
    for key in ["ohms","vertical","horizontal","top_bottom"]:
        np.testing.assert_allclose(row["solution"][key],ref["solution"][key],rtol=1.e-7)
    for key in row["section"]:
        np.testing.assert_allclose(row["section"][key],ref["section"][key],rtol=1e-6,atol=1e-8)
    print("Uniform film and cross section reproduced.")


if __name__=="__main__":
    main()
