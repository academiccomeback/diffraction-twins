"""Project the simulated Maxwell near fields onto disjoint red sensor sites.

The relay obeys an ideal sine condition with the first order 120 sensor
pitches from the optical axis. Units for the arrays below are physical sensor
pixels (3.45 µm), nm in sample space and dimensionless direction cosines.
The camera is a sensitivity study, not an instrument calibration.
"""
import argparse
import json
from dataclasses import replace
from pathlib import Path
from time import perf_counter

import numpy as np
from masks import require
from wafer_beam import exposures, geometry
from wafer_fdtd import edge_fill, direct
from wafer_runs import BASE, bank, SENSORS, HALF_WIDTH, NA, pupil, parameters

ROOT = Path(__file__).resolve().parents[1]
# Blackfly S BFS-U3-51S5C-BD, EMVA 1288 data, red at 630 nm.
PIXEL_UM=3.45
QE=.4412
READOUT=2.53
FULL_WELL=11121
STOP=.30  # ideal square in direction cosines, centered on the optical axis
from wafer_design import ANGLE, CENTERS, RED, EXTRA
WINDOWS=np.vstack([CENTERS,EXTRA])
BLOCKS=(WINDOWS[:,None,:]+RED).reshape(-1,2)
for idx in ([0,1,2,3,4,5],[0,1,2,3,7,8]):
    coords=BLOCKS.reshape(9,25,2)[idx].reshape(-1,2)
    require(len(np.unique(coords,axis=0))==150, "disjoint six patches")
require(np.max(abs(CENTERS[:6]*ANGLE-SENSORS[:6]*BASE.wavelength/BASE.pitch))<1e-12,
        "six sensor centers")
require(np.all(CENTERS[-1]==[2,118]),"nearest red site for alternative tilt")


def footprint(t):
    # A second normalization check against saved patch sums is required
    # before reusing the phasor maps for pixel projection.
    return (t.pitch*t.panel*12/t.wavelength)**2


def moments(data,t,fill):
    a=data.copy()
    a*=(t.ridge**2-1)*fill.transpose(2,0,1)[:,None]
    a[:2,[0,-1]]*=.5
    a[2,-1]=0
    return a


def project(m,t,n=3,offset=(0.,0.)):
    """Integrate each active photosite. No interpolation or demosaicing."""
    centers=(BLOCKS+offset)*ANGLE
    require(np.max(np.abs(centers),axis=1).min()-.5*ANGLE>STOP,"blocked red pixel")
    b,w=pupil(centers,n,ANGLE*.5)
    # No part of any photosite crosses the entrance pupil.
    require(ANGLE*(np.linalg.norm(BLOCKS+offset,axis=1).max()+2**-.5) < NA,"red pixel clipping")
    return footprint(t)*(direct(m,t,0,b).reshape(len(WINDOWS),25,-1) @ w)


def verify(m,t,reference):
    xy=SENSORS*t.wavelength/t.pitch
    b,w=pupil(xy,5,HALF_WIDTH)
    counts=footprint(t)*(direct(m,t,0,b).reshape(7,-1) @ w)
    residual=np.max(abs(counts-reference))
    require(residual<5e-10,"volume and saved readings")
    return float(residual)


def read_case(path,outdir,check=False,alignment=False):
    record=json.loads(path.read_text(encoding="utf8"))
    t=replace(dict(bank())[record['id']],dx=record['parameters']['dx'])
    require(t.panel==3 and parameters(t)==record['parameters'],"input geometry")
    profile=record.get("exposure")
    if profile and (profile["rms"] or profile["blur"]):
        p=dict(exposures())[path.name.split('_')[0]]
        require(json.loads(json.dumps(p.__dict__))==profile,"prescribed perturbations")
        fill,stats=geometry(t,p)
        require(stats==record['geometry'],"fabrication geometry")
    else:
        shape=np.kron(t.pixels(),np.ones((t.grid(t.pitch),)*2,bool))
        fill=edge_fill(shape)[...,:3]
    results=[]
    for axis in (0,1):
        with np.load(path.with_name(path.stem+f"_{axis}.npz"),allow_pickle=False) as z:
            m=moments(z['total'],t,fill)
        err=verify(m,t,record["outputs"][axis][-1]["counts"])
        standard=project(m,t)
        row=dict(nominal=standard.tolist(),reprojection=err)
        if check:
            refined=project(m,t,5)
            row["quadrature"]=float(np.max(np.abs(standard-refined)))
            require(row["quadrature"]<2e-15,"red pixel integral")
        if alignment:
            for key,offset in [("offsetX",(.5,0)),("offsetY",(0,.5)),("offsetXY",(-.5,.5))]:
                row[key]=project(m,t,offset=offset).tolist()
        results.append(row)
        del m
    dst=outdir/path.name
    tmp=dst.with_suffix(".tmp")
    tmp.write_text(json.dumps(results,sort_keys=True,separators=(",",":"),allow_nan=False)+"\n",
                   encoding="utf8",newline="\n")
    tmp.replace(dst)
    return results


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--input",type=Path,default=ROOT/"build/yee")
    ap.add_argument("--output",type=Path,default=ROOT/"build/pixels")
    ap.add_argument("--dx",type=float,default=5.)
    ap.add_argument("--cases",nargs="+",required=True)
    ap.add_argument("--check",action="store_true")
    ap.add_argument("--alignment",action="store_true")
    ap.add_argument("--resume",action="store_true")
    args=ap.parse_args()
    args.output.mkdir(exist_ok=True,parents=True)
    for name in args.cases:
        require(Path(name).name==name and name[0].isalpha(),"case name")
        source=args.input/f"{name}_{args.dx:.5f}.json"
        saved=args.output/source.name
        if args.resume and saved.is_file():
            rows=json.loads(saved.read_text(encoding="utf8"))
            if len(rows[0]['nominal'])==len(WINDOWS) and all(not enabled or all(k in d for d in rows) for enabled,k in
                   [(args.check,'quadrature'),(args.alignment,'offsetX')]):
                continue
        t0=perf_counter()
        records=read_case(source,args.output,check=args.check,alignment=args.alignment)
        print(name,"red areas ppm",np.round(np.mean([r['nominal'] for r in records],axis=0).sum(1)*1e6,5),
              "seconds",round(perf_counter()-t0,2),flush=True)


if __name__=="__main__":
    main()
