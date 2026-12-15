"""Recalculate the ordering diagnostic on page 42 with different arithmetic.

Reuse the sensor, observations and input powers. Evaluate the two scores
directly. Pool the positive and negative scores and use two stable rankings,
one giving ties to each side. No operating point is fit on the test outcomes.
"""
import argparse
import json
from pathlib import Path
import sys

import numpy as np

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"src"))
from masks import require
from wafer_intact import frames,held,INSTRUMENT
from wafer_challenge import settings,MODES
from wafer_refine import predictions
from wafer_camera import DATA,ANGLES,rng,expectation,pixels,pack

N=73728


def direct(means,observations,paired,windows):
    """Use log1p on a fractional change or subtract two full distance scores."""
    mu=means[:,windows].sum(2)
    x=observations[:,windows].sum(2)
    base=mu[0]+25*INSTRUMENT.read**2
    change=mu[1:]-mu[0]
    if paired:
        clean=((x*x)/(4*base)).sum(1)
        score=clean[:,None]-(((x[:,None,:]-change)**2)/(4*base)).sum(2)
    else:
        score=((x[:,None,:]+25*INSTRUMENT.read**2)*np.log1p(change/base)-change).sum(2)
    return score.max(1)


def order(positive,negative):
    """Sum the zero-based ranks, then subtract within-class pairs."""
    n=len(positive)
    m=len(negative)
    lo=np.argsort(np.concatenate([positive,negative]),kind="stable")
    hi=np.argsort(np.concatenate([negative,positive]),kind="stable")
    wins=int(np.flatnonzero(lo<n).sum(dtype=np.int64))-n*(n-1)//2
    nonloss=int(np.flatnonzero(hi>=m).sum(dtype=np.int64))-n*(n-1)//2
    return wins,nonloss-wins


def rerun(grid):
    bank=(pixels(pack(DATA,"pixels"),"beam") if grid=="10" else
          predictions(pack(DATA,"challenge"),"beam"))
    truth=pack(DATA,"challenge" if grid=="10" else "refine")
    columns={}
    for s in settings():
        if s.tag not in MODES:continue
        for mode,states,prior in held(truth,s):
            if mode not in ("transfer","before"):continue
            paired=prior is not None
            n=10**9//(2 if paired else 1)
            means=expectation(bank,n,INSTRUMENT,1)
            key=s.tag+"-"+mode+"/"+str(n)
            clean,changed=rng("intact/test/"+key),rng(key)
            for i,power in enumerate(states):
                draws=frames(changed if i else clean,power,prior,8192 if i else N)
                for obs in draws:
                    for k in ("designed","tenths"):
                        label="|".join([grid,s.tag,mode,grid,k])
                        columns.setdefault(label,[]).append(direct(means,obs,paired,ANGLES[k]))
    require(len(columns)==32,"two layouts and two rules at every setting")
    return {k:np.concatenate(v) for k,v in columns.items()}


def verify(grid,reference):
    require(order([1,4,5],[2,4,4,7])==(4,2),"tie control")
    cols=rerun(grid)
    delta=0.
    pairs=0
    changes=0
    for key,v in cols.items():
        require(v.shape==(2*N,) and np.isfinite(v).all(),"complete gain arrays")
        dx,name,mode,bank,layout=key.split("|")
        recorded=reference["tests"][key]
        for part,r in zip(["intact","deleted"],[v[:N],v[N:]]):
            observed=np.quantile(r,[0,.05,.5,.95,1],method="inverted_cdf")
            delta=max(delta,float(np.max(np.abs(recorded[part]-observed))))
            if "tails" in recorded:
                require([int(np.count_nonzero(r>t)) for t in range(-90,131)]
                        ==recorded["tails"][part],"integer cutoff counts "+key)
        branch="single" if mode=="transfer" else "pair"
        cal=reference["calibration"]["|".join([bank,branch,layout])]
        for level,info in cal.items():
            alarm=v>info["threshold"]
            require(np.count_nonzero(alarm[:N])==recorded["counts"][level]["false"]
                    and np.count_nonzero(~alarm[N:])==recorded["counts"][level]["miss"],
                    "threshold check "+key)
        for tag in MODES:
            other=cols["|".join((dx,tag,mode,bank,layout))]
            x=recorded if tag==name else recorded["other"][tag]
            count=order(v[N:],other[:N])
            changes+=abs(count[0]-x["wins"])+abs(count[1]-x["ties"])
            pairs+=1
    print(grid,"nm",pairs,"comparisons, maximum score quantile difference",delta,
          "sum of absolute win and tie discrepancies",changes,flush=True)
    # Direct arithmetic can reverse extremely close scores. Bound even the
    # aggregate difference to below 1e-8 of one cell's comparison count.
    require(delta<1e-8 and pairs==256 and changes<N*N*1e-8,"direct ranking check")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--records",type=Path,default=DATA)
    parser.add_argument("--mesh",choices=["10","20/3","both"],default="both")
    args=parser.parse_args()
    src=json.loads((args.records/"thresholds.json").read_text("ascii"))
    for mesh in (["10","20/3"] if args.mesh=="both" else [args.mesh]):
        verify(mesh,src)
