"""One fixed, noisy central deletion, classified before rounding.

This is a single realization. Use camera.csv for frequencies of success.
Six expected and measured window sums and every candidate score are saved.
"""
from pathlib import Path
import argparse
import json
import numpy as np
from masks import require
from wafer_camera import (ANGLES, DATA, FRAME, NEGATIVE, Sensor, classifier, draw,
                          expectation, pixels, rng, seed_name)
from wafer_pixels import WINDOWS


def example(table):
    n=FRAME
    actual=4
    sensor=Sensor()
    layout=ANGLES["designed"]
    readings=pixels(table,"beam",10.,keys=NEGATIVE[1:])
    mu=expectation(readings,n,sensor,1)[:,layout].sum(axis=2)
    noise_tag="film/one-shot"
    measurement,saturated,_=draw(rng(noise_tag),(1,9,25),readings[actual],n,sensor,1)
    require(not saturated,"example site charge clipped")
    x=measurement[0,layout].sum(axis=1)
    var=25*sensor.read**2
    # Subtract the score of a hypothetical fit with predicted mean x.
    # Report the loss relative to that fit, retaining all six addends.
    require(np.min(x+var)>0,"positive offset")
    terms=(mu-x)-(x+var)*np.log1p((mu-x)/(x+var))
    loss=terms.sum(axis=1)
    order=np.argsort(loss)
    prediction=classifier(mu,var)(x[None])[0]
    require(order[0]==prediction and np.min(terms)>-1e-8,"window score")
    return dict(seed=noise_tag,incident=n,actual=actual+1,variance=var,
                windows=WINDOWS[layout].astype(int).tolist(),measured=x.tolist(),
                predicted=mu.tolist(),rows=terms.tolist(),loss=loss.tolist(),
                ranking=(1+order).tolist())


def save(table,out):
    result=example(table)
    out.mkdir(parents=True,exist_ok=True)
    (out/"one.json").write_text(json.dumps(result,indent=2,allow_nan=False)+"\n",
                                 encoding="ascii",newline="\n")
    return result


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--data",type=Path,default=DATA)
    ap.add_argument("--output",type=Path,required=True)
    ap.add_argument("--separate",action="store_true",help="read individual site records")
    a=ap.parse_args()
    if a.separate:
        table={}
        for label in NEGATIVE[1:]:
            key=seed_name(label,10.,"beam")
            table[key]=json.loads((a.data/(key+".json")).read_text(encoding="utf8"))
    else:
        table=json.loads((a.data/"pixels.json").read_text(encoding="utf8"))
    result=save(table,a.output)
    print("observations",np.round(result["measured"]).astype(int))
    print("ranking",result["ranking"],"loss",np.round(result["loss"],3))
