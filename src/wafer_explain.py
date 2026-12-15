"""Trace the fixed six-window comparison without choosing another layout.

Only ratios or rankings within a calculation are comparable. Treating
read variance as a shift is a diagnostic of the decoder, not an exact
statistical distance for the Poisson plus Gaussian experiment.
"""
from pathlib import Path
import json
import argparse
import numpy as np

from masks import require
from wafer_camera import ANGLES, DATA, FRAME, NEGATIVE, Sensor, expectation, pixels, seed_name
from wafer_design import RED, features
from wafer_pixels import WINDOWS, QE
from wafer_runs import BASE, bank


def thin(radius=None, area=3, order=8):
    """Scalar aperture with optional untruncated Gaussian illumination.

    Integrate the scalar field over the actual occupied squares (x and y
    with separate quadratures), then integrate power over the red sites.
    Coordinates are in 100 nm squares, with the waist on the panel center.
    """
    g,w=np.polynomial.legendre.leggauss(area)
    offsets=np.stack(np.meshgrid(g,g),axis=-1).reshape(-1,2)*.5
    points=WINDOWS[:,None,None,:]+RED[None,:,None,:]+offsets[None,None,:,:]
    x,y=(points.reshape(-1,2)/1440.).T
    g,w1=np.polynomial.legendre.leggauss(order)
    z=np.arange(-18,18)[:,None]+(g+1.)*.5
    weight=w1*.5 if radius is None else w1*.5*np.exp(-(z*BASE.pitch/radius)**2)
    def transform(t):
        return (np.exp(-2j*np.pi*t[:,None,None]*z)*weight).sum(2)
    fx,fy=transform(x),transform(y)
    mask=dict(bank())["cleanA"].pixels().astype(float)
    clean=((fy@mask)*fx).sum(1)
    i=np.arange(9)
    missing=fy[:,3+12*(i//3)]*fx[:,5+12*(i%3)]
    intensity=abs(clean[:,None]-missing)**2
    return intensity.T.reshape(9,9,25,-1)@(.25*np.outer(w,w).ravel())


def distances(x,mode):
    u,v=np.triu_indices(9,1)
    out={}
    for label,ix in ANGLES.items():
        if label=="tilt":
            continue
        values=x[:,ix]
        if mode=="summed":
            values=values.sum(2,keepdims=True)
        d=((np.sqrt(values[u])-np.sqrt(values[v]))**2).sum(2)
        sums=d.sum(1)
        k=int(sums.argmin())
        out[label]=dict(pair=[int(u[k]+1),int(v[k]+1)],minimum=float(sums[k]),
                        median=float(np.median(sums)),terms=d[k].tolist(),
                        pairs=sums.tolist())
    return out


def bank_metrics(values):
    require(values.shape==(9,9,25) and values.min()>=0,"nine windows of 25 sites")
    result=dict(means=values.sum(axis=2).tolist())
    for mode in ("summed","pixels"):
        result[mode]=distances(values,mode)
    return result


def screen():
    x=thin()
    y=thin(3000.)
    require(np.allclose(x.sum(2),features(WINDOWS).T,rtol=1.e-12,atol=1.e-10),
            "flat scalar integral")
    require(np.allclose(y,thin(3000.,area=5,order=11),rtol=1.e-9,atol=1.e-10),
            "focused scalar integral")
    return dict(uniform=bank_metrics(x),gaussian=bank_metrics(y))


def optical(p):
    det=Sensor()
    signal=p*FRAME*det.transmission*QE
    obs=expectation(p,FRAME,det,1)
    return dict(signal=bank_metrics(signal),background=bank_metrics(obs),
                decoder=bank_metrics(obs+det.read**2))


def diagnostic(root):
    def load(name):
        return json.loads((root/(name+".json")).read_text("utf8"))
    from wafer_refine import predictions
    im=load("pixels")
    out=screen()
    for focus,mesh in (("flat",10.),("beam",10.),("plane",5.)):
        out[focus+str(int(mesh))]=optical(pixels(im,focus,mesh)[1:])
    for data,key in (("challenge","beamMid"),("refine","beam5")):
        out[key]=optical(predictions(load(data),"beam")[1:])
    return out


def effects(t,trials):
    """Paired re-draw to isolate site background and electronic noise.

    Each stage retains all counts from the previous one. The raw read
    noise is Gaussian, the variance shift appears only in the score.
    This control uses new independent streams, separate from camera.csv.
    """
    from wafer_camera import classifier, rng, reports
    from wafer_pixels import FULL_WELL
    det=Sensor()
    signal=t*FRAME*det.transmission*QE
    total=expectation(t,FRAME,det,1)
    background=det.dark+FRAME*det.transmission*QE*det.veil
    require(np.max(abs(total-signal-background))<1.e-9,"uniform background")
    require(np.max(total)+12*np.sqrt(np.max(total))<FULL_WELL,"low charge")
    cases=[("signal",signal,0.),("background",total,0.),("readout",total,det.read**2)]
    acc,models={},{}
    for stage,b,var in cases:
        acc[stage]={}
        for name,idx in ANGLES.items():
            for mode in ("summed","pixels"):
                def select(a,ix=idx,summed=mode=="summed"):
                    return a[:,ix].sum(2) if summed else a[:,ix].reshape(len(a),-1)
                rule=classifier(select(b),var*(25 if mode=="summed" else 1))
                models[stage,name,mode]=(rule,select)
                acc[stage][name,mode]=np.zeros((9,9),dtype=np.int64)
    noise=[rng("trace/"+s[0]) for s in cases]
    for j in range(9):
        for start in range(0,trials,1024):
            shape=(min(1024,trials-start),9,25)
            image=noise[0].poisson(signal[j],size=shape)
            for stage,_,_ in cases:
                if stage=="background":
                    image=image+noise[1].poisson(background,size=shape)
                    require(image.max()<FULL_WELL,"no clipping")
                elif stage=="readout":
                    image=image+noise[2].normal(scale=det.read,size=shape)
                for key,matrix in acc[stage].items():
                    rule,select=models[(stage,*key)]
                    pred=rule(select(image))
                    matrix[j]+=np.bincount(pred,minlength=9)
    for stage,b,_ in cases:
        meta=dict(test=stage,profile="beam",mesh=10.,library="matched-absolute",window="nominal")
        yield from reports(acc[stage],FRAME,meta,trials,float(b.max()),0)


if __name__=="__main__":
    from wafer_camera import save, REPLICATES
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--data",type=Path,default=DATA)
    ap.add_argument("--output",type=Path,required=True)
    args=ap.parse_args()
    obj=diagnostic(args.data)
    args.output.mkdir(parents=True,exist_ok=True)
    (args.output/"trace.json").write_text(json.dumps(obj,indent=1,allow_nan=False)+"\n",
                                         encoding="ascii",newline="\n")
    raw=json.loads((args.data/"pixels.json").read_text("utf8"))
    save(args.output/"ablation.csv",effects(pixels(raw,"beam")[1:],REPLICATES))
