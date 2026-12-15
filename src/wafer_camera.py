"""Count experiments for a single missing square, given its motif and local site.

Every score is conditional on the bank described by its row. An edit occurs
in one copy. Labels are equiprobable. Matching templates are an optimistic
control. This program does not fit measurements, search for a local edit, or
estimate the frequency of defects on manufactured wafers.
"""
import argparse
from collections import defaultdict
import csv
from dataclasses import dataclass
import hashlib
import json
from pathlib import Path

import numpy as np
from masks import require
from wafer_pixels import FULL_WELL, QE, READOUT

ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT/"results"/"wafer"
HOLES=["hole"+str(i) for i in range(9)]
NEGATIVE=["cleanA"]+HOLES
BPAIR=["addB","dropB"]
ANGLES={"tilt":[6],"grid":[0,1,2,3],"tenths":[0,1,2,3,4,5],"designed":[0,1,2,3,7,8]}
PHOTONS=(10**7,10**8,10**9,10**10)
REPLICATES=8192
# Assumptions, apart from the sensor parameters imported above.
THROUGHPUT=.60
VEIL=2e-8   # incident fraction per red pixel, before throughput
DARK=1.      # electrons per independent exposure per red pixel
FRAME=10**9  # maximum nominal incident budget per frame


def rng(seed):
    # Stable substreams keep different panels, budgets and stress tests
    # separate. Criteria and estimators never depend on the simulated draws.
    digest=hashlib.sha256(("wafer-20261214/"+seed).encode("ascii")).digest()
    return np.random.default_rng(int.from_bytes(digest[:16],"little"))


def seed_name(label,dx=5.,illumination="plane"):
    return ("" if illumination=="plane" else illumination+"_")+f"{label}_{dx:.5f}"


def pack(path,name):
    return json.loads((path/(name+".json")).read_text(encoding='utf8'))


def pixels(table,mode,dx=10.,metric="nominal",keys=NEGATIVE):
    return np.array([np.mean([axis[metric] for axis in table[seed_name(k,dx,mode)]],axis=0)
                     for k in keys])


def fields(table,mode,dx=5.,metric='counts',keys=NEGATIVE):
    return np.array([np.mean([axis[-1][metric] for axis in table[seed_name(k,dx,mode)]['outputs']],axis=0)
                     for k in keys])


def adjustment(reference,truth,operation):
    """Optional *ideal* clean reference. No access to a faulty target."""
    require(reference.shape==truth.shape,"reference shape")
    if operation=="paired":
        # Transfer the additive defect response from the simulated library.
        return np.maximum(truth[0]+reference-reference[0],0.)
    require(operation=="absolute","unknown calibration")
    return reference


def classifier(means,variance=0.):
    """Poisson log score with read variance folded into a common offset.

    At zero read variance this is exactly the Poisson maximum-likelihood
    rule. Otherwise the shifted-Poisson score is an approximation. The read
    noise in the measurements themselves is sampled separately as Gaussian.
    """
    modal=means+variance
    require(np.min(modal)>0,"positive detector means")
    # The log probability of the first class is a common term.
    weight=(np.log(modal)-np.log(modal[0])).T
    offset=(modal-modal[0]).sum(1)
    def predict(x):
        return np.argmax((x+variance)@weight-offset,axis=1)
    return predict


@dataclass(frozen=True)
class Sensor:
    transmission: float = THROUGHPUT
    veil: float = VEIL
    dark: float = DARK
    gain_sd: float = 0.       # shared scale error, redrawn with each specimen
    response_sd: float = 0.   # per-site residual, fixed across its subframes
    read: float = READOUT
    step: float = 0.         # optional digitization trial, in electrons per raw code


def expectation(p,n,sensor,frames):
    return n*sensor.transmission*QE*(p+sensor.veil)+frames*sensor.dark


def draw(random,shape,t,n,sensor,frames):
    """Electrons in raw red photosites, after removal of a known bias.

    A specimen with a fixed signal has independent shot noise in disjoint
    sites and frames. The alternative near-grid tilt shares sites with the
    vertical patch and is evaluated as a separate exposure. No decoder ever
    uses both. No demosaicing or post-processing is applied.
    """
    per=n/frames*sensor.transmission*QE*(t+sensor.veil)
    if sensor.gain_sd:
        per=per*(1+sensor.gain_sd*random.standard_normal((shape[0],1,1)))
    if sensor.response_sd:
        per=per*(1+sensor.response_sd*random.standard_normal(shape))
    per=per+sensor.dark
    # Use Poisson additivity when the saturation tail is negligible. A
    # 12-sigma guard is conservative here. Also check the actual sums.
    cap=FULL_WELL
    peak=float(np.max(per))
    if sensor.step:
        # Isolate digitization sensitivity. Assumed black offset 64 raw
        # codes. Treat temporal rms as including uniform ADC quantization,
        # to avoid double-counting its variance. No measured transfer curve.
        require(sensor.read**2>sensor.step**2/12,"valid ADC variance")
        rms=np.sqrt(sensor.read**2-sensor.step**2/12)
        output=np.zeros(shape)
        saturated=0
        for _ in range(frames):
            charge=random.poisson(per,size=shape)
            analog=np.minimum(charge,cap)+random.normal(scale=rms,size=shape)
            code=64+np.rint(analog/sensor.step)
            saturated+=np.count_nonzero((charge>=cap)|(code>=4095))
            output+=sensor.step*(np.clip(code,0,4095)-64)
        return output,int(saturated),peak
    if peak+12*np.sqrt(peak)<cap:
        charge=random.poisson(frames*per,size=shape)
        require(np.max(charge)<frames*cap,"unexpected saturation")
        saturated=0
    else:
        charge=np.zeros(shape)
        saturated=0
        for _ in range(frames):
            frame=random.poisson(per,size=shape)
            saturated+=np.count_nonzero(frame>=cap)
            charge+=np.minimum(frame,cap)
    # Measured input-referred temporal noise. Do not count ADC noise twice.
    raw=charge+random.normal(scale=sensor.read*np.sqrt(frames),size=shape)
    return raw,int(saturated),peak


def reports(conf,n,condition,trials,peak,saturated):
    for (layout,mode),matrix in conf.items():
        count=len(matrix)*trials
        assert int(matrix.sum())==count
        hits=int(np.trace(matrix))
        pair=condition["test"].endswith(("-before","-independent"))
        yield dict(**condition,photons=n,incident_total=n*(1+int(pair)),
                   frames_total=0 if mode=="ideal" else ((n+FRAME-1)//FRAME)*(1+int(pair)),
                   layout=layout,readout=mode,
                   classes=len(matrix),per_class=trials,correct=hits,total=count,
                   accuracy=f"{hits/count:.10f}",worst_correct=int(np.diag(matrix).min()),
                   peak_per_frame=f"{peak:.5f}",saturation=saturated,
                   confusion=json.dumps(matrix.tolist(),separators=(',',':')))


def camera(truth,reference,n,condition,trials,sensor=Sensor()):
    require(truth.shape==reference.shape and truth.shape[1:]==(9,25),"camera bank")
    nclasses=len(truth)
    frames=(n+FRAME-1)//FRAME
    mu=expectation(reference,n,sensor,frames)
    bank={}
    conf={}
    for key,idx in ANGLES.items():
        for mode in ["summed","pixels"]:
            def flatten(a,idx=idx,summed=mode=="summed"):
                return a[:,idx].sum(2) if summed else a[:,idx].reshape(len(a),-1)
            rule=classifier(flatten(mu),frames*sensor.read**2*(25 if mode=="summed" else 1))
            bank[key,mode]=(rule,flatten)
            conf[key,mode]=np.zeros((nclasses,nclasses),dtype=np.int64)
    random=rng(condition['test']+'/'+str(n))
    saturated=0
    peak=0.
    for j in range(nclasses):
        for step in range(0,trials,1024):
            size=min(trials-step,1024)
            measurement,full,maximum=draw(random,(size,9,25),truth[j],n,sensor,frames)
            peak=max(peak,maximum)
            saturated+=full
            for key,(rule,flatten) in bank.items():
                guess=rule(flatten(measurement))
                conf[key][j]+=np.bincount(guess,minlength=nclasses)
    yield from reports(conf,n,condition,trials,peak,saturated)


def frame_pair(truth,library,clean,before,n,condition,trials,sensor=Sensor()):
    """A separate, noisy before image at the same nominal incident dose.

    Score the difference against a library of predicted changes. The weights
    use two clean images' estimated variance under the nominal library. No
    unknown profile, fault position, or noise-free control reaches the rule.
    Each row costs 2*n incident photons, half before and half after.
    """
    require(truth.shape==library.shape==(9,9,25) and before.shape==(9,25),"before and after")
    frames=(n+FRAME-1)//FRAME
    nominal=expectation(library,n,sensor,frames)
    base=expectation(clean,n,sensor,frames)
    bank={}
    conf={}
    for key,idx in ANGLES.items():
        for mode in ("summed","pixels"):
            def flatten(a,idx=idx,summed=mode=="summed"):
                return a[:,idx].sum(2) if summed else a[:,idx].reshape(len(a),-1)
            delta=flatten(nominal-base)
            variance=2*flatten((base+frames*sensor.read**2)[None])[0]
            weights=(delta/variance).T
            offset=.5*(delta**2/variance).sum(1)
            bank[key,mode]=(flatten,weights,offset)
            conf[key,mode]=np.zeros((9,9),dtype=np.int64)
    random=rng(condition["test"]+"/"+str(n))
    saturated=0
    peak=0.
    for j in range(9):
        for step in range(0,trials,1024):
            size=min(trials-step,1024)
            x,a,c=draw(random,(size,9,25),truth[j],n,sensor,frames)
            y,b,d=draw(random,(size,9,25),before,n,sensor,frames)
            peak=max(peak,c,d)
            saturated+=a+b
            for key,(flatten,weight,offset) in bank.items():
                guess=np.argmax(flatten(x-y)@weight-offset,axis=1)
                conf[key][j]+=np.bincount(guess,minlength=9)
    yield from reports(conf,n,condition,trials,peak,saturated)


def ideal(truth,ref,n,condition,trials):
    require(truth.shape==ref.shape and truth.shape[1:]==(7,),"ideal bank")
    conf={}
    for key,idx in list(ANGLES.items())[:3]:
        mat=np.zeros((len(ref),len(ref)),dtype=np.int64)
        random=rng(condition["test"]+"/"+key+"/"+str(n))
        score=classifier(n*ref[:,idx])
        for j,row in enumerate(truth):
            y=random.poisson(n*row[idx],size=(trials,len(idx)))
            mat[j]=np.bincount(score(y),minlength=len(ref))
        conf[key,'ideal']=mat
    yield from reports(conf,n,condition,trials,0.,0)


def ideal_study(table,trials=REPLICATES):
    for tag,site,grid,window,keys,slot in [
        ("panel","plane",5.,"counts",NEGATIVE,slice(1,None)),
        ("small","plane",5.,"narrow",NEGATIVE,slice(1,None)),
        ("large","plane",5.,"wide",NEGATIVE,slice(1,None)),
        ("pair","plane",5.,"counts",BPAIR,slice(None)),
        ("coarse","plane",10.,"counts",NEGATIVE,slice(1,None)),
        ("spot","beam",10.,"counts",NEGATIVE,slice(1,None)),
    ]:
        array=fields(table,site,grid,window,keys)[slot]
        for n in PHOTONS:
            c=dict(test=tag,profile=site,mesh=grid,library="matched",window=window)
            yield from ideal(array,array,n,c,trials)
    for op in ["absolute","paired"]:
        truth=fields(table,"plane")
        ref=adjustment(fields(table,"plane",10.),truth,op)
        for n in PHOTONS:
            c=dict(test="transfer-"+op,profile="plane",mesh=5.,library="10nm-"+op,window="counts")
            yield from ideal(truth[1:],ref[1:],n,c,trials)


def camera_study(table,trials=REPLICATES):
    def job(tag,profile="plane",mesh=5.,ref="matched",op="absolute",allcases=False,
            key="nominal",photons=PHOTONS,sensor=Sensor(),task="missing"):
        labels=BPAIR if task=="bpair" else NEGATIVE
        purpose=slice(None) if allcases or task=="bpair" else slice(1,None)
        truth=pixels(table,profile,mesh,key,labels)
        raw=pixels(table,profile if ref=="matched" else ref,mesh,"nominal",labels)
        reference=adjustment(raw,truth,op)
        for n in photons:
            condition=dict(test=tag,profile=profile,mesh=mesh,library=ref+"-"+op,window=key)
            yield from camera(truth[purpose],reference[purpose],n,condition,trials,sensor)
    yield from job("plane")
    yield from job("plane-with-clean",allcases=True)
    yield from job("bpair",task="bpair")
    yield from job("beam",profile="beam",mesh=10.)
    yield from job("beam-with-clean",profile="beam",mesh=10.,allcases=True)
    for profile in ["move","rough","moved"]:
        yield from job(profile,profile,10.)
        for op in ["absolute","paired"]:
            yield from job(profile+"-"+op,profile,10.,"beam",op)
    for metric in ["offsetX","offsetY","offsetXY"]:
        for op in ["absolute","paired"]:
            yield from job(metric+"-"+op,key=metric,op=op,photons=(10**9,))
    for tag,sensor in [
        ("dimmer",Sensor(transmission=.30)),("clear",Sensor(transmission=.90)),
        ("stray",Sensor(veil=2e-7)),("jitter",Sensor(gain_sd=.005,response_sd=.002)),
        ("read",Sensor(read=5.06)),("adc12",Sensor(step=.18*16))
    ]:
        yield from job(tag,photons=(10**8,10**9),sensor=sensor)

    # Match the temporal integration, mesh, camera and illumination budget.
    # For a focused beam the nominal count is over the entire beam.
    from wafer_beam_flux import panel_fraction
    yield from job("flat",profile="flat",mesh=10.)
    for p in ("beam","move","rough","moved","other","trial"):
        scale=panel_fraction(p,10.)
        yield from job(p+"-area",p,10.,photons=tuple(round(n/scale) for n in PHOTONS))
    for p in ("other","trial"):
        yield from job(p,p,10.)
        for op in ("absolute","paired"):
            yield from job(p+"-"+op,p,10.,"beam",op)
    # Cross-resolution transfer. Only the clean additive estimate can
    # see a noise-free blank of the target when op == "paired".
    for op in ("absolute","paired"):
        truth=pixels(table,"plane",5.)
        ref=adjustment(pixels(table,"flat",10.),truth,op)
        for n in PHOTONS:
            c=dict(test="camera-transfer-"+op,profile="plane",mesh=5.,
                   library="10nm-"+op,window="nominal")
            yield from camera(truth[1:],ref[1:],n,c,trials)
    # Change the input polarization mixture with a fixed camera library.
    # The two states are incoherent. This is a power mixture, not a
    # calculation for arbitrary elliptically polarized light.
    raw=np.asarray([[axis["nominal"] for axis in table[seed_name(k)]] for k in NEGATIVE])
    for percent in (51,55,100):
        w=percent*.01
        truth=w*raw[:,0]+(1-w)*raw[:,1]
        for op in ("absolute","paired","matched"):
            ref=truth if op=="matched" else adjustment(raw.mean(1),truth,op)
            for n in (10**8,10**9):
                c=dict(test=f"pol{percent}-"+op,profile="plane",mesh=5.,
                       library="polarization-"+op,window="nominal")
                yield from camera(truth[1:],ref[1:],n,c,trials)
    # Before and after. Calibration on a second sample uses a held-out
    # substrate with the same illumination but independently perturbed
    # edges. The nominal library for all these trials is the centered,
    # geometrically ideal beam. Each score uses two independent exposures.
    smooth=pixels(table,"beam",10.)
    for p in ("beam","move","rough","moved","other","trial"):
        actual=pixels(table,p,10.)
        for q in [p]+({"rough":["other"],"other":["rough"]}.get(p,[])):
            blank=pixels(table,q,10.)[0]
            for n in PHOTONS:
                c=dict(test=p+("-before" if p==q else "-independent"),
                       profile=p,mesh=10.,library="beam-difference-"+q,window="nominal")
                yield from frame_pair(actual[1:],smooth[1:],smooth[0],blank,n,c,trials)


def save(path,rows):
    with path.open('w',encoding='ascii',newline="") as stream:
        writer=None
        for row in rows:
            if writer is None:
                writer=csv.DictWriter(stream,fieldnames=list(row),lineterminator="\n")
                writer.writeheader()
            writer.writerow(row)
            if row['layout']=='tenths' and row['readout']!='pixels':
                print(row['test'],row['photons'],row['accuracy'],flush=True)
                stream.flush()


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--data",type=Path,default=DATA)
    ap.add_argument("--output",type=Path,default=ROOT/"build/camera")
    ap.add_argument("--trials",type=int,default=REPLICATES)
    args=ap.parse_args()
    args.output.mkdir(parents=True,exist_ok=True)
    require(args.trials>=1,"positive replicates")
    save(args.output/"panel.csv",ideal_study(pack(args.data,"panels"),args.trials))
    save(args.output/"camera.csv",camera_study(pack(args.data,"pixels"),args.trials))
