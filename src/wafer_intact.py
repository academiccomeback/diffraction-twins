"""Add an intact option to the six-window transfer tests at fixed total dose.

See results/wafer/intact.md. Calibrate against an independent population
of synthetic clean readings. Reuse every positive transfer draw, and keep
the full confusion tables before and after applying the alarm threshold.
"""
import argparse
import csv
import json
from pathlib import Path
import numpy as np

from masks import require
from wafer_camera import (DATA, ANGLES, REPLICATES, NEGATIVE, Sensor, rng, pixels,
                          draw, expectation, pack)
from wafer_challenge import MODES, flatfield, settings
from wafer_refine import predictions

TOTAL=10**9
TRAIN=65536
CLEAN=REPLICATES*9
RANK=(99*(TRAIN+1)+99)//100
INSTRUMENT=Sensor(gain_sd=.005)
LAYOUTS=("designed","tenths")
STRATEGIES=("transfer","before","drift-before","independent")


class Rule:
    """Each column is the gain of one possible deletion over intact."""
    def __init__(self,reference,paired,layout):
        self.windows=ANGLES[layout]
        self.paired=paired
        n=TOTAL//(1+paired)
        means=expectation(reference,n,INSTRUMENT,1)
        self.mu=means[:,self.windows].sum(2)
        self.read_variance=25*INSTRUMENT.read**2
        if paired:
            delta=(means[1:]-means[0])[:,self.windows].sum(2)
            variance=2*(means[0]+INSTRUMENT.read**2)[self.windows].sum(1)
            self.weight=(delta/variance).T
            self.cost=.5*(delta**2/variance).sum(1)
        else:
            v=self.mu+self.read_variance
            self.weight=(np.log(v[1:])-np.log(v[0])).T
            self.cost=(v[1:]-v[0]).sum(1)

    def scores(self,z):
        x=z[:,self.windows].sum(2)
        y=x if self.paired else x+self.read_variance
        return y@self.weight-self.cost

    def check(self,z):
        """Recompute the score without dropping any candidate-independent terms."""
        x=z[:8,self.windows].sum(2)
        if self.paired:
            d=self.mu-self.mu[0]
            var=2*(self.mu[0]+self.read_variance)
            raw=-.5*(((x[:,None]-d)**2)/var).sum(2)
        else:
            h=self.mu+self.read_variance
            raw=((x[:,None]+self.read_variance)*np.log(h)-h).sum(2)
        np.testing.assert_allclose(self.scores(z[:8]),raw[:,1:]-raw[:,[0]],rtol=1e-10,atol=2e-9)


def frames(random,final,first,count):
    n=TOTAL if first is None else TOTAL//2
    for offset in range(0,count,1024):
        shape=(min(1024,count-offset),9,25)
        x,a,_=draw(random,shape,final,n,INSTRUMENT,1)
        require(a==0,"final saturation")
        if first is not None:
            y,b,_=draw(random,shape,first,n,INSTRUMENT,1)
            require(b==0,"reference saturation")
            x-=y
        yield x


# Exploratory follow-up to the fixed 1% rule. No new draws or settings.
TARGETS=(1,10,50,100)   # nominal alarms per thousand


def cutoffs(sample):
    info={}
    for p in TARGETS:
        rank=((1000-p)*(TRAIN+1)+999)//1000
        value=float(sample[rank-1])
        require(sample[rank-2]<value<sample[rank],"sweep threshold tie")
        info[str(p)]=dict(threshold=value,n=TRAIN,rank=rank,
                          alarms=int(np.count_nonzero(sample>value)))
    return info


def diagnostic(parts,calibration,primary):
    """Positive records are in order by deletion site, following all clean draws."""
    peaks=np.concatenate([v for v,_ in parts])
    best=np.concatenate([b for _,b in parts])
    require(len(peaks)==len(best)==2*CLEAN and np.isfinite(peaks).all(),"test scores")
    intact,deleted=peaks[:CLEAN],peaks[CLEAN:]
    hits=best[CLEAN:]==np.repeat(np.arange(9),REPLICATES)
    rates={}
    for key,spec in calibration.items():
        t=spec["threshold"]
        alarms=deleted>t
        rates[key]=dict(false=int(np.count_nonzero(intact>t)),
                        miss=int(np.count_nonzero(~alarms)),
                        correct=int(np.count_nonzero(alarms & hits)),
                        wrong=int(np.count_nonzero(alarms & ~hits)))
    require(all(primary[k]==v for k,v in rates["10"].items()),"original 1% counts")
    clean,edited=np.sort(intact),np.sort(deleted)
    select=[0]+[(CLEAN*p+99)//100-1 for p in (5,50,95)]+[-1]
    result=dict(counts=rates,pairs=CLEAN**2,**ordering(clean,edited),
                intact=clean[select].tolist(),deleted=edited[select].tolist())
    return result,(clean,edited)


def ordering(clean,edited):
    # Count wins and ties without forming a quadratic score array.
    lower=np.searchsorted(clean,edited,side="left")
    upper=np.searchsorted(clean,edited,side="right")
    return dict(wins=int(lower.sum(dtype=np.int64)),ties=int((upper-lower).sum(dtype=np.int64)))


def across(pool,tests):
    """Each edited setting against each other clean setting, with one fixed rule."""
    for key,(intact,edited) in pool.items():
        model,name,mode,library,layout=key.split("|")
        others={}
        for i in range(1,9):
            tag="stress"+str(i)
            if tag==name:continue
            source="|".join([model,tag,mode,library,layout])
            others[tag]=ordering(pool[source][0],edited)
        tests[key]["other"]=others
        if (model,mode,layout)==("10","transfer","designed"):
            # Interactive example. Keep exact tail counts at each integer,
            # even in the tails too small to see in a histogram.
            cuts=np.arange(-90,131)
            tests[key]["tails"]={
                k:(CLEAN-np.searchsorted(x,cuts,side="right")).tolist()
                for k,x in (("intact",intact),("deleted",edited))}


def calibration(label,bank,sweep=None):
    rules={}
    summary={}
    for paired in (False,True):
        first=bank[0] if paired else None
        branch="pair" if paired else "single"
        stream=rng("intact/train/"+label+"/"+branch)
        peaks={k:[] for k in LAYOUTS}
        for k in LAYOUTS:
            rules[paired,k]=Rule(bank,paired,k)
        for i,z in enumerate(frames(stream,bank[0],first,TRAIN)):
            for k in LAYOUTS:
                rule=rules[paired,k]
                if i==0:rule.check(z)
                peaks[k].append(rule.scores(z).max(1))
        for k,parts in peaks.items():
            sample=np.sort(np.concatenate(parts))
            require(len(sample)==TRAIN and np.isfinite(sample).all(),"calibration data")
            cut=float(sample[RANK-1])
            require(sample[RANK-2]<cut<sample[RANK],"threshold tie")
            rules[paired,k].cut=cut
            key="|".join((label,branch,k))
            summary[key]=dict(threshold=cut,n=TRAIN,rank=RANK,alarms=int(np.count_nonzero(sample>cut)))
            if sweep is not None:
                choices=cutoffs(sample)
                require(choices["10"]==summary[key],"original cutoff")
                sweep["calibration"][key]=choices
    return rules,summary


def study(name,mesh,mode,truth,first,choices,sweep=None,pool=None):
    """Keep the positive-test streams in the same order as the original experiments."""
    pair=mode!="transfer"
    assert pair==(first is not None)
    n=TOTAL//(1+pair)
    tag=name+"-"+mode+"/"+str(n)
    if name=="nominal":
        tag="intact/control/"+mesh+"/"+tag
    clean=rng("intact/test/"+tag)
    changed=rng(tag)
    rules={(s,k):choice[pair,k] for s,choice in choices.items() for k in LAYOUTS}
    matrices={key:np.zeros((10,10),dtype=np.int64) for key in rules}
    below={key:np.zeros((9,9),dtype=np.int64) for key in rules}
    trace={k:[] for k in rules} if sweep is not None else {}
    for row,signal in enumerate(truth):
        source=changed if row else clean
        for i,z in enumerate(frames(source,signal,first,REPLICATES if row else CLEAN)):
            for key,rule in rules.items():
                if i==0 and row in (0,1):
                    rule.check(z)
                score=rule.scores(z)
                best=score.argmax(1)
                peak=score.max(1)
                if key in trace:
                    trace[key].append((peak,best))
                alarm=peak>rule.cut
                guess=np.where(alarm,1+best,0)
                matrices[key][row]+=np.bincount(guess,minlength=10)
                if row:
                    below[key][row-1]+=np.bincount(best[~alarm],minlength=9)
    for key,q in matrices.items():
        label,layout=key
        full="|".join((mesh,name,mode,label,layout))
        forced=q[1:,1:]+below[key]
        require(np.all(forced.sum(1)==REPLICATES) and q[0].sum()==CLEAN,"trial balance")
        alarm=int(q[0,1:].sum())
        miss=int(q[1:,0].sum())
        right=int(np.trace(q[1:,1:]))
        result=dict(matrix=q.tolist(),withheld=below[key].tolist(),
                    false=alarm,miss=miss,wrong=CLEAN-miss-right,correct=right)
        if key in trace:
            bank="|".join((label,"pair" if pair else "single",layout))
            row_data,distribution=diagnostic(trace[key],sweep["calibration"][bank],result)
            sweep["tests"][full]=row_data
            if pool is not None:
                pool[full]=distribution
        yield full,result


def held(table,setting):
    field=flatfield(setting)
    def power(k):
        a,b=[np.asarray(v["red"]) for v in table[setting.tag+"_"+k]["pixels"]]
        return (a*setting.x_fraction+b*(1-setting.x_fraction))*field
    truth=np.array([power(k) for k in NEGATIVE])
    references=[None,truth[0],power("drift"),power("independent")]
    for mode,first in zip(STRATEGIES,references,strict=True):
        yield mode,truth,first


def compare(decisions,scores,mesh):
    count=0
    with scores.open(encoding="ascii",newline="") as f:
        for row in csv.DictReader(f):
            layout=row["layout"]
            if (layout not in LAYOUTS or not row["test"].startswith("stress") or
                row["readout"]!="summed" or int(row["incident_total"])!=TOTAL):continue
            name,mode=row["test"].split("-",1)
            if mode=="matched":continue
            label="10" if mesh=="10" else row["library"]
            key="|".join((mesh,name,mode,label,layout))
            d=decisions[key]
            forced=np.asarray(d["matrix"])[1:,1:]+np.asarray(d["withheld"])
            require(forced.tolist()==json.loads(row["confusion"]),"recovered transfer counts "+key)
            count+=1
    require(count==(64 if mesh=="10" else 128),"transfer coverage")


def run(src,scores,which,sweep=None):
    levels=["10"] if which in ("pilot","challenge") else ["10","20/3"]
    banks={"10":pixels(pack(src,"pixels"),"beam")}
    if len(levels)>1:
        banks["20/3"]=predictions(pack(src,"challenge"),"beam")
    decisions={}
    cal={}
    rules={}
    for k in levels:
        rules[k],info=calibration(k,banks[k],sweep)
        cal.update(info)
        for mode,first in [("transfer",None),("before",banks[k][0])]:
            decisions.update(study("nominal",k,mode,banks[k],first,{k:rules[k]},sweep))
        print("Nominal intact test",k,flush=True)
    if which in ("pilot","nominal"):
        return dict(calibration=cal,tests=decisions)
    for mesh,file in zip(levels,("challenge","refine")):
        if which=="refine" and file=="challenge":continue
        table=pack(src,file)
        choices={"10":rules["10"]} if mesh=="10" else rules
        pool={}
        for s in settings():
            if s.tag not in MODES:continue
            for mode,truth,first in held(table,s):
                decisions.update(study(s.tag,mesh,mode,truth,first,choices,sweep,pool))
            print("Intact and changed",mesh,s.tag,flush=True)
        compare(decisions,scores/(file+".csv"),mesh)
        if sweep is not None:
            across(pool,sweep["tests"])
    return dict(calibration=cal,tests=decisions)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--data",type=Path,default=DATA)
    ap.add_argument("--scores",type=Path)
    ap.add_argument("--output",type=Path,required=True)
    ap.add_argument("--group",choices=("all","pilot","nominal","challenge","refine"),default="all")
    a=ap.parse_args()
    sweep=dict(calibration={},tests={})
    result=run(a.data,a.scores or a.data,a.group,sweep)
    if a.group!="all":
        require(a.output.resolve()!=DATA.resolve(),"partial runs use a separate directory")
    a.output.mkdir(parents=True,exist_ok=True)
    for name,record in [("intact",result),("thresholds",sweep)]:
        with (a.output/(name+".json")).open("w",encoding="ascii",newline="\n") as f:
            json.dump(record,f,ensure_ascii=True,allow_nan=False,sort_keys=True,separators=(",",":"))
            f.write("\n")
    print("Intact matrices",len(result["tests"]))
