"""Independent numerical check of the shifted Poisson score on the same exposures.

This is a diagnostic added after the optical and detector designs were fixed.
It does not replace any decision rule in the prospective transfer experiment.
Only the baseline sensor is used. There is no quantization, gain jitter or
appreciable clipping in these runs. Published powers and the original random
draws are inputs. The score is evaluated anew from the count and read laws.
"""
from pathlib import Path
import argparse
import csv
import json
import math
import sys

ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT/"results/wafer"
sys.path.insert(0,str(ROOT/"src"))
from masks import require

TESTS=(("beam",10**9),("rough-absolute",10**9),("rough-absolute",10**10),("rough",10**10))
DIRECTIONS={"grid":(0,1,2,3),"designed":(0,1,2,3,7,8),"tenths":(0,1,2,3,4,5)}
REPEATS=8192


def read_csv(folder):
    with (folder/"camera.csv").open(encoding="ascii",newline="")as fp:
        return {(r["test"],int(r["photons"]),r["readout"],r["layout"]):r for r in csv.DictReader(fp)}


def groups():
    for key,n in TESTS:
        for mode in (["summed","pixels"] if n==10**9 else ["summed"]):
            for layout in DIRECTIONS:
                yield key,n,mode,layout


def crosscheck(rows,folder=DATA):
    bank=read_csv(folder)
    require(len(rows)==len(list(groups())),"likelihood coverage")
    for (key,n,mode,layout),r in zip(groups(),rows,strict=True):
        require([key,n,mode,layout]==r["case"],"likelihood comparison identifier")
        source=bank[key,n,mode,layout]
        require(int(source["per_class"])==REPEATS and int(source["saturation"])==0,
                "likelihood exposure assumptions")
        old=json.loads(source["confusion"])
        new=r["convolution"]
        require(r["shifted_hits"]==int(source["correct"]),"shifted score")
        require(len(new)==9 and all(len(row)==9 and sum(row)==REPEATS and
                all(type(x)==int and x>=0 for x in row)for row in new),"convolution confusion matrix")
        require(r["hits"]==sum(new[i][i] for i in range(9)),"convolution accuracy")
        improve,harm,other=r["changes"]
        require(all(type(x)==int and 0<=x<=9*REPEATS for x in r["changes"]),"paired counts")
        require(improve-harm==r["hits"]-r["shifted_hits"],"paired net")
        lo=sum(abs(x-y) for a,b in zip(old,new) for x,y in zip(a,b))//2
        require(lo<=improve+harm+other<=9*REPEATS,"minimum changed decisions")
    print("Checked",len(rows),"paired likelihood comparisons.")


def records(folder=DATA):
    rows=json.loads((folder/"likelihood.json").read_text(encoding="ascii"))
    crosscheck(rows,folder)
    return rows


def log_density(x,mu,sd,span,probe):
    """Poisson plus Gaussian, omitting a common Gaussian normalization.

    Bin observations solely to reuse integer count ranges. Every observation
    enters with its own unrounded value. Each candidate uses a separate
    exponential scale. Cross-check against a much wider scalar sum.
    """
    import numpy as np
    from scipy.special import gammaln, logsumexp
    order=np.argsort(x)
    result=np.zeros((len(x),len(mu)))
    binned=np.floor(x[order]/(4*sd))
    splits=np.flatnonzero(np.diff(binned))+1
    logmu=np.log(mu)
    def peak_count(value,mean):
        # Find the first k for which t(k+1) <= t(k) in the convolution.
        # The ratio decreases in k and increases with both inputs.
        lo=-1
        hi=max(0,math.ceil(value),math.ceil(mean))+1
        while hi>lo+1:
            k=(hi+lo)//2
            if math.log(mean/(k+1))+(value-k-.5)/(sd*sd)>0:
                lo=k
            else:
                hi=k
        return hi
    low,high=float(mu.min()),float(mu.max())
    for ids in np.split(order,splits):
        # Pad the possible locations of the summand's peak, not just
        # the measurements. For a poor prediction these can be far apart.
        a=max(0,peak_count(x[ids[0]],low)-math.ceil(span*sd))
        b=peak_count(x[ids[-1]],high)+math.ceil(span*sd)
        require(a<=b,"count support")
        k=np.arange(a,b+1,dtype=float)
        lp=k[:,None]*logmu[None,:]-mu[None,:]-gammaln(k+1)[:,None]
        peak=lp.max(axis=0)
        weights=np.exp(lp-peak)
        for start in range(0,len(ids),1024):
            ix=ids[start:start+1024]
            u=(x[ix,None]-k[None,:])/sd
            mass=np.exp(-.5*u*u)@weights
            require(np.min(mass)>0,"Poisson sum lost to underflow")
            result[ix]=np.log(mass)+peak
    if probe:
        # Direct log sum for the extrema and median, across all nine candidates.
        # No shared range by observation bins. Include zero and count values
        # past both the largest reading and all predicted means.
        top=max(float(x.max()),float(mu.max()))
        k=np.arange(math.ceil(top+18*(math.sqrt(top)+sd))+2,dtype=float)
        lp=k[:,None]*logmu[None,:]-mu[None,:]-gammaln(k+1)[:,None]
        for j in (0,len(order)//2,-1):
            i=order[j]
            z=logsumexp(lp-.5*((k[:,None]-x[i])/sd)**2,axis=0)
            require(np.max(np.abs(z-result[i]))<2.e-8,"full-range likelihood check")
    return result


def calculate(folder):
    import numpy as np
    import wafer_camera as base
    data=base.pack(folder,"pixels")
    archived=read_csv(folder)
    out=[]
    for tag,n in TESTS:
        c=base.Sensor()
        f=n//10**9
        truth=base.pixels(data,"beam" if tag=="beam"else"rough",10.)[1:]
        test=base.pixels(data,"beam" if tag!="rough"else"rough",10.)[1:]
        # Reconstruct the nominal electron means independently.
        means=(test+2e-8)*n*.60*.4412+f
        require(np.max(np.abs(means-base.expectation(test,n,c,f)))<2e-10,"site means")
        rng=base.rng(tag+"/"+str(n))
        actual=np.repeat(np.arange(9),REPEATS)
        x=np.empty((9*REPEATS,9,25))
        for i in range(9):
            for offset in range(0,REPEATS,1024):
                j=i*REPEATS+offset
                measured,sat,peak=base.draw(rng,(1024,9,25),truth[i],n,c,f)
                require(sat==0 and peak+12*math.sqrt(peak)<11121,"full well")
                x[j:j+1024]=measured
        for mode in (["summed","pixels"] if f==1 else ["summed"]):
            sums=mode=="summed"
            sd=2.53*math.sqrt(f*(25 if sums else 1))
            vals=x.sum(axis=2,keepdims=True) if sums else x
            m=means.sum(axis=2,keepdims=True) if sums else means
            # Omit direction 6, used only for a separate single-window rule.
            scores={k:np.zeros((len(x),9)) for k in DIRECTIONS}
            for w in [0,1,2,3,4,5,7,8]:
                ll=np.zeros((len(x),9))
                for p in range(vals.shape[2]):
                    v=vals[:,w,p]
                    mu=m[:,w,p]
                    z=log_density(v,mu,sd,18,True)
                    short=log_density(v,mu,sd,12,False)
                    delta=float(np.max(np.abs(z-short)))
                    require(delta<2.e-8,f"sensitivity to count truncation {tag} {n} {w} {p} {delta}")
                    ll+=z-z[:,:1]
                for layout,d in DIRECTIONS.items():
                    if w in d:
                        scores[layout]+=ll
            for layout,d in DIRECTIONS.items():
                v=vals[:,list(d)].reshape(len(x),-1)
                mu=m[:,list(d)].reshape(9,-1)
                # Original shifted score in an equivalent common-offset form.
                vv=sd*sd
                old=np.argmax((v+vv)@np.log1p((mu-mu[:1])/(mu[:1]+vv)).T
                              -(mu-mu[:1]).sum(axis=1),axis=1)
                new=np.argmax(scores[layout],axis=1)
                def confusion(guess):
                    return np.bincount(actual*9+guess,minlength=81).reshape(9,9).tolist()
                key=tag,n,mode,layout
                require(confusion(old)==json.loads(archived[key]["confusion"]),"same random trials")
                hit=old==actual
                fixed=new==actual
                changes=[int(np.sum(a)) for a in (fixed&~hit,~fixed&hit,~fixed&~hit&(old!=new))]
                row=dict(case=list(key),shifted_hits=int(hit.sum()),hits=int(fixed.sum()),
                         changes=changes,convolution=confusion(new))
                print(*key,row["shifted_hits"],row["hits"],changes,flush=True)
                out.append(row)
        del x
    crosscheck(out,folder)
    return out


def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument("--data",type=Path,default=DATA)
    a.add_argument("--save",type=Path,help="directory for a new likelihood.json")
    args=a.parse_args()
    rows=calculate(args.data)
    if args.save:
        path=args.save/"likelihood.json"
        path.parent.mkdir(exist_ok=True,parents=True)
        path.write_text(json.dumps(rows,separators=(",",":"))+"\n","ascii",newline="\n")
    else:
        require(rows==records(args.data),"convolution replay")
        print("All paired scores and confusion matrices match.")


if __name__=="__main__":
    main()
