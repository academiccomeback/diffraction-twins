"""Exact detector checks, dyadic decoding and an optional Poisson stress test.

Every discrete magnitude below is computed by integer arithmetic. No measured
data are used. The stress test evaluates model probabilities, not frequencies
from a Monte Carlo simulation. Reduced power excludes the common form factor.
"""
from collections import Counter
import json
from math import comb, prod
from pathlib import Path
from masks import EXAMPLES, repeated, require, sites, points, signature

OUT = Path(__file__).resolve().parents[1]/"results"

CYCLE = {
    4: ((1,0),(0,1),(-1,0),(0,-1)),
    6: ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)),
}


def norm(u, v, order):
    return u*u+v*v+(u*v if order==6 else 0)


def level_sets(dim, mask, order, direction):
    units = [CYCLE[order][sum(j*k for j,k in zip(p,direction)) % order] for p in sites(dim)]
    signs = [1 - 2*(c=="#") for c in mask]
    x,y = (sum(t[k] for t,c in zip(units,mask) if c=="#") for k in (0,1))
    def power(changes):
        return norm(x+sum(signs[i]*units[i][0] for i in changes),
                    y+sum(signs[i]*units[i][1] for i in changes),order)
    freq = Counter(power([i]) for i in range(len(mask)))
    pairs = Counter(power([i,j]) for i in range(len(mask)) for j in range(i))
    require(sum(freq.values())==len(mask) and sum(pairs.values())==comb(len(mask),2), "histogram")
    return dict(amplitude=[x,y],power=norm(x,y,order),one=dict(sorted(freq.items())),
                two=dict(sorted(pairs.items())))


def detector(example, order, direction):
    dim,a,b = example
    a0,b0 = (level_sets(dim,m,order,direction) for m in (a,b))
    require(a0["power"] == b0["power"],"clean mismatch")
    margin = min(abs(i-j) for i in a0["one"] for j in b0["one"])
    require(margin>0,"single-fault levels overlap")
    common = sorted(a0["two"].keys() & b0["two"].keys())
    return dict(shape=dim,order=order,direction=direction, A=a0, B=b0,margin=margin,
                paired_edits=len(a)*len(b),overlap_two=common)


def shot(data, gain):
    """Single count drawn from Poisson(gain*power). Closest level wins.

    Assumes exactly one defect and known gain. Break exact midpoint ties
    toward the smaller level. Error is conditional on each possible level.
    """
    from scipy.stats import poisson
    levels = sorted((i,label) for label in "AB" for i in data[label]["one"])
    bins = [(i+j)*gain//2 for ((i,_),(j,_)) in zip(levels,levels[1:])]
    error = {}
    for value,label in levels:
        rate = value*gain
        prev, wrong = -1, 0.
        for (_,owner),end in zip(levels,bins+[float("inf")]):
            if owner != label:
                if prev>=rate:
                    wrong += poisson.sf(prev,rate) - poisson.sf(end,rate)
                else:
                    wrong += poisson.cdf(end,rate) - poisson.cdf(prev,rate)
            prev = end
        error[value] = float(wrong)
    return dict(gain=gain,clean_photons=int(data["A"]["power"]*gain),
                worst_probability=max(error.values()),by_level=error)


def dyadics(n):
    """q_j = 2^j * 2 cos(j theta), with cos(theta) = 1/4."""
    q = [2,1]
    for j in range(2,n+1):
        q.append(q[-1]-4*q[-2])
    require(all(v%2 for v in q[1:]),"parity")
    return q


def power_numerator(positions, n, q):
    """Direct autocorrelation evaluation at theta. Denominator 2**n."""
    total = len(positions) << n
    for j,x in enumerate(positions):
        for y in positions[:j]:
            lag = abs(x-y)
            total += q[lag] << (n-lag)
    return total


def read_phase(mask):
    n = len(mask)
    q = dyadics(n)
    x = [i+1 for i,v in enumerate(mask) if v == "#"]
    clean = power_numerator(x,n,q)
    marked = power_numerator([0]+x,n,q)
    value = marked-clean-(1<<n)
    return dict(code=value, clean=clean, marked=marked, denominator=1<<n)


def decode(value,n):
    q=dyadics(n)
    out=[]
    for j in range(n,0,-1):
        bit=value % 2
        out.append("#" if bit else ".")
        value=(value-bit*q[j])//2
    require(value==0,"not an admissible dyadic code")
    return "".join(reversed(out))


def all_codes(n):
    q=dyadics(n)
    vals=[0]
    for i in range(1,n+1):
        vals = [v*2 + add for add in (0,q[i]) for v in vals]
    return vals


def test_decoder():
    checks = {}
    for n in (4,8,12,16,18):
        values=all_codes(n)
        require(len(set(values))==2**n,"collision")
        for j,v in enumerate(values):
            if n<=16 or j%89==0:
                expect="".join("#" if (j>>k)&1 else "." for k in range(n))
                require(decode(v,n)==expect,"wrong decoding")
        values.sort()
        checks[n] = dict(masks=2**n,minimum_scaled_distance=min(v-u for u,v in zip(values,values[1:])))
    readings={}
    for name,(dim,a,b) in EXAMPLES.items():
        reads=[]
        for mask in (a,b):
            data=read_phase(mask)
            require(decode(data["code"],len(mask))==mask,"example decode")
            # Integers are stored as strings to avoid conversion to JS doubles.
            reads.append({k:str(v) for k,v in data.items()})
        require(reads[0]["clean"]==reads[1]["clean"],"clean optical data")
        require(reads[0]["marked"]!=reads[1]["marked"],"reference failed")
        readings[name]=reads
    return dict(exhaustive=checks,readings=readings)


def check_all_faults(example):
    """Exhaust all one-site changes as literal integer correlation maps.

    The keyed set uses all differences, without quotienting by position.
    """
    dim,a,b=example
    def spectra(p):
        A=points(p,dim)
        return {tuple(sorted(signature(A ^ {site}).items())) for site in sites(dim)}
    left,right=spectra(a),spectra(b)
    require(left.isdisjoint(right),"ambiguity after an edit")
    return len(left),len(right)


def main():
    powers = {}
    for name,k,axis in [("plane",6,(0,1,0)), ("forced",4,(1,-1,0)),
                        ("strip",4,(0,1,0)), ("repeater",4,(0,1,0)),
                        ("spatial",4,(0,1,0)), ("stacked",4,(0,1,0)),
                        ("corners",4,(0,1,0))]:
        result=detector(EXAMPLES[name],k,axis)
        result["noise"] = [shot(result,gain) for gain in (1,4,16,64,128,256,512,1024,2048,4096)]
        powers[name]=result
        print(name, "clean",result["A"]["power"], "margin",result["margin"],
              "single A",result["A"]["one"],"single B",result["B"]["one"])
    for r in (1,3,5):
        for s in range(1,8):
            d=detector(repeated(r,s),4,(0,1,0))
            p=s*s+(7*s+5)**2
            require(d["A"]["power"]==p and d["margin"]==4*s+2,"odd family")
            for key,x,y in (("A",s,7*s+5),("B",5*s+3,5*s+4)):
                require(set(d[key]["one"]) <= {p+1+2*delta for delta in (x,-x,y,-y)}, "level")
    # Even r=2 is a counterexample to omitting the odd-height qualification.
    dim,a,b=repeated(2,2)
    even=[level_sets(dim,t,4,(0,1,0)) for t in (a,b)]
    require(even[0]["one"].keys() & even[1]["one"].keys(),"even control")
    checks={k:check_all_faults(p) for k,p in EXAMPLES.items()}
    result=dict(detectors=powers,distinct_full_spectra=checks,even_control=even,decoder=test_decoder())
    (OUT/"measurements.json").write_text(json.dumps(result,indent=2)+"\n","utf-8")
    print("All decoder and single-site checks passed.")


if __name__ == "__main__":
    main()
