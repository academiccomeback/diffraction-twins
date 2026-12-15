"""Independent accounting of clean trials and all unthresholded positive controls."""
import csv
import hashlib
import json
import math
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT/"results/wafer"
sys.path.insert(0,str(ROOT/"src"))
from masks import require

PLAN="d50306853f175564d08bfc573b58d272b110dc05493e5085ba8e718b6a152cfa"


def check_thresholds(obj,src):
    """Check each cutoff and bound continuous-score ordering by the observed bins."""
    s=json.loads((src/"thresholds.json").read_text(encoding="ascii"))
    levels=["1","10","50","100"]
    n=73728
    require(s.keys()==obj.keys() and all(s[k].keys()==obj[k].keys() for k in obj),
            "threshold study coverage")
    for key,rule in s["calibration"].items():
        require(rule.keys()==set(levels) and rule["10"]==obj["calibration"][key],
                "original calibration "+key)
        last=math.inf
        for level in levels:
            a=rule[level]
            rank=math.ceil(65537*(1000-int(level))/1000)
            require(a["n"]==65536 and a["rank"]==rank and a["alarms"]==65536-rank and
                    math.isfinite(a["threshold"]) and a["threshold"]<last,
                    "cutoff "+key)
            last=a["threshold"]
    def pair_check(name,neg,pos,score):
        # At each lower cutoff newly included positives beat every remaining
        # negative. The reverse comparison gives a bound on losses.
        low=loss=fp=tp=0
        for t in levels:
            a,b=neg[t]["false"],n-pos[t]["miss"]
            low+=(b-tp)*(n-a)
            loss+=(a-fp)*(n-b)
            fp,tp=a,b
        w,h=score["wins"],score["ties"]
        require(type(w) is int and type(h) is int and h>=0 and low<=w and w+h<=n*n-loss,
                "pair count bounds "+name)

    for key,row in s["tests"].items():
        old=obj["tests"][key]
        names=["false","miss","wrong","correct"]
        c=row["counts"]
        require(c.keys()==set(levels) and c["10"]=={k:old[k] for k in names},
                "fixed point "+key)
        # Extend to the limit of admitting every candidate.
        total=old["correct"]+sum(r[j] for j,r in enumerate(old["withheld"]))
        alarm=error=hit=0
        all_in=dict(false=n,miss=0,correct=total,wrong=n-total)
        for d in [c[k] for k in levels]+[all_in]:
            require(d.keys()==set(names) and all(type(v) is int and 0<=v<=n for v in d.values()),
                    "outcome count "+key)
            a,m,e,h=(d[k] for k in names)
            require(a>=alarm and e>=error and h>=hit and m+e+h==n,"nested outcomes "+key)
            alarm,error,hit=a,e,h
        require(type(row["pairs"]) is int and row["pairs"]==n*n,"pair totals")
        pair_check(key,c,c,row)
        grid,name,mode,bank,layout=key.split("|")
        rule="|".join([bank,"single" if mode=="transfer" else "pair",layout])
        for kind in ("intact","deleted"):
            values=row[kind]
            require(len(values)==5 and values==sorted(values) and all(map(math.isfinite,values)),
                    "score quantiles "+key)
            for rank,value in zip((1,math.ceil(.05*n),n//2,math.ceil(.95*n),n),values):
                for t in levels:
                    below=n-c[t]["false"] if kind=="intact" else c[t]["miss"]
                    require((value<=s["calibration"][rule][t]["threshold"])==(rank<=below),
                            "quantile position "+key)
        keep=(grid,mode,layout)==("10","transfer","designed") and name!="nominal"
        require(("tails" in row)==keep,"integer cutoffs "+key)
        if keep:
            for kind in ("intact","deleted"):
                tail=row["tails"][kind]
                require(len(tail)==221 and tail[0]==n and tail[-1]==0 and
                        all(type(y) is int for y in tail) and sorted(tail,reverse=True)==tail,
                        "integer counts "+key)
                for rank,q in zip((1,math.ceil(.05*n),n//2,math.ceil(.95*n),n),row[kind]):
                    require(all((q<=t)==(rank<=n-y)for t,y in enumerate(tail,-90)),
                            "integer quantile brackets "+key)
                for level,z in s["calibration"][rule].items():
                    i=math.floor(z["threshold"])+90
                    hits=c[level]["false"] if kind=="intact" else n-c[level]["miss"]
                    require(tail[i]>=hits>=tail[i+1],"cutoff bracket "+key)
        if name=="nominal":
            require("other" not in row,"nominal test isolation")
            continue
        tags={"stress"+str(i) for i in range(1,9)}-{name}
        require(row["other"].keys()==tags,"cross-setting order coverage")
        for tag in tags:
            source="|".join([grid,tag,mode,bank,layout])
            ref=s["tests"][source]
            pair_check(key+"/"+tag,ref["counts"],c,row["other"][tag])
            wins=row["other"][tag]["wins"]
            ties=row["other"][tag]["ties"]
            require((wins==0)==(row["deleted"][-1]<=ref["intact"][0])
                    and (wins+ties==0)==(row["deleted"][-1]<ref["intact"][0])
                    and (wins==n*n)==(row["deleted"][0]>ref["intact"][-1]),
                    "relative extremes "+key+"/"+tag)
    print("Checked",len(s["tests"])*len(levels),"alarm settings and ordering bounds")


def records(data=DATA):
    require(hashlib.sha256((DATA/"intact.md").read_bytes()).hexdigest()==PLAN,
            "intact protocol")
    obj=json.loads((data/"intact.json").read_text(encoding="utf8"))
    with (data/"camera.csv").open(encoding="ascii",newline="") as f:
        row,=[r for r in csv.DictReader(f) if r["test"]=="beam-with-clean" and
              r["layout"]=="designed" and r["readout"]=="summed" and int(r["incident_total"])==10**9]
    uncalibrated=json.loads(row["confusion"])[0]
    require(sum(uncalibrated)==8192 and sum(uncalibrated[1:])==709,"nominal intact count")
    layouts=["designed","tenths"]
    modes=["transfer","before","drift-before","independent"]
    positions=["stress"+str(i)for i in range(1,9)]
    levels=["10","20/3"]
    thresholds=set()
    keys=set()
    forced={}
    for mesh,source in zip(levels,["challenge","refine"]):
        for name in layouts:
            for branch in ("pair","single"):
                key="|".join([mesh,branch,name])
                thresholds.add(key)
                d=obj["calibration"][key]
                require(d["n"]==65536 and d["rank"]==math.ceil(.99*65537)
                        and d["alarms"]==65536-d["rank"] and math.isfinite(d["threshold"]),
                        "calibration order statistic "+key)
            for mode in modes[:2]:
                keys.add("|".join([mesh,"nominal",mode,mesh,name]))
            for label in (levels if mesh=="20/3" else levels[:1]):
                for tag in positions:
                    for mode in modes:
                        keys.add("|".join([mesh,tag,mode,label,name]))
        with (data/(source+".csv")).open(encoding="ascii",newline="") as f:
            for row in csv.DictReader(f):
                if row["readout"]!="summed" or row["layout"] not in layouts:continue
                target,kind=row["test"].split("-",1)
                if target not in positions or kind not in modes or int(row["incident_total"])!=10**9:
                    continue
                label=row["library"] if source=="refine" else "10"
                key="|".join([mesh,target,kind,label,row["layout"]])
                require(key in keys and key not in forced,"positive control identity")
                forced[key]=json.loads(row["confusion"])
    require(len(forced)==192 and len(keys)==200 and set(obj["tests"])==keys and
            len(thresholds)==8 and set(obj["calibration"])==thresholds,"alarm coverage")
    for k,d in obj["tests"].items():
        q,w=d["matrix"],d["withheld"]
        for n,table in ((10,q),(9,w)):
            require(len(table)==n and all(len(r)==n and
                    all(type(x) is int and x>=0 for x in r) for r in table),"alarm matrix")
        require(sum(q[0])==73728 and all(sum(r)==8192 for r in q[1:]),"population sizes")
        for i,r in enumerate(w):
            require(sum(r)==q[i+1][0],"missed alarms")
            if k in forced:
                recovered=[x+y for x,y in zip(r,q[i+1][1:])]
                require(recovered==forced[k][i],"positive restoration "+k)
        correct=sum(q[i][i] for i in range(1,10))
        error=sum(q[i][j] for i in range(1,10) for j in range(1,10) if i!=j)
        require(correct==d["correct"] and error==d["wrong"] and
                73728-correct-error==d["miss"] and 73728-q[0][0]==d["false"],
                "alarm split "+k)
    check_thresholds(obj,data)
    print("Intact controls",len(keys),"tables and",len(forced),"forced-choice matrices matched")


if __name__=="__main__":
    records()
