"""Coverage and equal-budget checks for the simulated transfer challenge."""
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

SAMPLES=["beam","rough"]+["stress"+str(x)for x in range(1,9)]
LABELS=["cleanA"]+["hole"+str(x)for x in range(9)]
PAPER="d43c25371d6ade5f26d3388ade12f42d79280f8187e4595bdf3d6ba09b9b7fc8"

RESOLUTION="f75b8dbd2d07f0b5313d615d1e39c34ff0e30b2216388de6c6cc5d08cd771c8a"


def read(path):
    return json.loads(path.read_text(encoding="utf8"))


def coverage(root=DATA):
    require(hashlib.sha256((DATA/"protocol.md").read_bytes()).hexdigest()==PAPER,"design note")
    require(hashlib.sha256((DATA/"refinement.md").read_bytes()).hexdigest()==RESOLUTION,"resolution note")
    verify(root,False)
    verify(root,True)
    aperture_report(root)


def verify(root,refined):
    group="refine" if refined else "challenge"
    full=read(root/(group+".json"))
    first=read(root/"challenge.json") if refined else {}
    base=read(root/"panels.json")
    expected=set()
    todo=set()
    for index,name in enumerate(SAMPLES):
        stress=index>=2
        # Original focused runs received a 15-significant-digit decimal step from the shell.
        printed=float(format(20/3,'.15g'))
        dx=((20/3 if stress else 5.) if refined else (10. if stress else printed))
        opt=full[name+"_cleanA"]["setting"]
        require(opt["tag"]==name and opt["dx"]==dx and abs(opt["x_fraction"]-.5)<.05
                and max(map(abs,opt["offset"]))<.45 and abs(opt["ridge"]-2.)<.02,name)
        cond=opt["exposure"]
        for key in LABELS+(["drift","independent"] if stress else []):
            label=key if key in LABELS else "cleanA"
            sid=name+"_"+key
            todo.add(sid)
            data=full[sid]
            t=data["case"]
            require(data["setting"]==opt and t["id"]==label and t["cycles"]==[21,32,42]
                    and t["interval"]==6 and len(t["outputs"])==2,"settings "+sid)
            if cond["blur"]:
                require(t["geometry"].get("threshold")=="normal-cdf" and
                        t["geometry"]["remote_nm2"]==0,"print threshold")
            for name2 in ("pixels","footprint"):
                require(len(data[name2])==2,sid)
            require(all(.45<f<.71 for f in data["footprint"]),"beam coverage")
            if refined:
                old=first[sid]
                require(old["case"]["geometry"]==t["geometry"] and
                        old["case"]["exposure"]==t["exposure"] and
                        dict(old["setting"],dx=dx)==opt and
                        dict(old["case"]["parameters"],dx=dx)==t["parameters"],
                        "immutable inputs "+sid)
            if not refined and not stress and key in ("cleanA","hole0","hole4","hole8"):
                require(base[sid+"_6.66667"]==t,"coarse-fine overlap")
            p=t["exposure"].copy()
            if key=="independent":
                p["seed"]-=8
            if key=="drift":
                require(abs(math.dist(p["shift"],cond["shift"])-25.)<1e-7,"beam displacement")
                p["shift"]=cond["shift"]
            require(p==cond,"exposure "+sid)
            geom=t["parameters"]
            m=LABELS.index(label)-1
            fault=[] if m<0 else [2,2,m%3,m//3]
            require(geom["layout"]=="A" and geom["fault"]==fault and geom["panel"]==3 and
                    geom["ridge"]==opt["ridge"] and geom["dx"]==dx,"sample "+sid)
            for rec in data["pixels"]:
                z=rec["red"]
                require(len(z)==9 and all(len(r)==25 and all(0<v<1 for v in r)for r in z)
                        and 0<=rec["quadrature"]<2e-15 and 0<=rec["reprojection"]<5e-10,
                        "red sensor "+sid)
            for samples in t["outputs"]:
                require(len(samples)==3,"cycles")
                for step in samples:
                    require(len(step["counts"])==7 and all(0<w<1 for w in step["counts"]),sid)
        for mode in ["matched","transfer"]+(["before","drift-before","independent"]if stress else []):
            for n in (10**9,10**10):
                for readout in ("summed","pixels"):
                    for layout in ("tilt","grid","tenths","designed"):
                        if mode=="matched":
                            sources=["matched"]
                        elif refined:
                            sources=["10","20/3"]
                        else:
                            sources=["transfer"if mode=="transfer"else "beam-difference"]
                        for lib in sources:
                            expected.add((name+"-"+mode,n,layout,readout,lib))
    require(set(full)==todo and len(todo)==116,"complete held-out fields")
    count=0
    trials=0
    pairs={}
    with (root/(group+".csv")).open(encoding="ascii",newline="")as f:
        for row in csv.DictReader(f):
            tag=row["test"]
            n=int(row["incident_total"])
            key=tag,n,row["layout"],row["readout"],row["library"]
            require(key in expected,str(key))
            expected.remove(key)
            if refined and row["library"]!="matched":
                pairs.setdefault(key[:-1],[]).append(row["peak_per_frame"])
            pair=tag.endswith(("-before","-independent"))
            require(int(row["photons"])*(1+pair)==n and
                    int(row["frames_total"])==(math.ceil(n/(1+pair)/10**9)*(1+pair)),
                    "fixed incident budget")
            require(0<float(row["peak_per_frame"])<11121 and int(row["saturation"])==0,"capacity")
            q=json.loads(row["confusion"])
            require(int(row["classes"])==len(q)==9 and all(len(r)==9 and sum(r)==8192
                    and all(isinstance(v,int) and v>=0 for v in r)for r in q),"trial count")
            hits=[r[i] for i,r in enumerate(q)]
            require(int(row["per_class"])==8192 and int(row["total"])==73728 and
                    min(hits)==int(row["worst_correct"]) and sum(hits)==int(row["correct"]) and
                    abs(sum(hits)/73728-float(row["accuracy"]))<5.1e-11,"decoding")
            count+=1
            trials+=73728
    if refined:
        require(len(pairs)==544 and all(len(z)==2 and z[0]==z[1] for z in pairs.values()),
                "paired inputs")
    size=1248 if refined else 704
    require(not expected and count==size and trials==73728*size,"held-out coverage")
    print(group,len(todo),"cases,",count,"matrices,",trials,"decisions")


def aperture_comparison(coarse,fine):
    """Differences in collected power and in deletion signals, before detection noise."""
    require(len(coarse)==len(fine)==10 and
            all(len(x)==6 for x in coarse+fine),"clean and nine edited panels")
    def sub(a,b):
        return [v-w for v,w in zip(a,b,strict=True)]
    def vector(bank):
        return [x for row in bank for x in row]
    def signals(bank):
        return vector([sub(row,bank[0]) for row in bank[1:]])
    def relative(x,y):
        return math.dist(x,y)/math.hypot(*y)
    x,y=vector(coarse),vector(fine)
    u,v=signals(coarse),signals(fine)
    require(len(x)==60 and len(v)==54 and all(math.isfinite(t) and 0<t<1 for t in x+y),
            "incident power fractions")
    return (1e6*max(map(abs,sub(x,y))),100*relative(x,y),1e6*max(map(abs,sub(u,v))),100*relative(u,v))


def aperture_rows(root=DATA):
    """Two six-window layouts on identical raster geometries and beam settings.

    Use power arriving at the red sites before imposing their response factors.
    No read noise, sensor gain error, illumination draws or classifier enter here.
    """
    original=read(root/"pixels.json")
    challenge=read(root/"challenge.json")
    refined=read(root/"refine.json")
    for name in SAMPLES:
        def windows(source,label,indices):
            key=name+"_"+label
            if source is original:
                f=.5
                axes=source[key+"_10.00000"]
                signal="nominal"
            else:
                obj=source[key]
                f=obj["setting"]["x_fraction"]
                axes=obj["pixels"]
                signal="red"
            x,y=[a[signal] for a in axes]
            return [f*math.fsum(x[i])+(1.-f)*math.fsum(y[i]) for i in indices]
        def compare(a,b):
            result=[]
            for extra in ((7,8),(4,5)):
                ids=(0,1,2,3)+extra
                p,q=[[windows(src,k,ids) for k in LABELS] for src in (a,b)]
                result.append(aperture_comparison(p,q))
            return result
        if name in ("beam","rough"):
            yield name,"10","20/3",compare(original,challenge)
            yield name,"20/3","5",compare(challenge,refined)
        else:
            yield name,"10","20/3",compare(challenge,refined)


def aperture_report(root=DATA):
    rows=list(aperture_rows(root))
    require(len(rows)==12,"paired optical sensitivity checks")
    print("Grid differences for selected windows, then tenths.")
    print("Each group gives max power shift (ppm), relative power shift (%), "
          "max signal shift (ppm), relative signal shift (%).")
    for label,a,b,groups in rows:
        print(label,a,b,*[" ".join(f"{x:.6g}" for x in group) for group in groups])


def replay(data,refined=False):
    import numpy as np
    from wafer_challenge import settings, cases, plain, asdict, replace, bank, parameters
    from wafer_beam_flux import rectangle
    if refined:
        from wafer_refine import settings
    filename="refine.json" if refined else "challenge.json"
    original=read(DATA/filename)
    for s in settings():
        for key,label,p in cases(s):
            old=original[s.tag+"_"+key]
            t=replace(dict(bank())[label],dx=s.dx,ridge=s.ridge)
            require(old["case"]["parameters"]==parameters(t) and
                    old["setting"]==plain(asdict(s)) and old["case"]["exposure"]==plain(asdict(p)),
                    s.tag+" "+key)
            np.testing.assert_allclose(old["footprint"],[rectangle(t,p,z) for z in (0,1)],rtol=2e-11)
    if data:
        second=read(Path(data)/filename)
        require(set(second)==set(original),"challenge case coverage")
        for key,a in original.items():
            b=second[key]
            for attr in ("cycles","parameters","exposure","geometry"):
                require(a["case"][attr]==b["case"][attr],"challenge setup")
            np.testing.assert_allclose(b["footprint"],a["footprint"],rtol=2e-11)
            for i in range(2):
                np.testing.assert_allclose(b["pixels"][i]["red"],a["pixels"][i]["red"],
                                           rtol=5e-5,atol=5e-12)
                for x,y in zip(a["case"]["outputs"][i],b["case"]["outputs"][i],strict=True):
                    for k,v in x.items():
                        np.testing.assert_allclose(y[k],v,rtol=5e-5,atol=1e-10)
        print("All 116 held-out fields compared.")


if __name__=="__main__":
    coverage()
    if "--numerical" in sys.argv:
        for refined in [False,True]:
            replay(None if len(sys.argv)==2 else sys.argv[-1],refined)
