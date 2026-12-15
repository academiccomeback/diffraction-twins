"""Audit the wafer data without numerical dependencies or a GPU.

The independent optical, statistical and solver checks are in wafer_replay.
These tests verify case coverage, units, geometries, the discrete flat-layer
reference, power accounting and every integer in every confusion matrix.
"""
from pathlib import Path
import cmath
import csv
import json
import math
import struct
import sys

ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT/"results/wafer"
sys.path.insert(0,str(ROOT/"src"))
from masks import require
from wafer_suite import forward,stem


def load(name):
    return json.loads((DATA/(name+".json")).read_text(encoding="utf8"))


def table(name):
    with (DATA/(name+".csv")).open(encoding="ascii",newline="") as f:
        yield from csv.DictReader(f)


def nonnegative(arr,n):
    require(len(arr)==n and all(0<=v<=1 for v in arr),"power array")


def controls():
    doc=load("controls")
    q=doc["ports"]
    require(q["cases"]==240 and max(q[k] for k in ("reflection","amplitude","flux"))<1e-12,
            "transfer control")
    require(len(doc["transfer"])==16 and 0<=max(doc["transfer"].values())<1e-10,
            "Fourier control")
    for p in ("scalar","fine","larger_stop"):
        r=doc[p]
        count=248 if p=="larger_stop" else 272
        require(r["selected"]==[[0,156],[84,60]] and r["candidates"]==count and
                r["pairs"]==math.comb(count,2) and r["chosen"]>r["standard"]>r["minimum_fixed"],
                "scalar selection")
    ctr=doc["central"]
    require(ctr["sample"]=="beam_hole4_10.00000" and ctr["full_well"]==11121,
            "sensor input")
    for kind in ("bare","coherent"):
        estimate=ctr[kind+"_fraction"]*ctr["photons_per_frame"]*.60*.4412
        require(abs(estimate-ctr[kind+"_mean_electrons"])<1e-7 and estimate>ctr["full_well"],
                "unblocked center")
    for case in doc["incident"].values():
        require(case["max_change"]<1e-9 and
                abs(sum(case["polarizations"])*.5-case["incident_fraction"])<1e-14 and
                abs(case["scalar_estimate"]-case["incident_fraction"])<1e-4,"beam flux")
    require(doc["fractions"]["beam"]==doc["fractions"]["rough"]==doc["fractions"]["other"]
            and doc["fractions"]["move"]==doc["fractions"]["moved"],"paired footprints")
    return doc


def fourier(name):
    base=["nominal","silica"]
    variations=("height76 height79 height81 height84 oxide0 oxide50 oxide95 "
                "oxide105 oxide150 bias-2 bias+2 index1.89 index1.98 index2.02 "
                "taper2 taper4 taper8").split()+["angle"+str(x) for x in range(0,360,45)]
    expected={(h,k,s,p) for h in (7,9,13,17,19,21) for s in (0,109) for p in ("p","s")
              for k in (base+variations if h in (9,13) else base)}
    peak=0.
    for r in table(name):
        expected.remove((int(r["h"]),r["condition"],int(r["label"]),r["polarization"]))
        orders=[float(r["R"+str(i)]) for i in range(1,9)]
        z,R,T,e=[float(r[k]) for k in ("specular","reflected","entered","imbalance")]
        nonnegative(orders+[z,R,T],11)
        require(abs(sum(orders)+z-R)<1e-9 and e<1e-8 and
                abs(abs(1-R-T)-e)<5e-13,"boundary flux")
        peak=max(peak,e)
    require(not expected,"missing Fourier samples")
    print(name,"maximum balance residual",peak)


def flat(t,m,film=False,lattice=True):
    # Normal Fresnel recursion at the discrete or continuous frequency.
    a=math.sin(math.pi/m["period"])/m["cfl"]
    def Y(n):
        return n*cmath.sqrt(1-(a*n)**2) if lattice else n
    layers=[(1.,0.),(t["film"],t["oxide"]),(complex(*t["substrate"]),0.)]
    if film:
        layers.insert(1,(t["ridge"],t["height"]))
    b=0j
    for (u,_),(v,d) in reversed(list(zip(layers,layers[1:]))):
        r=(Y(u)-Y(v))/(Y(u)+Y(v))
        phase=(cmath.asin(a*v)*round(d/t["dx"]) if lattice
               else math.pi*v*d/t["wavelength"])
        b*=cmath.exp(4j*phase)
        b=(r+b)/(1+r*b)
    return abs(b)**2


def periodic(key,case,control):
    t=case["parameters"]
    m=case["simulation"]
    blank=case["id"] in ("empty","film")
    require(len(case["outputs"])==(1 if blank else 2),key)
    require(abs(flat(t,m)-m["bare_reflectance"])<1e-11,key+" bare Fresnel")
    deviation=port=0.
    for samples in case["outputs"]:
        for r in samples:
            nonnegative(r["monitor"],8)
            nonnegative(r["radiated"],8)
            require(0<=r["specular"]<=r["reflected"]<=1 and
                    abs(r["specular"]+sum(r["monitor"])-r["reflected"])<1e-11,key+" powers")
        last=samples[-1]
        if blank:
            film=case["id"]=="film"
            deviation=abs(flat(t,m,film)-last["specular"])
            require(max(last["monitor"])<1e-18 and deviation<1e-5 and
                    abs(flat(t,m,film,False)-control[case["id"]])<1e-12,key+" flat film")
        port=max(port,max(abs(v-w) for v,w in zip(last["monitor"],last["radiated"])))
        require(port<2e-6,key+" outgoing power projections")
    return deviation,port


def panel(key,case):
    name=case["id"]
    t=case["parameters"]
    f=[]
    if name.startswith(("hole","more")):
        j=int(name[-1])
        f=[2,2,j%3,j//3]
    if name=="addB":
        f=[3,0,2,2]
    if name=="dropB":
        f=[4,4,2,2]
    require(t["fault"]==f and t["layout"]==("B" if name.endswith("B") else "A") and
            len(case["outputs"])==2 and t["panel"]==3,key+" isolated fault")
    peak=0.
    for samples in case["outputs"]:
        for r in samples:
            nonnegative(r["counts"],7)
            nonnegative(r["centers"],7)
        r=samples[-1]
        for z in ("check","narrow","wide"):
            nonnegative(r[z],7)
        for a,b,c,d in zip(*(r[k] for k in ("narrow","counts","wide","check"))):
            require(0<a<b<c,key+" nested windows")
            peak=max(peak,abs(b-d))
    require(peak<1e-12,key+" quadrature")
    return peak


def image(control):
    # Four subpixel values per pixel in the illustrative pupil. The central
    # pixel is also integrated separately with 8 by 8 Gauss-Legendre nodes.
    edge=730
    raw=(DATA/"pupil.bin").read_bytes()
    require(len(raw)==edge*edge*4,"unblocked angular map")
    area=(632.8/144000)**2
    q=[(i-364.5)*math.sqrt(area)*.5 for i in range(edge)]
    total=mid=maxout=0.
    for j,(v,) in enumerate(struct.iter_unpack("<f",raw)):
        x,y=j%edge,j//edge
        require(v>=0 and math.isfinite(v),"finite angular power density")
        if v:
            require(q[x]**2+q[y]**2<.8**2,"numerical aperture")
        if max(abs(q[x]),abs(q[y]))>=.30:
            maxout=max(maxout,v)
        total+=v*area*.25
        if x//2==y//2==182:
            mid+=v*area*.25
    require(abs(mid/control["central"]["coherent_fraction"]-1)<.001,"central map value")
    require(.12<total<.13 and maxout*area*1e9*.60*.4412<2100,"angular display check")
    print("Approximate unblocked pupil sum",total)


def aperture_mesh(panels):
    """Read the six original windows at a common observation time on both meshes."""
    def light(label, spacing, cycle=42):
        case=panels[f"{label}_{spacing:.5f}"]
        j=case["cycles"].index(cycle)
        a,b=[p[j]["counts"] for p in case["outputs"]]
        return [5e5*(a[i]+b[i]) for i in range(6)]

    def difference(a,b):
        return [v-w for v,w in zip(a,b,strict=True)]

    def maximum(a):
        return max(map(abs,a))

    summary=[]
    for label in ("cleanA","hole0","hole4","hole8"):
        a,b=light(label,5),light(label,4)
        u=difference(a,light("cleanA",5))
        v=difference(b,light("cleanA",4))
        row=[maximum(difference(a,b)),maximum(v),maximum(difference(u,v))]
        summary.append([round(x,4) for x in row])
        for spacing in (4,5):
            change=difference(light(label,spacing),light(label,spacing,32))
            require(maximum(change)<.000011,"time sensitivity of six apertures")
    require(summary==[[.8393,0.,0.],[.7974,7.2069,.0418],[.7931,5.9289,.0494],
                      [.7998,7.6061,.0395]],"plane-wave mesh table in ppm")
    print("Six-window comparison at cycle 42 in ppm",summary)


def powers(control):
    docs={n:load(n) for n in ("periodic","panels","pixels")}
    aperture_mesh(docs["panels"])
    peak,port,quad=0.,0.,0.
    for dx,profile,labels,pixels,bucket in forward():
        for label in labels.split():
            key=stem(label,dx,profile)
            case=docs[bucket].pop(key)
            t,m=case["parameters"],case["simulation"]
            require(label==case["id"] and abs(dx-t["dx"])<1e-10 and t["pitch"]==100. and
                    t["height"]==80. and t["panel"]==(3 if bucket=="panels" else 0),key)
            size=1200 if not t["panel"] else 3600+2*(t["pml"]+t["side_clear"])
            depth=2*t["pml"]+t["air"]+t["height"]+t["oxide"]+t["backing"]
            require(m["grid"]==[round(size/dx)]*2+[1+round(depth/dx)] and
                    0<m["cfl"]<1/math.sqrt(3) and m["period"]%24==0 and
                    abs(m["cfl"]*dx*m["period"]-t["wavelength"])<1e-9,key+" grid")
            require(all(len(a)==len(case["cycles"]) for a in case["outputs"]) and
                    case["interval"]==6 and case["cycles"]==sorted(set(case["cycles"])),key+" time")
            if profile!="plane":
                p=case["exposure"]
                shifted=(150,-100) if profile in ("move","moved") else (-105,135) if profile=="trial" else (0,0)
                rough=profile in ("rough","moved","other","trial")
                require(tuple(p["shift"])==shifted and p["seed"]==dict(other=2701,trial=7823).get(profile,1729)
                        and p["blur"]==(8 if rough or profile=="round" else 0) and
                        p["rms"]==(2 if rough else 0) and p["correlation"]==40,key+" edges")
                require(p["waist"]==(0 if profile in ("flat","plus","minus") else 3000) and
                        p["truncation"]==.26 and p["nodes"]==32 and
                        p["bias"]==dict(plus=2,minus=-2).get(profile,0),key+" beam")
                if p["blur"]:
                    require(case["geometry"].get("threshold")=="normal-cdf" and
                            case["geometry"]["remote_nm2"]==0,key+" threshold law")
                if p["waist"]:
                    nonnegative(case["bare_beam"],2)
                if p["bias"]:
                    area=256176 if p["bias"]<0 else (284016 if label=="nA" else 284032)
                    require(case["geometry"]["printed_area_nm2"]==area,key+" biased area")
            if bucket=="periodic":
                a,b=periodic(key,case,control)
                peak,port=max(a,peak),max(b,port)
            else:
                quad=max(quad,panel(key,case))
            if pixels:
                site=docs["pixels"].pop(key)
                require(len(site)==2,key+" pixel polarization")
                for r in site:
                    require(r["quadrature"]<2e-15 and r["reprojection"]<5e-10,key+" pixel integral")
                    names=["nominal"]+(["offsetX","offsetY","offsetXY"] if profile=="plane" else [])
                    for name in names:
                        require(len(r[name])==9,key+" windows")
                        for w in r[name]:
                            nonnegative(w,25)
    require(not any(docs.values()),"unexpected field results")
    raw=(DATA/"fields.bin").read_bytes()
    require(len(raw)==1440000,"two complex maps")
    field=list(struct.iter_unpack("<ff",raw))
    require(all(abs(complex(x,y))<3.2 for x,y in field),"field color scale")
    require(max(abs(complex(x,y)) for x,y in field)>1 and field[:90000]!=field[90000:],"field contrast")
    print("Flat film, outgoing projections and window quadrature maxima",peak,port,quad)


def bank(camera,control):
    sizes=(10**7,10**8,10**9,10**10)
    layouts=["tilt","grid","tenths"]+(["designed"] if camera else [])
    modes=["pixels","summed"] if camera else ["ideal"]
    specs={}
    def add(words,budgets=sizes,count=9):
        for key in words.split():
            require(key not in specs,"unique detector test")
            specs[key]=(budgets,count)
    if camera=="ablation":
        add("signal background readout",(10**9,))
    elif camera:
        add("plane beam flat")
        add("bpair",count=2)
        add("plane-with-clean beam-with-clean",count=10)
        for k in ("move","rough","moved","other","trial"):
            add(k+" "+k+"-absolute "+k+"-paired")
        for q in ("offsetX","offsetY","offsetXY"):
            add(q+"-paired "+q+"-absolute",(10**9,))
        add("dimmer clear stray jitter read adc12",(10**8,10**9))
        for q in ("beam","move","rough","moved","other","trial"):
            f=control["fractions"][q]
            add(q+"-area",tuple(round(k/f) for k in sizes))
            add(q+"-before")
        add("camera-transfer-paired camera-transfer-absolute rough-independent other-independent")
        for p in (51,55,100):
            add(" ".join(f"pol{p}-{m}" for m in ("absolute","paired","matched")),
                (10**8,10**9))
    else:
        add("panel small large coarse spot transfer-absolute transfer-paired")
        add("pair",count=2)
    return {(name,v,m,l):number for name,(ns,number) in specs.items() for v in ns
            for m in modes for l in layouts}


def scores(camera,control):
    expected=bank(camera,control)
    name="ablation" if camera=="ablation" else "camera" if camera else "panel"
    cases=len(expected)
    cap=0.
    total=0
    for row in table(name):
        key=row["test"]
        n=int(row["photons"])
        count=expected.pop((key,n,row["readout"],row["layout"]))
        a=json.loads(row["confusion"])
        require(int(row["classes"])==len(a)==count and int(row["per_class"])==8192,key+" classes")
        require(all(len(r)==count and sum(r)==8192 and
                    all(type(x)==int and x>=0 for x in r) for r in a),key+" confusion matrix")
        hits=[a[i][i] for i in range(count)]
        require(max(hits)<=8192 and sum(hits)==int(row["correct"]) and
                min(hits)==int(row["worst_correct"]) and int(row["total"])==count*8192 and
                abs(float(row["accuracy"])-sum(hits)/(count*8192))<5.01e-11,key+" accuracy")
        if (name=="camera" and key in ("rough","rough-absolute") and n>=10**9
                and row["layout"]=="designed" and row["readout"]=="summed"):
            require(row["window"]=="nominal" and row["profile"]=="rough" and
                    float(row["mesh"])==10 and row["library"]==
                    ("beam-absolute" if key=="rough-absolute" else "matched-absolute"),
                    "rough center library")
            if key=="rough-absolute":
                center,correct=([1254,0,67,6,0,15,6604,2,244],14997) if n==10**9 else (
                                [8,0,0,0,0,0,8184,0,0],12280)
                require(a[4]==center and sum(hits)==correct,"rough center predictions")
            if key=="rough" and n==10**10:
                require(a[4][4]==7888,"rough center matched control")
        exposures=2 if key.endswith(("-before","-independent")) else 1
        frames=(n+10**9-1)//10**9 if camera else 0
        require(int(row["incident_total"])==exposures*n and int(row["frames_total"])==frames*exposures,
                key+" exposure budget")
        require(int(row["saturation"])==0 and
                0<=float(row["peak_per_frame"])<11121,key+" collecting sites")
        cap=max(cap,float(row["peak_per_frame"]))
        total+=sum(map(sum,a))
    require(not expected,"incomplete "+name+" tests")
    print(name,cases,"matrices,",total,"classifications, peak selected signal",cap)


def edge_panels():
    """The exact print rasters displayed for the center-copy perturbation."""
    import base64
    samples=load("edges")
    panels=load("panels")
    require(len(samples)==4,"edge variants")
    for tag,count in [("round",10000),("rough",8965)]:
        data=[]
        for name in ("cleanA","hole4"):
            key=tag+"_"+name
            q=samples[key]
            require(q["stats"]==panels[key+"_10.00000"]["geometry"],"display and geometry")
            u=base64.b64decode(q["data"],validate=True)
            require(len(u)==720*1020//8,"center crop size")
            data.append(int.from_bytes(u,"big"))
        original,edited=data
        require(not (edited & ~original) and (original^edited).bit_count()==count,
                "missing area in the print")
        a,b=[samples[tag+"_"+name]["stats"]["printed_area_nm2"]for name in ("cleanA","hole4")]
        require(a-b==count,"full panel area change equals displayed area change")


def tied_example():
    r=load("one")
    require(r["seed"]=="film/one-shot" and r["incident"]==10**9 and
            r["windows"]==[[120,0],[0,120],[120,120],[120,-120],[0,156],[84,60]]
            and r["actual"]==5,"worked beam exposure")
    x=r["measured"]
    a=load("pixels")
    v=25*2.53**2
    require(len(x)==6 and abs(v-r["variance"])<1e-10,"window variance")
    for j in range(9):
        p=a["beam_hole"+str(j)+"_10.00000"]
        t=0.
        for k,index in enumerate((0,1,2,3,7,8)):
            y=sum(sum(pol["nominal"][index])for pol in p)*.5
            m=10**9*.60*.4412*(y+25*2e-8)+25
            require(abs(m-r["predicted"][j][k])<1e-7,"one-shot predicted signal")
            z=x[k]
            term=(x[k]+v)*(math.log(x[k]+v)-math.log(m+v))+m-z
            t+=term
            require(abs(term-r["rows"][j][k])<1e-7,"shifted score per window")
        require(abs(t-r["loss"][j])<1e-7,"shifted score per copy")
    require(sorted(range(1,10),key=lambda j:r["loss"][j-1])==r["ranking"],"one-shot order")


def before_example(pixels):
    """Decision on mean signals, before Poisson and read noise are drawn.

    The experiment spends one billion across the beam in total. The
    difference estimate gets two half-exposures with independent read noise.
    Independent implementation of the rule on page 40 for a checkable case.
    """
    def window_means(name):
        def row(tag):
            axes=pixels[f"{name}_{tag}_10.00000"]
            return [sum(sum(axis["nominal"][j]) for axis in axes)*.5*5e8*.60*.4412
                    for j in (0,1,2,3,7,8)]
        return [row("cleanA")]+[row("hole"+str(i))for i in range(9)]
    p=window_means("beam")
    q=window_means("rough")
    def offset(n):
        return 25*(1+2.53**2+n*2.e-8*.60*.4412)
    def score(x,y):
        b=offset(1.e9)
        return sum((2*v+b)*math.log(2*u+b)-(2*u+b)for u,v in zip(x,y))
    def score_pair(x,y):
        b=offset(5.e8)
        return -sum((v-clean-(u-nominal))**2/(2*(nominal+b))
                    for u,v,clean,nominal in zip(x,y,q[0],p[0]))
    out=[]
    for rule in (score,score_pair):
        out.append([max(range(1,10),key=lambda j:rule(p[j],z))for z in q[1:]])
    require(out==[[1,1,1,7,7,7,1,7,1],list(range(1,10))],"rough expected decisions")
    require([round(v[2]) for v in (p[0],p[5],q[0],q[5])]==[4417,4224,4571,4393],
            "third window in mean picture")
    print("Before sampling noise, fixed and differenced predictions",out)
    return dict(nominal=p,actual=q,answers=out)


def diagnostics():
    from itertools import combinations
    from statistics import median
    trace=load("trace")
    angles={"grid":[0,1,2,3],"designed":[0,1,2,3,7,8],"tenths":list(range(6))}
    pairs=list(combinations(range(9),2))
    def check(v,sites=None):
        a=v["means"]
        require(len(a)==9 and all(len(x)==9 and all(0<=z<1.e7 for z in x)for x in a),"diagnostic means")
        def matches(x,y):
            return abs(x-y)<1.e-8
        if sites:
            for row,p in zip(a,sites):
                require(all(matches(sum(i),j)for i,j in zip(p,row)),"means by site")
        for name,indices in angles.items():
            low=v["summed"][name]
            high=v["pixels"][name]
            for i,j in zip(low["pairs"],high["pairs"],strict=True):
                require(0<=i<=j+1.e-8,"retaining spatial detail")
            for mode,test in (("summed",low),("pixels",high)):
                s=test["pairs"]
                require(len(s)==36 and matches(test["minimum"],min(s)) and
                        matches(test["median"],median(s)) and len(test["terms"])==len(indices),
                        "36-pair statistics")
                closest=tuple(x-1 for x in test["pair"])
                require(matches(test["minimum"],s[pairs.index(closest)]) and
                        matches(sum(test["terms"]),test["minimum"]),"nearest pair")
                if mode=="pixels" and sites is None:continue
                for (i,j),gap in zip(pairs,s):
                    if mode=="summed":
                        val=[(math.sqrt(a[i][k])-math.sqrt(a[j][k]))**2 for k in indices]
                    else:
                        val=[sum((math.sqrt(x)-math.sqrt(y))**2 for x,y in
                                 zip(sites[i][k],sites[j][k]))for k in indices]
                    require(matches(sum(val),gap),"pair distance")
                    if (i,j)==closest:
                        require(all(matches(x,y)for x,y in zip(val,test["terms"])),"terms")
    check(trace["uniform"])
    check(trace["gaussian"])
    pixels=load("pixels")
    for tag,d,keys in [("flat10",pixels,"flat_hole{}_10.00000"),
                       ("beam10",pixels,"beam_hole{}_10.00000"),("plane5",pixels,"hole{}_5.00000"),
                       ("beamMid",load("challenge"),"beam_hole{}"),
                       ("beam5",load("refine"),"beam_hole{}")]:
        rows=[]
        for i in range(9):
            a=d[keys.format(i)]
            b,field=(a,"nominal") if d is pixels else (a["pixels"],"red")
            x,y=[u[field] for u in b]
            rows.append([[.5*(i+j)*1.e9*.60*.4412 for i,j in zip(r,s)]
                         for r,s in zip(x,y)])
        base=1.+1.e9*.60*.4412*2.e-8
        for name,delta in [("signal",0.),("background",base),("decoder",base+2.53**2)]:
            check(trace[tag][name],[[[z+delta for z in sites]for sites in layout]
                                    for layout in rows])
    print("Scalar and five vector comparisons, 36 pairs in each layout, checked.")


def main():
    data=controls()
    for name in ["wafer","wafer_li"]:
        fourier(name)
    powers(data)
    import wafer_devices
    wafer_devices.verify(DATA)
    image(data)
    edge_panels()
    tied_example()
    diagnostics()
    before_example(load("pixels"))
    import wafer_ito
    wafer_ito.coverage()
    import wafer_sidewall
    wafer_sidewall.records()
    import wafer_wall_study
    wafer_wall_study.records()
    from wafer_dissipation import compare
    compare()
    from wafer_challenge_checks import coverage
    coverage()
    for camera in [False,True,"ablation"]:
        scores(camera,data)
    import wafer_likelihood
    wafer_likelihood.records()
    from wafer_intact_checks import records as intact
    intact()
    import wafer_pads
    wafer_pads.records()
    print("Wafer records verified.")


if __name__=="__main__":
    main()
