"""Reproduce the wafer controls and noise study, optionally the full fields.

Use an empty build/wafer-rerun for a cold run. Existing intermediate field
files from a compatible run can resume interrupted solves. No network access
is required. See WAFER.md for requirements and accuracy checks.
"""
from pathlib import Path
import argparse
import csv
import json
import os
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT/"results/wafer"
WORK = ROOT/"build/wafer-rerun"
HERE = WORK/"tables"
sys.path.insert(0,str(ROOT/"src"))
sys.path.insert(0,str(ROOT/"tests"))


def run(path,*args):
    cmd=[sys.executable,"-B",str(ROOT/path),*map(str,args)]
    print(">",*cmd,flush=True)
    subprocess.run(cmd,cwd=ROOT,check=True)


def groups(which):
    with which.open(encoding="ascii",newline="") as f:
        rows=list(csv.DictReader(f))
    return rows


def record(path):
    return json.loads(path.read_text("utf8"))


def check(condition,message):
    if not condition:
        raise ValueError(message)


def calibrate(folder):
    # Generate the compact control record while the raw finite maps exist.
    from wafer_beam_flux import controls as flux, panel_fraction
    from wafer_center_control import controls as detector
    from wafer_port_controls import controls as ports
    from wafer_wave_controls import controls as waves
    from wafer_design import choose
    from wafer_rcwa import fresnel
    import wafer_rcwa
    wafer_rcwa.controls()
    data=dict(ports=ports(),transfer=waves(),incident=flux(),
              fractions={p:panel_fraction(p,10.) for p in
                         ("beam","move","rough","moved","other","trial")},
              central=detector(folder/"focus"),scalar=choose(),fine=choose(5),
              larger_stop=choose(stop=.30),empty=fresnel(),film=fresnel(ridge=2.))
    return data


def save_controls(folder,dest):
    data=calibrate(folder)
    dest.parent.mkdir(parents=True,exist_ok=True)
    dest.write_text(json.dumps(data,sort_keys=True,indent=2,allow_nan=False)+"\n",
                    encoding="utf8",newline="\n")
    print("Control record",dest)


def validate_statistics():
    import numpy as np
    import wafer_camera as cam
    from wafer_design import choose
    from wafer_beam_flux import controls as flux
    from wafer_port_controls import controls as ports
    # Compare with the unreduced log likelihood including its common term.
    r=np.random.default_rng(23897)
    bank=.5+20*r.random((9,25))
    x=r.poisson(bank[np.arange(1000)%9])
    for v in (0.,2.53**2):
        q=(bank+v)[None]
        score=(((x+v)[:,None]*np.log(q))-q).sum(-1)
        check(np.all(np.argmax(score,1)==cam.classifier(bank,v)(x)),"classifier")
    for step in (0.,2.88):
        sensor=cam.Sensor(step=step)
        p=np.array([[2e-7,1e-6],[7e-6,2e-5]])
        n=2*10**8
        target=cam.expectation(p,n,sensor,2)
        draws,full,_=cam.draw(r,(100000,2,2),p,n,sensor,2)
        sig=np.sqrt(target+2*sensor.read**2)
        check(not full and np.max(abs((draws.mean(0)-target)/sig))<.02,"charge mean")
        check(np.max(abs(draws.std(0)/sig-1))<.02,"charge variance")
    test=np.full((1,1),.1)
    _,full,_=cam.draw(r,(50,1,1),test,10**8,cam.Sensor(),2)
    check(full==100,"saturation branch")
    data=record(DATA/"controls.json")
    for name,s in (("scalar",choose()),("fine",choose(5)),("larger_stop",choose(stop=.30))):
        for k in s:
            check(np.allclose(data[name][k],s[k],rtol=1e-10,atol=1e-10),"thin design "+k)
    for k,case in flux().items():
        check(abs(case["incident_fraction"]-data["incident"][k]["incident_fraction"])<1e-10,
              "flux quadrature")
    print("Poisson, charge, calibration and layout controls passed.",ports(),flush=True)


def repeat_counts():
    # Input data here are always the published powers. A new OpenCL device
    # can change the last digits, and a Poisson stream can then diverge.
    run("src/wafer_suite.py","--stage","counts","--data",DATA,"--output",HERE)
    a,b=record(DATA/"one.json"),record(HERE/"one.json")
    for key in ("seed","ranking","windows","incident","actual"):
        check(a[key]==b[key],"worked example "+key)
    import numpy as np
    for key in ("measured","predicted","rows","loss","variance"):
        np.testing.assert_allclose(a[key],b[key],rtol=1e-10,atol=1e-9)
    def equal(a,b):
        if isinstance(a,dict):
            check(a.keys()==b.keys(),"trace keys")
            for k,v in a.items():equal(v,b[k])
        elif isinstance(a,list):
            for x,y in zip(a,b,strict=True):equal(x,y)
        else:
            check(abs(a-b)<1.e-8,"layout diagnostic")
    equal(record(DATA/"trace.json"),record(HERE/"trace.json"))
    old,new=[record(path/"intact.json") for path in (DATA,HERE)]
    check(old["tests"]==new["tests"],"intact decisions and withheld answers")
    equal(old["calibration"],new["calibration"])
    print("Reproduced",len(old["tests"]),"intact tests exactly",flush=True)
    old,new=[record(path/"thresholds.json") for path in (DATA,HERE)]
    for label,row in old["tests"].items():
        for k in ("intact","deleted"):
            equal(row.pop(k),new["tests"][label].pop(k))
    check(old["tests"]==new["tests"],"threshold sensitivity and ordering")
    equal(old["calibration"],new["calibration"])
    print("Reproduced all cutoff and rank counts",flush=True)
    for name in ("panel.csv","camera.csv","challenge.csv","refine.csv","ablation.csv"):
        a,b=groups(DATA/name),groups(HERE/name)
        check(len(a)==len(b),name)
        for i,(row,new) in enumerate(zip(a,b)):
            check(row==new,f"count or confusion matrix changed in {name} row {i+2}")
        print(name,len(a),"rows reproduced exactly",flush=True)


def anchors(name):
    a,b=groups(DATA/name),groups(HERE/name)
    check(len(a)==len(b),name)
    mx=0.
    for row,other in zip(a,b):
        for k,v in row.items():
            if k in ("h","condition","label","polarization"):
                check(v==other[k],name+" experiment")
            elif k=="imbalance":
                check(0<=float(other[k])<1e-8,"flux balance")
            else:
                e=abs(float(v)-float(other[k]))
                check(e<1e-8,name+" disagreement "+str(e))
                mx=max(mx,e)
    print(name,"largest absolute power difference",mx,flush=True)


def solver_differences(folder):
    """Summarize cross-run drift after the per-model tests, in publication units."""
    from math import isfinite
    power=[]
    polarized=0
    for name in ("wafer","wafer_li","conductor","indices","dissipation"):
        old,new=[groups(d/(name+".csv")) for d in (DATA,folder)]
        for a,b in zip(old,new,strict=True):
            for key in ("h","label","polarization","name","condition","case","rule"):
                check(a.get(key)==b.get(key),"alignment in "+name)
            for k,x in a.items():
                if k.startswith("R") or k in ("specular","entered","reflected","absorbed"):
                    power.append(abs(float(x)-float(b[k])))
            polarized+=1
    old,new=[record(d/"sidewall_light.json")for d in (DATA,folder)]
    for a,b in zip(old,new,strict=True):
        check(a["inputs"]==b["inputs"],"optical sidewalls")
        for s,t in zip(a["results"]["orders"],b["results"]["orders"],strict=True):
            power.extend(abs(x-y)for x,y in zip(s,t,strict=True))
            polarized+=1
    resistance=[]
    disconnected=0
    for name in ("sheet","volume","sidewall_electrical","sidewall_grade",
                 "sidewall_power","sidewall_refinement"):
        if name=="volume":
            old,new=[groups(d/"volume.csv")for d in (DATA,folder)]
        else:
            old,new=[record(d/(name+".json"))for d in (DATA,folder)]
        for a,b in zip(old,new,strict=True):
            check(a.get("inputs")==b.get("inputs"),"alignment in "+name)
            x,y=[r.get("results",r)["ohms"]for r in (a,b)]
            if x is None:
                check(y is None,"open circuit in "+name)
                disconnected+=1
            else:
                check(float(x)>0 and float(y)>0,"positive resistance")
                resistance.append(abs(float(y)-float(x))/float(x))
    check((polarized,len(power))==(936,10736),"power coverage")
    check((len(resistance),disconnected)==(163,9),"resistance coverage")
    check(all(map(isfinite,power+resistance)),"finite differences")
    print(polarized,"polarized rows,",len(power),"powers, max absolute change",max(power))
    print(len(resistance),"resistance comparisons, max relative change",max(resistance),
          "and",disconnected,"unchanged open circuits")


def compare_fields():
    import numpy as np
    for name in ("periodic","panels","pixels"):
        a,b=[record(base/(name+".json")) for base in (DATA,HERE)]
        check(a.keys()==b.keys(),name)
        peak=0.
        for k,row in a.items():
            other=b[k]
            if name!="pixels":
                check(row["id"]==other["id"] and row["cycles"]==other["cycles"],k)
                for param in row["parameters"]:
                    u,v=[z["parameters"][param] for z in (row,other)]
                    check((u==v if param!="dx" else abs(u-v)<1e-9),k+" "+param)
                for param in ("exposure","geometry"):
                    check(row.get(param)==other.get(param),k+" "+param)
                for new,old in zip(other["outputs"],row["outputs"],strict=True):
                    for p,q in zip(new,old,strict=True):
                        for key,t in q.items():
                            error=np.max(np.abs(np.asarray(p[key])-t))
                            check(np.allclose(t,p[key],rtol=5e-5,atol=2e-8 if name=="periodic"
                                              else 1e-10),f"{k} {key} {error}")
                            peak=max(peak,error)
            else:
                for p,q in zip(row,other,strict=True):
                    for name2 in p:
                        error=np.max(np.abs(np.asarray(p[name2])-q[name2]))
                        check(np.allclose(p[name2],q[name2],rtol=5e-5,atol=5e-12),
                              f"{k} {name2} {error}")
                        peak=max(peak,error)
        print(name,len(a),"largest difference",peak,flush=True)
    x,y=[np.fromfile(base/"fields.bin",dtype="<c8") for base in (DATA,HERE)]
    check(x.shape==y.shape and np.max(abs(x-y))<1e-4,"displayed field slices")
    print("largest displayed field difference",np.max(abs(x-y)))
    x,y=[np.fromfile(base/"pupil.bin",dtype="<f4") for base in (DATA,HERE)]
    check(x.shape==y.shape and np.allclose(x,y,rtol=1e-4,atol=1e-6),"angular distribution")
    print("largest angular density difference",np.max(abs(x-y)))
    check(record(DATA/"edges.json")==record(HERE/"edges.json"),"edge rasters")


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--solve",action="store_true")
    ap.add_argument("-j",type=int,default=1)
    ap.add_argument("--device",type=int,default=0)
    ap.add_argument("--record-controls",type=Path,metavar="MAP_DIR",
                    help="write controls from raw intermediate maps, then exit")
    ap.add_argument("--output",type=Path,default=HERE)
    opt=ap.parse_args()
    for key in ("MKL_NUM_THREADS","OPENBLAS_NUM_THREADS","OMP_NUM_THREADS"):
        os.environ[key]="1"
    if opt.record_controls:
        save_controls(opt.record_controls,opt.output/"controls.json")
        return
    run("tests/wafer_records.py")
    validate_statistics()
    run("tests/wafer_likelihood.py")
    run("tests/wafer_order.py")
    run("src/wafer_challenge.py","checks")
    run("tests/wafer_challenge_checks.py","--numerical")
    run("tests/wafer_ito_transfer.py")
    run("tests/wafer_ito_slab.py")
    run("tests/wafer_ito_sampling.py")
    run("tests/wafer_ito_circuit.py")
    run("tests/wafer_pads.py")
    run("tests/wafer_sidewall.py","--controls-only")
    from wafer_ito import numerical
    numerical()
    repeat_counts()
    if opt.solve:
        run("src/wafer_suite.py","--stage","waves","-j",opt.j)
        for name in ("wafer.csv","wafer_li.csv"):
            anchors(name)
        run("src/wafer_suite.py","--stage","contacts")
        run("tests/wafer_ito.py","--compare",HERE)
        run("tests/wafer_sidewall.py","--compare",HERE)
        run("tests/wafer_wall_study.py","--data",HERE)
        solver_differences(HERE)
        run("src/wafer_suite.py","--stage","maxwell","--device",opt.device)
        compare_fields()
        run("tests/wafer_challenge_checks.py","--numerical",HERE)
        save_controls(WORK,HERE/"controls.json")
        a,b=[record(d/"controls.json") for d in (DATA,HERE)]
        check(abs(a["central"]["coherent_mean_electrons"]-
                  b["central"]["coherent_mean_electrons"])<.5,"unblocked central pixel")
    print("All requested wafer comparisons passed.")


if __name__=="__main__":
    main()
