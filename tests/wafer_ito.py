"""Check the common optical and electrical masks and the three contact studies.

The archival tests use the Python standard library, including an independent
flood fill and energy sum from the plotted potentials. With --numerical, also
regenerate all ten masks, recompute connectivity and exercise the solvers.
"""
from array import array
import argparse
import base64
import csv
import itertools
import json
import math
from pathlib import Path
import sys
import zlib

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"src"))
DATA=ROOT/"results/wafer"
from masks import require

FORMS=("minus","ideal","plus","round","rough")
LABELS="AB"
R=2.3e-6/88e-9
SHAPE=(940,640)
VOLUMES=(("ideal","A"),("plus","A"),("plus","B"))


def load(name,root=DATA):
    return json.loads((root/(name+".json")).read_text("ascii"))


def table(name,root=DATA):
    with (root/(name+".csv")).open("r",encoding="ascii",newline="")as f:
        return list(csv.DictReader(f))


def voltage(sample):
    require(tuple(sample["shape"])==SHAPE,"sheet dimensions")
    v=array("f")
    v.frombytes(zlib.decompress(base64.b64decode(sample["voltage"],validate=True)))
    if sys.byteorder=="big":v.byteswap()
    require(len(v)==math.prod(SHAPE) and v.itemsize==4,"voltage encoding")
    return v


def flood(v):
    """Reconstruct contacts in the cropped frame. Recount every component."""
    H,W=SHAPE
    ends=bytearray(len(v))
    for side,x,rows in [(1,30,[0,2,4,6,8]),(2,590,[0,2,5,7])]:
        for row in rows:
            for y in range(40+100*row,100+100*row):
                for j in range(y*W+x,y*W+x+20):
                    require(v[j]==2-side,"electrode potential")
                    ends[j]=side
    seen=bytearray(len(v))
    pieces=area=spanning=unknowns=0
    energy=error=0.
    for first,value in enumerate(v):
        if value==-1. or seen[first]:continue
        pieces+=1
        flags=free=0
        seen[first]=1
        group=[first]
        for i in group:
            x=v[i]
            side=ends[i]
            flags|=side
            require((x==-2 or 0<=x<=1)and 0<i%W<W-1 and W<=i<len(v)-W,
                    "cropped footprint")
            divergence=0.
            for j in (i-1,i+1,i-W,i+W):
                y=v[j]
                if y==-1.:continue
                if not seen[j]:
                    group.append(j)
                    seen[j]=1
                if j>i:energy+=(x-y)**2
                divergence+=x-y
            if not side:
                error=max(error,abs(divergence))
                free+=1
        area+=len(group)
        if flags==3:
            spanning+=1
            unknowns+=free
            require(all(v[j]>=0 for j in group),"active sheet")
        else:
            fixed={0:-2.,1:1.,2:0.}[flags]
            require(all(v[j]==fixed for j in group),"isolated and floating material")
    require(error<3.e-7,"float32 local conservation")
    return pieces,area,spanning,unknowns,energy


def sheets(root=DATA):
    maps=load("voltage",root)
    data=load("sheet",root)
    require(len(data)==20 and len(maps)==10,"sheet results")
    rows={(d["form"],d["label"],d["spacing_nm"]):d for d in data}
    largest=0.
    for f,k in itertools.product(FORMS,LABELS):
        a,b=rows[f,k,1.],rows[f,k,.5]
        p=flood(voltage(maps[f+"_"+k]))
        require(p[:4]==(a["components"],a["area"],a["crossing_components"],a["unknowns"]),
                "archived connectivity "+f+k)
        require(abs(p[4]-a["dimensionless"])<2.e-8,"archived energy")
        require(b["area"]==4*a["area"] and a["components"]==b["components"],"refinement")
        expected=int(k=="A" or f in ("plus","rough"))
        for r in (a,b):
            require(r["crossing_components"]==expected and 0<=r["balance"]<1.e-7 and
                    0<=r["residual"]<5.e-10,"spanning and energy")
            if expected:
                require(abs(R-r["ohms"]*r["dimensionless"])<1.e-10 and
                        abs(r["amps_1mv"]*r["ohms"]-1.e-3)<1.e-12,"current units")
                largest=max(largest,abs(a["ohms"]/b["ohms"]-1.))
            else:
                require(r["ohms"] is None and r["amps_1mv"]==r["dimensionless"]==0,
                        "open circuit")
    require(largest<.005,"fixed horizontal boundary")
    print("Ten voltage fields, all terminal sites and 20 sheet solutions checked. Maximum relative shift",largest)
    return rows


def contact_counts(s,root=DATA):
    raw=table("contacts",root)
    values={}
    require(len(raw)==195,"edge samples")
    for r in raw:
        m={k:int(v)for k,v in r.items()}
        values[m["seed"],m["bias"]]=m
    totals=[]
    for b in (-2,0,2):
        for n in (1729,*range(100000,100064)):
            m=values[n,b]
            for k in LABELS:
                c=m["spanning_"+k]
                require(0<=c<=m["parts_"+k] and c<=4,"edge components")
                if n==1729 and not b:
                    a=s["rough",k,1.]
                    require((m["area_"+k],m["parts_"+k],c)==
                            (a["area"],a["components"],a["crossing_components"]),
                            "common roughness realization")
                if b>-2:
                    u=values[n,b-2]
                    require(m["area_"+k]>u["area_"+k] and
                            (not u["spanning_"+k] or c>0),"nested shifts")
        totals.append([sum(values[n,b]["spanning_"+k]>0 for n in range(100000,100064))
                       for k in LABELS])
    require(totals==[[64,25],[64,54],[64,64]],"sensitivity counts")
    print("Three shifts of the same 64 paired fields, plus the displayed field",totals)


def reference():
    # Transfer the tangential E and H amplitudes back to the illuminated
    # face. This check uses the raw spectral bracket and layer thicknesses.
    import cmath
    f=(632.8-631.36737)/(632.96338-631.36737)
    top=(1-f)*(1.84054+.01204j)+f*(1.83934+.01214j)
    bottom=(1-f)*(1.65329+.02688j)+f*(1.65097+.02712j)
    substrate=3.88163+.01896923j
    E,H=1.,substrate
    stack=[(1.46,1009.)]
    for j in range(11):
        p=(j+.5)/11.
        stack.append((p*top+(1.-p)*bottom,8.))
    for z,d in stack:
        phase=2*math.pi/632.8*z*d
        a,b=cmath.cos(phase),-1j*cmath.sin(phase)
        E,H=a*E+b/z*H,b*z*E+a*H
    R=abs((E-H)/(E+H))**2
    T=substrate.real*abs(2./(E+H))**2
    return [R,T,1-R-T]


def optical(s,root=DATA):
    check=load("graded",root)
    require(0<=check["operators"]<2.e-12 and 0<=check["flat"]<2.e-10 and
            len(check["planar"])==3,"planar and square controls")
    require(max(abs(a-b)for a,b in zip(check["planar"],reference()))<1.e-11,
            "layer matrix")
    extras={"eps","height87","height89","oxide1008","oxide1010","depth1","depth5","depth21"}
    expected=set()
    for h in (7,9,11,13,15):
        kinds=set(FORMS) if h!=15 else {"ideal","plus"}
        if h==9:kinds|=extras
        expected.update(itertools.product([h],kinds,["direct","inverse"],LABELS,"ps"))
    require(len(expected)==240,"expected optical data")
    for row in table("conductor",root):
        h=int(row["h"])
        n=row["name"]
        label=row["label"]
        expected.remove((h,n,row["rule"],label,row["polarization"]))
        f="ideal" if n in extras else n
        require(row["form"]==f and int(row["area_nm2"])==s[f,label,1.]["area"],
                "optical and DC area")
        require(int(row["layers"])==(int(n[5:])if n.startswith("depth")else 11) and
                float(row["height"])==(int(n[6:])if n.startswith("height")else 88) and
                float(row["oxide"])==(int(n[5:])if n.startswith("oxide")else 1009) and
                row["profile"]==("eps"if n=="eps"else "n"),"depth and thickness")
        powers=[float(row["R"+str(i)])for i in range(9)]
        R,T,A=[float(row[k])for k in ["reflected","entered","absorbed"]]
        require(min(powers)>=0. and min(R,T,A)>0. and abs(sum(powers)-R)<1.e-9 and
                abs(R+T+A-1.)<1.e-10,"flux accounting")
    require(not expected,"all optical cases")
    print("240 polarized ITO results, Fourier coverage, area, powers and planar transfer checked.")


def volumes(root=DATA):
    raw=table("volume",root)
    scenarios=["uniform","graded","transfer100","resistive"]
    rows={(int(a["level_nm"]),a["form"],a["label"],a["contact"]):a for a in raw}
    require(len(rows)==len(raw)==39,"volume count")
    geometry=[(170000,2400,2400),(284016,6000,4800),(199168,3600,2400)]
    for (f,k),areas in zip(VOLUMES,geometry):
        for level in (8,4,2,1):
            for c in (["graded"] if level==1 else scenarios):
                row=rows[level,f,k,c]
                require(tuple(int(row[u])for u in ("area_nm2","active_left","active_right"))==areas,
                        "active areas")
                require(0<=float(row["residual"])<1.e-7 and 0<=float(row["balance"])<2.e-7 and
                        int(row["cells"])>0 and 0<int(row["iterations"])<=500,"volume convergence")
                parts=[float(row[p])for p in ("horizontal","vertical","contacts")]
                require(min(parts)>=0. and abs(sum(parts)-1.)<2.e-7 and
                        0<float(row["top_bottom"])<1.,"volume powers")
                rc={"transfer100":R*1.e-14,"resistive":3.e-7}.get(c,0.)
                require(float(row["grading"])==(.0 if c=="uniform" else .5) and
                        math.isclose(float(row["specific"]),rc,rel_tol=1.e-12),"interface setting")
                value=float(row["ohms"])
                require(value>0 and ((parts[2]>0)==(rc>0)),"finite interface")
                if c=="resistive":
                    require(1.<value/(rc*1.e18*(1/areas[1]+1/areas[2]))<1.001,"contact limit")
                if level==1:
                    other=float(rows[2,f,k,c]["ohms"])
                    print("Finer surface mesh",f,k,value,"ohms, change relative to 2 nm",value/other-1)
    v=load("spread",root)
    x,z,vv=v["x"],v["z"],v["voltage"]
    require(x[0]==z[0]==0 and x[-1]==600 and z[-1]==88 and len(z)==51 and
            all(0<b-a<=2 for e in (x,z)for a,b in zip(e,e[1:])) and
            len(vv)==50 and all(len(L)==len(x)-1 and all(0<=r<=1 for r in L)for L in vv),
            "cross-section mesh")
    require(abs(v["ohms"]-float(rows[1,"ideal","A","graded"]["ohms"]))<1.e-8,
            "cross-section solution")
    y=v["y"][1]-v["y"][0]
    require(len(v["current"])==len(x)-1 and v["y"][0]<=50<v["y"][1],"displayed section")
    sigma=v["conductivity"][0]
    for i,(a,b)in enumerate(zip(x,x[1:])):
        g=2*sigma*(b-a)*y/88/(z[1]-z[0])
        current=g*((1.-vv[0][i]) if 10<=a<30 else -vv[0][i] if 570<=a<590 else 0.)
        require(abs(current-v["current"][i])<1.e-11,"upper terminal current")
    print("39 volume solutions, energy shares and display cross section checked.")


def plane_pixels(src,w,h):
    a=array("H")
    a.frombytes(zlib.decompress(base64.b64decode(src,validate=True)))
    if sys.byteorder=="big":a.byteswap()
    require(a.itemsize==2 and len(a)==w*h,"voltage plane dimensions")
    return a


def planes(root=DATA):
    values={r["form"]+"_"+r["label"]+"_"+("fine" if r["level_nm"]=="1"else r["contact"]):r
            for r in table("volume",root)if int(r["level_nm"])<=2}
    raw=load("planes",root)
    require(set(raw)==set(values) and len(raw)==15,"voltage section series")
    template=load("voltage",root)
    reference={}
    for k,item in raw.items():
        row=values[k]
        level=int(row["level_nm"])
        source=k.rsplit("_",1)[0]
        require((item["x_nm"],item["y_nm"],item["row_nm"])==(280,80,150.5),"physical section")
        require(item["level_nm"]==level and
                item["depth_nm"]==([.5,45.,87.] if level==1 else [1.,45.,87.]),"selected depths")
        require(abs(item["ohms"]/float(row["ohms"])-1.)<1.e-9,"section calculation")
        if source not in reference:
            reference[source]=bytes(0 if v==-1 else 1 if v==-2 else 2
                                    for v in voltage(template[source]))
        geometry=reference[source]
        cuts=[plane_pixels(item[z],640,940) for z in ("top","middle","base")]
        for c in cuts:
            require(bytes(x if x<2 else 2 for x in c)==geometry,"cross section and sheet")
        xz=plane_pixels(item["xz"],640,88)
        require(bytes(x if x<2 else 2 for x in xz)==geometry[70*640:71*640]*88,"sidewalls")
        for j,c in zip((0,44,87),cuts):
            require(xz[640*j:640*(j+1)]==c[640*70:640*71],"orthogonal section")
        gap=max(abs(x-y)for x,y in zip(cuts[0],cuts[2]))/65533.
        require(abs(gap-float(row["top_bottom"]))<=1./65533,"depth range")
        if k=="ideal_A_fine":
            sample=load("spread",root)
            for j,v in enumerate(sample["voltage"]):
                for i,val in enumerate(v):
                    start=640*int(sample["z"][j])+20+int(sample["x"][i])
                    require(abs((xz[start]-2)/65533.-val)<1.e-5,"plotted profile")
    print("All 60 voltage planes checked against the mask, common line and voltage range.")


def substrates(root=DATA):
    """Check the material substitution controls, independent of the solver."""
    nominal=(1.46,3.88163,.01896923)
    oxide=1.463065+(1.462437-1.463065)*(632.8-620.)/20.
    si=(3.879+.016444j)+(3.861+.015432j-3.879-.016444j)*(632.8-630.)/10.
    expected=set(itertools.product((9,13),("oxide","silicon","both"),("direct","inverse"),LABELS,"ps"))
    for row in table("indices",root):
        case=row["case"]
        expected.remove((int(row["h"]),case,row["rule"],row["label"],row["polarization"]))
        v=(nominal[0] if case=="silicon" else oxide,
           *(nominal[1:] if case=="oxide" else (si.real,si.imag)))
        require(max(abs(a-float(row[b]))for a,b in zip(v,("oxide","n","k")))<1.e-12,"input indices")
        power=[float(row["R"+str(j)])for j in range(9)]
        r,t,a=[float(row[x]) for x in ("reflected","entered","absorbed")]
        require(min(*power,r,t,a)>0. and abs(sum(power)-r)<1e-9 and abs(r+t+a-1.)<1e-10,
                "substrate power")
    require(not expected,"complete alternatives")
    print("48 polarized substrate checks across both cutoffs and rules.")


def coverage(root=DATA):
    s=sheets(root)
    contact_counts(s,root)
    optical(s,root)
    substrates(root)
    volumes(root)
    planes(root)


def numerical():
    import numpy as np
    from scipy.ndimage import label,gaussian_filter
    from scipy.special import ndtr
    import wafer_contact as electrical
    from wafer_volume import controls
    electrical.controls()
    controls()
    maps=load("voltage")
    for f,k in itertools.product(FORMS,LABELS):
        bitmap=electrical.mask(k,f)[electrical.REGION]
        v=np.asarray(voltage(maps[f+"_"+k])).reshape(SHAPE)
        require(np.array_equal(v!=-1,bitmap),"exact common mask")
    blurred=[gaussian_filter(electrical.mask(k,"ideal").astype("f"),8.,mode="constant")
             for k in LABELS]
    original=None
    pad=electrical.terminals()
    for row in table("contacts"):
        seed=int(row["seed"])
        if original!=seed:
            field=np.random.default_rng(seed).standard_normal((1200,1200),dtype="f")
            gaussian_filter(field,40/np.sqrt(2.),mode="wrap",output=field)
            field-=field.mean(dtype="d")
            field*=2./field.std(dtype="d")
            original=seed
        t=ndtr(-(field+int(row["bias"]))/8.)
        for k,base in zip(LABELS,blurred):
            active=base>=t
            tags,n=label(active)
            s=set(tags[pad>0]) & set(tags[pad<0])
            require(active[pad!=0].all() and
                    (int(active.sum()),n,len(s))==tuple(int(row[z+"_"+k])
                     for z in ("area","parts","spanning")),"paired fields")
    print("Printed masks, electrical controls and all 390 edge configurations reproduced.")


def compare(root):
    import numpy as np
    for name in ("conductor","indices","volume","contacts"):
        a,b=table(name),table(name,root)
        require(len(a)==len(b),"repeat "+name)
        for r,s in zip(a,b):
            for k,x in r.items():
                if name=="volume" and k in ("residual","balance","iterations"):continue
                try:f=float(x)
                except ValueError:
                    require(x==s[k],name+" labels")
                    continue
                require(math.isclose(f,float(s[k]),rel_tol=1.e-6,abs_tol=1.e-8),name+" "+k)
    for a,b in zip(load("sheet"),load("sheet",root),strict=True):
        for k,v in a.items():
            if k in ("balance","residual"):continue
            if type(v)==float:require(math.isclose(v,b[k],rel_tol=1.e-7),"sheet "+k)
            else:require(v==b[k],"sheet "+k)
    for k,v in load("spread").items():
        np.testing.assert_allclose(v,load("spread",root)[k],rtol=1.e-6,atol=1.e-8)
    v=load("voltage",root)
    for k,t in load("voltage").items():
        np.testing.assert_allclose(voltage(t),voltage(v[k]),rtol=1.e-6,atol=1.e-7)
    original,again=load("planes"),load("planes",root)
    for tag,r in original.items():
        for key in ("top","middle","base","xz"):
            h=88 if key=="xz" else 940
            x,y=[np.array(plane_pixels(p[key],640,h),dtype="i4") for p in (r,again[tag])]
            require(np.max(abs(x-y))<=1,"repeated plane level")
    print("Repeated conductor solves and displayed sections agree.")


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--numerical",action="store_true")
    ap.add_argument("--compare",type=Path)
    a=ap.parse_args()
    coverage()
    if a.numerical:numerical()
    if a.compare:
        coverage(a.compare)
        compare(a.compare)
