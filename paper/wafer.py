"""Render the optics supplement directly from the archived powers and fields."""
import base64, csv, json, math
import numpy as np
from PIL import Image
from art import (ROOT,T,Plate,INK,TEAL,SUB,MUT,PAPER,WHITE,SOFT,LINE,NIGHT,
                 MINT,HONEY,WARM,EXAMPLES,require)

R=ROOT/"results/wafer"
SIGNED="abf8ed 34c8ed 3366ab 193355 081821 702a30 db4939 ff9b3b ffefb4"
CAMERA="081221 0c2032 164768 1e98ad 50dbbe ffcb6d ff7f49 fff9d6"


def archive(key):
    return json.loads((R/(key+".json")).read_text(encoding="utf8"))


def rows(key):
    with (R/(key+".csv")).open(encoding="ascii",newline="")as f:
        return list(csv.DictReader(f))


def raster(a,stops):
    table=np.array([list(bytes.fromhex(h))for h in stops.split()],float)
    data=np.clip(a,0.,1.)*(len(table)-1)
    i=np.minimum(data.astype(int),len(table)-2)
    return Image.fromarray(np.rint(table[i]+(data-i)[...,None]*(table[i+1]-table[i])).astype('u1'))


def fields():
    a=np.fromfile(R/"fields.bin","<c8").reshape(2,300,300)
    require(np.max(abs(a))<3.2,"common scale")
    p=Plate("silicon",184)
    p.rect(0,0,502,184,NIGHT,4)
    labels=("Pattern A","Oxide ridges","Nitride ridges")
    for j,x in enumerate([27,188,349]):
        p.label(x+63,17,labels[j],10.1,"Bold",WHITE,"center")
        if not j:
            u=10.5
            p.rect(x,25,126,126,"#0b1924")
            for n,v in enumerate(EXAMPLES["plane"][1]):
                if v=="#":p.rect(x+(n%6+3)*u,25+(n//6+1)*u,u,u,HONEY)
            p.label(x+63,172,"1,200 nm square",8.9,"UI",WHITE,"center")
        else:
            p.put(x,25,126,126,raster(.5+a[j-1].real/6.4,SIGNED))
    p.put(225,163,212,8,raster(np.linspace(0,1,512)[None,:],SIGNED))
    for i,(x,v)in enumerate([(217,"−3.2"),(331,"0"),(445,"+3.2")]):
        p.label(x,170.6,v,9.2,"Mono",WHITE,["right","center","left"][i])
    p.finish()


def edge_plot():
    edge=archive("edges")
    data=[np.unpackbits(np.frombuffer(base64.b64decode(edge["rough_"+k]["data"]),dtype="u1"))
          .reshape(1020,720) for k in ("cleanA","hole4")]
    a,b=data
    require(np.all(a>=b) and (a-b).sum()==8965,"area removed")
    require((a-b)[260:360,260:360].sum()==8912,"area inside target")
    r,s=[np.unpackbits(np.frombuffer(base64.b64decode(edge["round_"+k]["data"]),dtype="u1"))
          .reshape(1020,720) for k in ("cleanA","hole4")]
    require(np.all(r>=s) and (r-s).sum()==10000 and (r-s)[260:360,260:360].sum()==9896,
            "rounded deletion")
    p=Plate("printing",147)
    for j,(m,x,label)in enumerate(zip([a,b,a-b],[26,193,360],["Before","After","Lost area"])):
        p.label(x+58,12,label,10.3,"Bold",INK,"center")
        g=m[200:420,200:420]
        rgb=np.where(g[:,:,None],list(bytes.fromhex((HONEY if j<2 else MINT)[1:])),
                     list(bytes.fromhex(NIGHT[1:]))).astype('u1')
        p.put(x,22,116,116,Image.fromarray(rgb))
        if j==2:
            e=116*60/220
            for z in (e,116-e):
                p.line(x+e,22+z,x+116-e,22+z,WHITE,.8,True)
                p.line(x+z,22+e,x+z,22+116-e,WHITE,.8,True)
    p.label(167,87,"−",19,"Bold",TEAL,"center")
    p.label(334,87,"=",19,"Bold",TEAL,"center")
    p.finish()


def pupil_view():
    angle=632.8/144000
    values=np.fromfile(R/"pupil.bin","<f4").reshape(730,730)
    charge=values*angle**2*1e9*.6*.4412
    f=raster(np.log1p(charge)/math.log1p(55002),CAMERA)
    p=Plate("pupil",171)
    p.rect(0,0,502,171,NIGHT,4)
    for j,x in enumerate((15,178)):
        p.label(x+70,16,["Before stop","Six windows"][j],10.3,"Bold",WHITE,"center")
        p.put(x,24,140,140,f)
        if j:
            u=140/365
            w=.3*u/angle
            p.rect(x+70-w,94-w,w*2,w*2,NIGHT)
            for k,(dx,dy)in enumerate([(120,0),(0,120),(120,120),(120,-120),(0,156),(84,60)]):
                a=x+70+u*dx
                b=94+u*dy
                d=4.5*u
                for i in (-d,d):
                    for col,t in [(NIGHT,2.),(WHITE if k<4 else HONEY,1.)]:
                        p.line(a+i,b-d,a+i,b+d,col,t)
                        p.line(a-d,b+i,a+d,b+i,col,t)
    p.label(409,21,"One window",10.3,"Bold",WHITE,"center")
    for j in range(9):
        for i in range(9):
            color="#ec7657" if not ((i%2)or(j%2))else ("#1b5758" if (i+j)%2 else "#1c3a57")
            p.rect(360+i*11,31+j*11,9.9,9.9,color,.8)
    p.label(409,148,"25 red sites",9.6,"Bold",HONEY,"center")
    p.finish()


def coating():
    vals=rows("wafer")
    def pick(k,label):
        group=[float(row["R2"])for row in vals if row["h"]=="13" and row["label"]==label
               and row["condition"]==("nominal" if k==100 else "oxide"+str(k))]
        require(len(group)==2,"two polarizations")
        return sum(group)*5e5
    p=Plate("coating",132)
    p.label(1,12,"Oxide below nitride",9.6,"Bold",INK)
    p.label(144,12,"A",10.1,"Bold",WARM,"right")
    p.label(200,12,"B",10.1,"Bold",TEAL,"right")
    p.label(265,12,"B / A",9.5,"Bold",INK,"right")
    p.label(396,12,"Reflected power in parts per million",9.4,"Bold",SUB,"center")
    for i,k in enumerate([0,50,95,100,105,150]):
        y=31+17.8*i
        a,b=pick(k,"0"),pick(k,"109")
        if k==100:p.rect(0,y-11.8,502,17.9,SOFT,1.2)
        p.label(3,y,str(k)+" nm",9.2,"Bold" if k==100 else "UI",INK)
        for j,(v,c)in enumerate(zip((a,b),(WARM,TEAL))):
            p.label(144+j*56,y,f"{v:,.0f}",9.8,"Mono",c,"right")
            p.rect(298,y-8.9+j*6.1,v*196/12000,4.8,c)
        p.label(265,y,f"{b/a:.2f}",9.7,"Mono",INK,"right")
    p.line(298,18,298,128,LINE,.5)
    p.finish()


def lookup(key,folder=R):
    powers={}
    with (folder/(key+".csv")).open(encoding="ascii",newline="")as f:
        for r in csv.DictReader(f):
            c=int(r["h"]),r["condition"],r["label"]
            powers.setdefault(c,[]).append(float(r["R2"])*1e6)
    def pair(h,k):
        arr=[powers[h,k,v]for v in ("0","109")]
        require(all(len(row)==2 for row in arr),"polarization sum")
        return [sum(row)/2 for row in arr]
    return pair


def write(name,txt):
    (T/(name+".tex")).write_text(txt.strip()+"\n",encoding="utf8",newline="\n")


def tab(name,heading,body,before=""):
    n=len(heading)
    require(all(len(r)==n for r in body),name+" columns")
    lines=[before,r"\tabopen",r"\begin{tabular*}{\linewidth}{@{\extracolsep{\fill}}l"+"r"*(n-1)+"@{}}",
           r"\toprule"," & ".join(heading)+r"\\",r"\midrule"]
    lines+=[" & ".join(row)+r"\\" for row in body]
    lines+=[r"\bottomrule",r"\end{tabular*}",r"\tabclose"]
    write(name,"\n".join(lines))


def modal_table(data,folder=R):
    direct,inverse=[lookup(file,folder)for file in ("wafer","wafer_li")]
    def row(name,vals):
        return [name]+["--" if x is None else f"{x:,.0f}"for x in vals]
    def grid(kind,h):
        case=data[f"{kind}_{h:.5f}"]
        return sum(pol[-1]["monitor"][1] for pol in case["outputs"])*5e5
    body=[]
    for wave,txt in [(direct,"Direct"),(inverse,"Inverse")]:
        for h in (9,21):
            body.append(row(txt+fr", $h={h}$",wave(h,"silica")+wave(h,"nominal")))
    checks=[]
    for h in (10,20/3,5,4,2.5):
        both=[grid("n"+s,h)for s in "AB"]
        small=[grid("s"+s,h)for s in "AB"]
        spacing="$20/3$" if h==20/3 else str(h)
        body.append(row(f"Time grid, {spacing} nm",small+both))
        for tag in ("nA","nB","sA","sB"):
            item=data[f"{tag}_{h:.5f}"]
            require(item["cycles"][-2:]==[56,76],"final two time windows")
            for pol in item["outputs"]:
                for a,b,c in zip(pol[-1]["monitor"],pol[-1]["radiated"],pol[-2]["monitor"],strict=True):
                    checks.append((abs(a-b)*1e6,abs(a-c)*1e6))
    require(len(checks)==320,"five grids, four gratings, two polarizations, eight orders")
    air,drift=map(max,zip(*checks))
    move=grid("nA",2.5)-grid("nA",10)
    ox=grid("sB",2.5)/grid("sA",2.5)
    nt=grid("nB",2.5)/grid("nA",2.5)
    lo,hi=sorted([b/a for a,b in [direct(21,"nominal"),inverse(21,"nominal")]])
    write("ratios-check",f"On the 2.5 nm grid, the ratio $B/A$ is {ox:.2f} for oxide and {nt:.2f} for nitride. "
                        f"For nitride at $h=21$ the Fourier calculations give {lo:.2f} and {hi:.2f}. "
                        "The inverse rule is closer to the finest time grid. All methods give more power for $B$."
                        "\n\nAcross five grids, four gratings, two incident polarizations and eight noncentral orders, "
                        f"the largest difference between power calculated in air and from the currents is {air:.3f} ppm. "
                        f"Moving the last six-cycle window from cycle 56 to 76 changes a reading in air by at most "
                        f"{math.ceil(drift*100)/100:.2f} ppm.")
    tab("orders-table",["Method","Oxide $A$","Oxide $B$","Nitride $A$","Nitride $B$"],
        body,r"\newcommand{\nitrideShift}{"+f"{move:.0f}"+"}")


def sensitivity(folder=R):
    direct,inverse=[lookup(file,folder)for file in ("wafer","wafer_li")]
    a,b=inverse(13,"nominal")
    c,d=inverse(13,"oxide150")
    require(c<a and d<b and d/c>b/a,"coating test")
    write("coating-check",
          f"The inverse rule at the same cutoff gives ratios {b/a:.2f} and {d/c:.2f} at 100 and 150 nm. "
          f"The powers at 150 nm are {c:,.0f} and {d:,.0f} ppm. Both signals again decrease, "
          "but the ratio is sensitive to the method, especially when its denominator is small.")
    cond=("nominal silica height76 height79 height81 height84 oxide0 oxide50 oxide95 oxide105 "
          "oxide150 bias-2 bias+2 index1.89 index1.98 index2.02 taper2 taper4 taper8").split()
    tilted=["angle"+str(x)for x in range(0,360,45)]
    def ratios(wave,h,labels):
        return [b/a for a,b in [wave(h,k)for k in labels]]
    scenarios=[v for fn in [direct,inverse]for h in (9,13)for v in ratios(fn,h,cond+tilted)]
    require(len(scenarios)==108,"all stack comparisons")
    a=ratios(direct,13,tilted)
    b=ratios(inverse,13,tilted)
    write("process-check",
          f"Across the eight azimuths at $h=13$, the ratio ranges from {min(a):.2f} to {max(a):.2f} "
          f"with the direct rule and from {min(b):.2f} to {max(b):.2f} with the inverse rule. "
          f"Over 27 settings at both $h=9$ and $h=13$ with both rules, $B$ is brighter in this order "
          f"in {sum(v>1 for v in scenarios)} of 108 comparisons.")



def rates(source):
    values={}
    for r in rows(source):
        key=(r["test"],int(r["incident_total"]),r["readout"],r["layout"],
             r["library"] if source=="refine" else None)
        require(key not in values,"duplicate score")
        mat=json.loads(r["confusion"])
        require(sum(sum(row) for row in mat)==int(r["total"]),"exposure check")
        correct=sum(row[j] for j,row in enumerate(mat))
        require(correct==int(r["correct"]),"accuracy check")
        values[key]=100*correct/int(r["total"])
    def pct(test,layout="designed",n=10**9,readout="summed",bank="10"):
        source_grid=("matched" if test.endswith("-matched") else bank) if source=="refine" else None
        return values[test,n,readout,layout,source_grid]
    return pct


def ppm_mesh(data):
    def signal(k,h):
        point=data[f"{k}_{h:.5f}"]
        j=point["cycles"].index(42)
        return 5e5*np.sum([r[j]["counts"][:6]for r in point["outputs"]],axis=0)
    subset=["cleanA","hole0","hole4","hole8"]
    a,b=[np.asarray([signal(k,h)for k in subset])for h in (5,4)]
    clip=np.max(np.abs(b-a))
    diff=np.max(np.abs(b[1:]-b[0]))
    resid=np.max(np.abs((a[1:]-a[0])-(b[1:]-b[0])))
    write("mesh-check",
          f"Repeat the clean case and deletions in the upper left, middle and lower right on a 4 nm mesh. "
          f"Across these four panels and six windows, changing from 5 to 4 nm at cycle 42 moves a reading "
          f"by at most {clip:.3f} ppm. The largest clean-to-fault change on the finer mesh is {diff:.3f} ppm. "
          f"The largest discrepancy in these changes across the grids is {resid:.3f} ppm.")


def decision_tables():
    flat,camera,challenge=map(rates,["panel","camera","challenge"])
    fine=rates("refine")
    body=[]
    for exponent in [7,8,9,10]:
        body.append([fr"$10^{{{exponent}}}$"]+[
            f"{flat('panel',k,10**exponent,'ideal'):.2f}"for k in ("tilt","grid","tenths")])
    tab("aperture-table",["Incident photons","Tilted","Four windows","Six windows"],body)
    spreads=[flat(tag,"tenths",10**8,"ideal")for tag in ("small","panel","large")]
    write("width-check",
          f"At $10^8$ photons, the six collectors give {spreads[0]:.2f}\\%, {spreads[1]:.2f}\\% and "
          f"{spreads[2]:.2f}\\% for half-widths of 0.009, 0.018 and 0.025, respectively. "
          "Making a window larger collects more light but also averages over more angles. "
          "The incident dose stays fixed in this comparison.")
    body=[]
    for name,p,k in [("Beam","beam",8),("Beam","beam",9),("Beam","beam",10),
                     ("Plane wave","flat",9)]:
        n=10**k
        body.append([name+fr", $10^{{{k}}}$"]+
                    [f"{camera(p,layout,n):.2f}" for layout in ("grid","tenths","designed")]+
                    [f"{camera(p,'designed',n,'pixels'):.2f}"])
    tab("camera-table",["Input and dose","Four","Tenths","Selected","Sites"],body)
    body=[]
    def percent(z):
        return "--"if z is None else f"{z:.2f}"
    for name,vals in [
        ("Plane, 10 to 5 nm",[camera(q)for q in ("plane","camera-transfer-absolute","camera-transfer-paired")]),
        (r"Beam, 10 to $20/3$ nm",[challenge("beam-matched"),challenge("beam-transfer"),None]),
        ("Beam, 10 to 5 nm",[fine("beam-matched"),fine("beam-transfer"),None]),
        ("Rough, 10 to 5 nm",[fine("rough-matched"),fine("rough-transfer"),None]),
        ("Shifted beam",[camera("move"+suffix)for suffix in ("","-absolute","-paired")]),
        ("Rough edges",[camera("rough"+suffix)for suffix in ("","-absolute","-paired")]),
        ("Both changes",[camera("moved"+suffix)for suffix in ("","-absolute","-paired")])]:
        body.append([name]+list(map(percent,vals)))
    tab("library-table",["Test","Matched","Unchanged","Corrected"],body)
    a=fine("beam-transfer",bank="20/3")
    b=fine("rough-transfer",bank="20/3")
    write("library-check",
          f"Using $20/3$ nm predictions for the 5 nm beam tests gives {a:.2f}\\% on the smooth "
          f"pattern and {b:.2f}\\% on the rough one.")
    a,b=[camera("rough-"+x,n=2*10**9)for x in ("before","independent")]
    write("reference-check",
          f"With the first roughness field and $10^9$ photons per exposure, the noisy same-specimen "
          f"reference gives {a:.2f}\\% correct. A separate clean specimen generated with a second "
          f"roughness field gives {b:.2f}\\%. Both tests spend twice the dose in the table. "
          "The next comparison holds total dose fixed.")
    body=[]
    def rates_for(mode,layout="designed",n=10**9):
        return [challenge("stress"+str(i)+"-"+mode,layout,n)for i in range(1,9)]
    for name,test in [
        ("Matched control","matched"),("Fixed bank, one view","transfer"),
        ("Same specimen","before"),("Beam moved 25 nm","drift-before"),
        ("Independent print","independent")]:
        scores=[rates_for(test,layout)for layout in ("tenths","designed")]
        rng=f"{min(scores[1]):.2f}--{max(scores[1]):.2f}"
        body.append([name]+[f"{sum(v)/8:.2f}"for v in scores]+[rng])
    tab("challenge-table",["Reference","Tenths","Selected","Selected range"],body)
    earlier=rates_for("transfer")
    reuse=rates_for("before")
    first=sum(x>y for x,y in zip(reuse,earlier))
    high=[sum(rates_for(k,n=10**10))/8 for k in ("transfer","before","independent")]
    write("challenge-result",
          f"At the stated dose, using a prior image of the same specimen beats the fixed single-view rule "
          f"with the selected windows in {first} of eight settings. At $10^{{10}}$ total photons the mean "
          f"scores for one view, a same-specimen pair and an independent pair are {high[0]:.2f}\\%, "
          f"{high[1]:.2f}\\% and {high[2]:.2f}\\% respectively.")

    def refined(bank):
        return [sum(fine("stress"+str(i)+"-"+k,bank=bank) for i in range(1,9))/8
                for k in ("transfer","before","independent")]
    a,b=refined("10"),refined("20/3")
    write("refined-check",
          f"Repeat all eight settings on a $20/3$ nm grid at the original $10^9$ photons. "
          f"With the 10 nm library, the same three means are {a[0]:.2f}\\%, {a[1]:.2f}\\% and "
          f"{a[2]:.2f}\\%. Recomputing the library on the finer grid gives {b[0]:.2f}\\%, "
          f"{b[1]:.2f}\\% and {b[2]:.2f}\\%. This tests numerical sensitivity on the same specimens.")


def example():
    one=archive("one")
    shots=", ".join(f"{x:.0f}"for x in one["measured"])
    a,b=one["ranking"][:2]
    gap=one["loss"][b-1]-one["loss"][a-1]
    require(one["actual"]==5 and gap>0,"single reading")
    write("one-example",
          "For a single simulated deletion in the center copy, number the copies from 1 to 9 "
          "across the rows. At $10^9$ photons the selected windows give "
          f"$({shots})$ electrons after rounding. Scoring the unrounded readings puts copy {a} "
          f"first and copy {b} second, with a score difference of {gap:.2f}. The actual copy is 5.")


def render():
    fields()
    edge_plot()
    coating()
    pupil_view()
    modal_table(archive("periodic"))
    sensitivity()
    ppm_mesh(archive("panels"))
    decision_tables()
    alarm_summary()
    ordering_plot(archive('thresholds'))
    example()
    trace_rows()
    material_results()
    sheet_plot()
    spreading()
    wall_plot(archive('sidewall_electrical'),archive('sidewall_light'))
    grade_plot(archive("sidewall_electrical"),archive("sidewall_grade"),archive("sidewall_power"))


POTENTIAL="47d9d0 2a9caa 315982 715075 d3764d ffcc6b"


def trace_rows():
    data=archive("trace")
    def row(what,d):
        line=[what]
        for kind in ("tenths","designed"):
            q=d["summed"][kind]
            r,s=q["pair"]
            line.extend([f"{q['minimum']:.3f}",f"{r}, {s}"])
        return line
    body=[row("Scalar, uniform",data["uniform"]),row("Scalar, Gaussian",data["gaussian"])]
    case=data["beam10"]
    for tag,title in [("signal","Vector, signal"),("background","Add background"),
                      ("decoder","Add variance offset")]:
        body.append(row(title,case[tag]))
    tab("trace-table",["Input",r"Tenths $J$","Copies",r"Selected $J$","Copies"],body)
    def numbers(tag):return [data[tag]["decoder"]["summed"][k]["minimum"]
                             for k in ("tenths","designed")]
    a,b=numbers("beamMid")
    c,d=numbers("beam5")
    write("trace-fine",
          "Repeat the last row at $20/3$ nm and then 5 nm, keeping the windows fixed. "
          f"The two minima in column order are {a:.3f} and {b:.3f}, then {c:.3f} and {d:.3f}. "
          "The score is a measure of template separation, not a probability.")
    fn=rates("ablation")
    body=[]
    for tag,title in [("signal","Photon signal"),("background","Add background"),
                      ("readout","Add read noise")]:
        body.append([title]+[f"{fn(tag,l,readout=r):.2f}" for r in ("summed","pixels")
                             for l in ("tenths","designed")])
    tab("ablation-table",["Stage","Tenths sum","Selected sum","Tenths sites","Selected sites"],body)


def material_results():
    results=rows("conductor")
    def avg(h,f,k,method,m="R2"):
        take=[float(t[m])for t in results if int(t["h"])==h and t["name"]==f and
              t["label"]==k and t["rule"]==method]
        require(len(take)==2,"ITO polarizations")
        return .5*sum(take)
    def both(h,f):
        return [avg(h,f,k,rule)*1.e6 for rule in ("direct","inverse")for k in "AB"]
    data=[]
    for name,f,h in [("Design","ideal",15),("Grow 2 nm","plus",15),("Erode 2 nm","minus",13),
                     ("Round","round",13),("Rough","rough",13)]:
        data.append([name,str(h)]+[f"{v:,.0f}"for v in both(h,f)]+[f"{100*avg(h,f,'A','inverse','absorbed'):.3f}"])
    tab("ito-optics",["Shape","$h$","Direct $A$","Direct $B$","Inverse $A$","Inverse $B$","Loss"],data)
    def shift(h,f,g,old=None):
        return max(abs(x-y) for x,y in zip(both(h,f),both(old or h,g)))
    s=shift(15,"ideal","ideal",13)
    profile=shift(9,"ideal","depth21")
    delta=max(shift(9,"ideal",z)for z in ("height87","height89","oxide1008","oxide1010"))
    ta,tb,ua,ub=both(15,"ideal")
    independent=rows("dissipation")
    require(len(independent)==32,"volume absorption cases")
    def key(v):
        return v["name"],v["h"],v["label"],v["polarization"],v["rule"]
    saved={key(v):v for v in results}
    loss=max(abs(float(saved[key(v)]["absorbed"])-float(v["absorbed"]))for v in independent)
    require(loss<1.e-8,"absorption and integrated loss")
    variants=rows("indices")
    def sub(case,k,r):
        matches=[float(t["R2"])for t in variants if int(t["h"])==13 and t["case"]==case
                 and t["label"]==k and t["rule"]==r]
        require(len(matches)==2,"index substitution")
        return sum(matches)*.5
    varied=max(abs(sub(c,k,r)-avg(13,"ideal",k,r))*1e6
               for c in ("oxide","silicon","both")for k in "AB"for r in ("direct","inverse"))
    write("ito-check",
          f"On the design, the largest change from $h=13$ to $h=15$ is {s:.1f} ppm. "
          f"At $h=15$ the rules differ by {abs(ta-ua):.1f} ppm on $A$ and {abs(tb-ub):.1f} ppm on $B$. "
          f"At $h=9$, changing from 11 to 21 layers moves an entry by at most {profile:.2f} ppm. "
          f"Varying either thickness by 1 nm gives a maximum shift of {delta:.1f} ppm. "
          f"At $h=13$ alternative indices for silicon [23], thermal oxide [32] or both change "
          f"a reading by up to {varied:.1f} ppm.")


def sheet_plot():
    import zlib
    result=archive("sheet")
    fields=archive("voltage")
    def view(key):
        v=fields[key]
        a=np.frombuffer(zlib.decompress(base64.b64decode(v["voltage"])),"<f4").reshape(v["shape"])
        im=np.array(raster(a,POTENTIAL))
        im[a==-1]=list(bytes.fromhex(NIGHT[1:]))
        im[a==-2]=[133,141,158]
        return im
    p=Plate("closing-gap",149)
    p.rect(0,0,502,149,NIGHT,4)
    for j,(kind,name) in enumerate(zip(["ideal_A","ideal_B","plus_B"],
                                        ["A   /   design","B   /   design","B   /   +2 nm"])):
        x=12+j*92
        p.label(x+37,15,name,9.4,"Bold",WHITE,"center")
        im=view(kind)
        p.put(x,22,74,108.6875,Image.fromarray(im))
        if j:
            a=x+120*74/640
            b=22+520*74/640
            for d in [-4.,4.]:
                p.line(a+d,b-4,a+d,b+4,WHITE,.9)
                p.line(a-4,b+d,a+4,b+d,WHITE,.9)
            clip=im[508:532,108:132]
            block=np.repeat(np.repeat(clip,12,0),12,1)
            u=299+101*(j-1)
            p.label(u+44,15,["Corner","Bridge"][j-1],9.4,"Bold",WHITE,"center")
            p.put(u,27,88,88,Image.fromarray(block))
            p.line(u,118,u+88,118,LINE,.5)
    p.line(283,12,283,137,"#446074",.7)
    p.label(393,135,"24 nm each",9.4,"UI",WHITE,"center")
    p.put(51,136,178,5,raster(np.linspace(0,1,256)[None,:],POTENTIAL))
    p.label(43,142,"0",8.6,"UI",MINT,"right")
    p.label(237,142,"1",8.6,"UI",HONEY,"left")
    p.finish()
    values={(x["form"],x["label"]):x["ohms"]for x in result if x["spacing_nm"]==.5}
    body=[]
    for k in "AB":
        a=[values[f,k] for f in ["ideal","minus","plus","round","rough"]]
        body.append(["$"+k+"$"]+["--" if x is None else f"{x:.2f}"for x in a])
    tab("ito-ohms",["Sheet","Design","Erode 2 nm","Grow 2 nm","Round","Rough"],body)


def spreading():
    v=archive("spread")
    a=np.array(v["voltage"])
    x,z=[np.diff(v[k]).astype(int)for k in ("x","z")]
    a=np.repeat(np.repeat(a,z,axis=0),x,axis=1)
    require(a.shape==(88,600),"contact cross section")
    p=Plate("spreading",112)
    p.rect(0,0,502,112,NIGHT,4)
    dx=.751
    left=(502-600*dx)*.5
    p.put(left,26,600*dx,88*dx,raster(a,POTENTIAL))
    for j,t in enumerate((10,570)):
        pad=left+dx*t
        color=[HONEY,MINT][j]
        p.rect(pad,19,dx*20,7,color)
        p.label(pad+10*dx,15,["1","0"][j],9.1,"Bold",color,"center")
    p.label(251,16,"Upper contacts   /   20 nm wide",9.6,"UI",WHITE,"center")
    p.label(251,105,"600 nm across    ·    88 nm deep",9.2,"UI",WHITE,"center")
    p.finish()
    s={(r["form"],r["label"]):r["ohms"]for r in archive("sheet") if r["spacing_nm"]==.5}
    R3={(int(r["level_nm"]),r["form"],r["label"],r["contact"]):float(r["ohms"])for r in rows("volume")}
    body=[]
    shift=[]
    for name,f,k in [("$A$ design","ideal","A"),("$A$ grown","plus","A"),("$B$ grown","plus","B")]:
        q=[s[f,k]]+[R3[2,f,k,c]for c in ("uniform","graded","transfer100")]
        shift.append(abs(R3[1,f,k,"graded"]/q[2]-1.))
        body.append([name]+[f"{x:.2f}"for x in q])
    tab("volume-table",["Mask","Sheet","Uniform","Graded","Graded + interface"],body)
    origin=R3[1,"ideal","A","graded"]
    uniform=archive("uniform")["solution"]["ohms"]
    write("volume-fine",
          f"Refining to 1 nm near the top and edges changes the graded values with ideal contacts "
          f"by up to {100*max(shift):.2f}\\%. For pristine $A$ the same refined grid gives "
          f"${uniform:.2f}\\,\\Omega$ with uniform material and ${origin:.2f}\\,\\Omega$ with grading.")


def wall_plot(transport,light,layout=False):
    dc={}
    waves={}
    for row in transport:
        u,v=row["inputs"],row["results"]
        dc[(u["name"],u["label"],u["dx"],u["nz"],u["layers"])]=v
    for row in light:
        u,v=row["inputs"],row["results"]
        waves[(u["name"],u["label"],u["rule"],u["h"],u["quantum"])]=v
    require(layout or (len(dc)==39 and len(waves)==60),"wall records")
    def get(name,label="B"):
        return dc[name,label,4 if layout else 2,32,16]
    def ppm(name,rule,h=None):
        h=h or (7 if layout else 9)
        return sum(x[1] for x in waves[name,"B",rule,h,.5]["orders"])*5e5
    names=["plain","full","foot","bottom","cap"]
    title=["Vertical","Grown","Wider base","Neck below","Neck above"]
    p=Plate("wall-flow",149)
    p.rect(0,0,502,149,NIGHT,4)
    p.label(14,17,"Depth",8.9,"Bold",WHITE)
    for k in range(3):
        p.label(45,34.+46*k,f"{44*k} nm",8.65,"UI",WHITE,"right")
    for j,name in enumerate(names[2:]):
        row=get(name)
        profile=np.array(row["cut"]).reshape(16,2).sum(1)*100
        require(min(profile)>-1.e-6 and max(profile)<20.,"percent scale")
        x=61+147*j
        p.label(x+61,17,title[j+2],9.7,"Bold",WHITE,"center")
        for k,val in enumerate(profile):
            y=31+k*5.75
            p.rect(x,y,122,4.6,"#213C50")
            if val>1.e-6:p.rect(x,y,122*val/20.,4.6,MINT if k<8 else HONEY)
        p.line(x-5,76.4,x+126,76.4,WHITE,.64)
        for q in range(3):
            xx=x+61*q
            p.line(xx,30,xx,123,"#c1cdce",.34,True)
            p.label(xx,138,str(q*10)+"%",8.7,"UI",WHITE,"center")
    p.finish()
    body=[]
    for i,name in enumerate(names):
        b=get(name)
        def resistance(v):return f"{v:.2f}" if v is not None else "---"
        offsets=[f"${int(v):+}$" if v else "$0$"for v in (b["offsets"][0],b["offsets"][-1])]
        body.append([title[i],*offsets,resistance(get(name,"A")["ohms"]),resistance(b["ohms"]),
                     f"{ppm(name,'direct'):.1f}",f"{ppm(name,'inverse'):.1f}"])
    tab("wall-table",["Profile","Top","Base","$A$","$B$","Direct","Inverse"],body)
    lower=100*(1.-get("foot")["upper"])
    if not layout:
        # Check the comparisons at the exact settings in the table.
        x=get("bottom")["volume_nm3"];y=get("cap")["volume_nm3"]
        require(abs(x-y)<1.e-5 and get("bottom")["upper"]<1.e-8 and
               abs(get("cap")["upper"]-1.)<1.e-6,"neck position")
        require(63.<lower<68.,"lower half")
        differences=[abs(dc[n,"B",2,z,nb]["ohms"]/get(n)["ohms"]-1.) for n in names[2:]
                     for z,nb in [(32,8),(32,32),(64,16)]]
        change=100*max(differences)
    else:change=10.01
    note=(f"For the wider base, {lower:.1f}\\% of the current crosses in the lower half. "
          f"For the three slopes on $B$, halving or doubling the wall step, or doubling the number of "
          f"depth cells at fixed steps, changes the resistance by at most {math.ceil(10*change)/10:.1f}\\%.")
    rev=max(abs(ppm("bottom",rule)-ppm("cap",rule))for rule in ("direct","inverse"))
    spread=min(abs(ppm(name,"direct")-ppm(name,"inverse"))for name in ("bottom","cap"))
    require(spread>rev,"optical comparison")
    note+=(" Reversing the neck shifts this power by at most "
           +str(math.ceil(rev))+" ppm within either rule. Switching rules at the same shape shifts it by at least "
           +str(math.floor(spread))+" ppm for these two rows.")
    write("wall-check",note)


def grade_plot(geometry,controls,loss,layout=False):
    G={}
    for row in geometry+controls:
        u,v=row["inputs"],row["results"]
        if u["label"]!="B" or u["name"]not in ("bottom","cap")or u["layers"]!=16:continue
        key=(u["name"],u["dx"],u["nz"],u.get("grade",.5),u.get("transfer_nm",0))
        require(key not in G,"one entry per profile")
        G[key]=v["ohms"]
    require(layout or len(controls)==46,"contact controls")
    tags=["bottom","cap"]
    steps=[-1/3,0,.1,.2,.3,.4,.5]
    default=4 if layout else 2
    def pair(g,t=0,d=default,z=32):
        return np.array([G[k,d,z,g,t]for k in tags])
    x=lambda k:51.+413*(k+1./3)*1.2
    y=lambda r:135.-(r-160)*1.84
    p=Plate("neck-grade",165)
    p.rect(0,0,502,165,NIGHT,4)
    p.label(14,17,"Resistance in ohms",9.2,"Bold",WHITE)
    p.label(485,153,"r",11.2,"Bold",WHITE,"right")
    for j,(col,txt,x0)in enumerate([(HONEY,"Neck below",295),(MINT,"Neck above",395)]):
        p.line(x0,14,x0+22,14,col,1.5,bool(j))
        if not j:p.dot(x0+11,14,3,col)
        else:p.rect(x0+8,11,6,6,col)
        p.label(x0+29,17,txt,9.1,"Bold",WHITE)
    for value in range(160,211,10):
        pos=y(value)
        p.label(33,pos+2.8,str(value),8.6,"UI",WHITE,"right")
        p.line(40,pos,477,pos,"#34505f",.55)
    for g in steps:
        p.label(x(g),153,"2/3" if g<0 else f"{1+g:.1f}",9.25,"UI",WHITE,"center")
        p.line(x(g),40,x(g),137,"#869ea9"if g==0 else "#415d6a",.58,g==0)
    p.label(x(0),34,"Uniform",8.5,"Bold",WHITE,"center")
    for i,c in enumerate((HONEY,MINT)):
        pts=[(x(g),y(pair(g)[i]))for g in steps]
        require(all(40<b<135 for a,b in pts),"profile plot range")
        for (a,b),(u,v) in zip(pts,pts[1:]):
            p.line(a,b,u,v,c,1.45,bool(i))
        for a,b in pts:
            p.dot(a,b,3.8,NIGHT)
            if not i:p.dot(a,b,2.8,c)
            else:p.rect(a-2.65,b-2.65,5.3,5.3,c)
    p.finish()
    body=[]
    for g,s in zip([-1/3,0,.5],["$2/3$","$1$","$3/2$"]):
        body.append([s]+[f"{r:.2f}"for t in [0,100]for r in pair(g,t)])
    tab("grade-table",["$r$","Lower","Upper","Lower + interface","Upper + interface"],body)
    gap=lambda g,t=0,d=default,z=32:np.diff(pair(g,t,d,z))[0]
    if not layout:
        checks=[(2,32),(4,32),(2,64)]
        require(all(gap(0,t,d,z)<0 and gap(.5,t,d,z)>0 for d,z in checks for t in (0,100)),
                "uniform and graded ranking")
        require(all(gap(.1,0,d,32)>0 for d in (4,2)),"change of sign")
        dz=max(abs(pair(g,t,2,64)/pair(g,t)-1).max() for t in [0,100]for g in (-1/3,0,.5))
    else:dz=.013
    def fraction(name):
        ref,=[row["results"]for row in loss if row["inputs"]["grade"]==0
              and row["inputs"]["name"]==name and row["inputs"]["dx"]==default]
        require(abs(ref["ohms"]-pair(0)[tags.index(name)])<1.e-5,"same solution")
        above=sum(sum(q)for q in ref["depth_fraction"][:16])
        return (above if name=="cap"else 1.-above)*100
    import sys
    if not layout:
        sys.path.insert(0,str(ROOT/"tests"))
        from wafer_wall_study import records
        values=records()
        require(len(values)==7 and all(row[2]<0<row[5]for row in values),"paired ordering")
        fine=values[-1]
        last=-fine[2],fine[5]
    else:last=-gap(0),gap(.5)
    note=(f"Moving the neck up saves {-gap(0):.2f}~$\\Omega$ at $r=1$ but costs {gap(.5):.2f}~$\\Omega$ "
          "at $r=1.5$. With ideal contacts the order has reversed by $r=1.1$ on the 4 and 2 nm grids. "
          "The interface preserves the two rankings. Doubling the depth cells changes the tabulated "
          f"values by less than {math.floor(dz*10000+1)/100:.2f}\\%.\n\n"
          "With ideal contacts the reversal persists across all seven grid and wall tests in the wafer notes. "
          "At 32 bands with unrounded offsets, 64 depth cells and a 1 nm lateral limit, "
          f"the saving is {last[0]:.2f}~$\\Omega$ and the extra cost {last[1]:.2f}~$\\Omega$.\n\n"
          "Sum current squared times resistance over each half of the film. "
          f"With uniform material and ideal contacts, the lower neck puts {fraction('bottom'):.1f}\\% "
          f"of the loss in the lower half and the upper neck {fraction('cap'):.1f}\\% in the upper half. "
          "Better conductivity near the neck can outweigh the longer route from the top pads.")
    write("grade-check",note)


def alarm_summary():
    panel=archive("intact")["tests"]
    require(len(panel)==200,"intact trials")
    def rate(tag,mode,metric):
        t=panel[f"10|{tag}|{mode}|10|designed"]
        m=t["matrix"]
        count=[sum(m[0][1:]),sum(r[0]for r in m[1:]),
               sum(m[i][i]for i in range(1,10))][metric]
        require(count==t[["false","miss","correct"][metric]] and sum(m[0])==73728
                and sum(sum(r) for r in m[1:])==73728,"intact and changed counts")
        return 100*count/73728
    def pair(metric,control=False):
        def value(mode):
            if control:return rate("nominal",mode,metric)
            return sum(rate(f"stress{j}",mode,metric) for j in range(1,9))/8
        return [value(k) for k in ("transfer","before")]
    singles=[rate(f"stress{j}","transfer",0) for j in range(1,9)]
    require(singles.count(100.)==1 and singles.count(0.)==4,"extreme alarm rates")
    describe_alarms(pair(0,True),pair(0),pair(1),pair(2),singles.count(0.),singles.index(100.)+1)


def describe_alarms(c,f,m,r,empty,full):
    write("intact",
          "Report a location only if its score beats the intact score by a calibrated margin. "
          "Target 1\\% false alarms on 65,536 nominal intact trials per rule. Use the selected "
          "windows, 10 nm mesh and $10^9$ photons. Compare one view and a same-panel pair, respectively. "
          f"Fresh nominal trials give {c[0]:.2f}\\% and {c[1]:.2f}\\% false alarms. The eight new settings "
          f"average {f[0]:.2f}\\% and {f[1]:.2f}\\%. One view flags all 73,728 intact trials in setting {full} "
          f"and none in {empty} settings. Among deletions the two rules miss {m[0]:.2f}\\% and {m[1]:.2f}\\%, "
          f"locate {r[0]:.2f}\\% and {r[1]:.2f}\\% correctly and give a wrong position otherwise.")


def ordering_plot(src):
    data=src["tests"]
    def series(mode,mesh="10",layout="designed"):
        return [data["|".join([mesh,"stress"+str(i),mode,mesh,layout])] for i in range(1,9)]
    def means(rows):
        def twice(r):return 2*r["wins"]+r["ties"]
        n=2*73728**2*8
        return [100*sum(twice(r) for r in rows)/n,
                100*sum(twice(x) for r in rows for x in r["other"].values())/(7*n)]
    one=series("transfer")
    two=series("before")
    p=Plate("ranking-scores",211)
    p.rect(0,0,502,211,NIGHT,4)
    p.label(13,17,"Maximum gain",10.3,"Bold",WHITE)
    for x,color,k,label in [(211,MINT,0,"Intact"),(286,HONEY,1,"Deletion"),(374,WHITE,2,"1% target cutoff")]:
        if k==2:p.line(x,14,x+16,14,color,1.2,True)
        else:
            p.line(x,14,x+16,14,color,1.6)
            if k:p.rect(x+5,11,6,6,color)
            else:p.dot(x+8,14,3,color)
        p.label(x+22,17,label,9,"Bold",WHITE)
    for col,(title,rows,rule,lo,hi,ticks) in enumerate([
            ("One exposure",one,"single",-83,103,range(-80,101,20)),
            ("Two exposures of the same panel",two,"pair",-4.5,10.5,range(-4,11,2))]):
        start=30+248*col
        X=lambda v:start+208*(v-lo)/(hi-lo)
        p.label(start,37,title,10.3,"Bold",WHITE)
        for v in ticks:
            p.label(X(v),199,str(v).replace("-","−"),8.3,"UI",WHITE,"center")
            p.line(X(v),45,X(v),185,"#365263",.5)
        cut=src["calibration"][f"10|{rule}|designed"]["10"]["threshold"]
        p.line(X(cut),45,X(cut),185,WHITE,1.05,True)
        for j,d in enumerate(rows):
            cy=54+j*17.3
            p.label(start-13,cy+3,j+1,9,"Bold",WHITE,"center")
            for row,k,color in [(0,"intact",MINT),(1,"deleted",HONEY)]:
                y=cy-3.05+6.1*row
                a,b,c=d[k][1:4]
                require(lo<=a<=b<=c<=hi,"score range")
                p.line(X(a),y,X(c),y,color,1.75)
                for value in [a,c]:p.line(X(value),y-1.8,X(value),y+1.8,color,.95)
                if row:p.rect(X(b)-2.25,y-2.25,4.5,4.5,color)
                else:p.dot(X(b),y,2.4,color)
    p.finish()

    cut=src["calibration"]["10|single|designed"]["10"]["threshold"]
    floor=one[2]["intact"][0]
    below=[j for j in range(8) if one[j]["deleted"][-1]<floor]
    require(below==[0,3,4,5],"disjoint ranges")
    top=max(one[j]["deleted"][-1] for j in below)
    require(all(one[j]["other"]["stress3"]["wins"]==one[j]["other"]["stress3"]["ties"]==0
                for j in below),"separated scores")
    write("score-range",
          f"The cutoff for one view is {cut:.2f}. In setting 3 the lowest score from an intact panel "
          f"is {floor:.2f}. In settings 1, 4, 5 and 6 the highest score from a deletion is {top:.2f}. "
          "Any common cutoff that catches even one of those deletions also flags all 73,728 "
          "intact trials in setting 3.")
    body=[]
    for mesh,grid in [("10","10"),("20/3","$20/3$")]:
        for name,layout in [("Search","designed"),(r"With $36^\circ$ pair","tenths")]:
            rates=[]
            for mode in ["transfer","before"]:
                rates+=means(series(mode,mesh,layout))
            body.append([grid,name]+[f"{x:.2f}" for x in rates])
    tab("order-table",["nm","Six windows","One, same","One, different","Pair, same","Pair, different"],body)
