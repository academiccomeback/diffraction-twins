"""Cross-check geometry, integrated current, convergence and the optical modes.

The core checks use only the standard library. With --numerical, compare
independent operator constructions and test the finite-volume stencil on
a stepped three-dimensional body using a direct circuit in SI units.
"""
import argparse
import itertools
import json
from math import isclose,isfinite
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"src"))
DATA=ROOT/"results/wafer"
from masks import require,EXAMPLES

profiles={"plain":(0,0),"full":(2,2),"foot":(0,2),"bottom":(-2,2),"cap":(2,-2)}
labels="AB"


def area(label,bias):
    """Count interiors, boundary strips and vertex squares independently."""
    a=EXAMPLES["plane"][1+labels.index(label)]
    filled={(i%6,i//6)for i,c in enumerate(a)if c=="#"}
    keep=all if bias<0 else any
    # At each grid line at least one neighbor has to be present under
    # dilation. Under erosion, all incident cells have to be present.
    def chosen(x,y,corner):
        return keep((x+i,y+j)in filled for i,j in corner)
    sides=sum(chosen(x,y,which)
              for x in range(7) for y in range(10)
              for which in [[(0,0),(-1,0)],[(0,0),(0,-1)]])
    vertices=sum(chosen(x,y,[(0,0),(-1,0),(0,-1),(-1,-1)])
                 for x in range(7)for y in range(10))
    d=abs(bias)*2
    return len(filled)*(100-d)**2+sides*d*(100-d)+vertices*d*d


def extract(base,task):
    return json.loads((base/f"sidewall_{task}.json").read_text("ascii"))


def geometry(row):
    p=row["inputs"]
    r=row["results"]
    n,q=p["layers"],p["quantum"]
    a,b=profiles[p["name"]]
    value=[a+(b-a)*(2*j+1)/(2*n) for j in range(n)]
    if q:value=[q*round(v/q)for v in value]
    require(value==r["offsets"],"wall samples")
    return value


def electrical(root=DATA):
    previous=extract(DATA,"electrical")
    actual=extract(root,"electrical")if root!=DATA else previous
    rows={}
    for row,base in zip(actual,previous,strict=True):
        require(base["inputs"]==row["inputs"],"same transport settings")
        p,r=row["inputs"],row["results"]
        name,label,dx,nz,n,q=[p[k]for k in ("name","label","dx","nz","layers","quantum")]
        key=name,label,dx,nz,n,q
        require(key not in rows and nz%n==0,"unique stepped current test")
        rows[key]=r
        b=geometry(row)
        v=sum(area(label,g)for g in b)*88/n
        require(abs(r["volume_nm3"]-v)<1.e-6,"wall volume")
        if label=="B"and name=="plain":
            require(r["ohms"]is None and r["cells"]==0 and r["components"]==11,"open as drawn")
            continue
        active=4800 if name=="plain" else 10800 if label=="A" else 6000
        require(abs(r["active_area"]-active)<1.e-6 and r["cells"]>0,"contacted material")
        y=r["cut"]
        require(len(y)==nz and abs(sum(y)-1.)<1.e-6 and
                abs(sum(y[:nz//2])-r["upper"])<1.e-9,"cut current and terminals")
        require(0<r["ohms"]<1000 and 0<r["vertical"]<1 and
                0<=r["residual"]<1.e-7 and 0<=r["balance"]<1.e-6,"sensitivity accuracy")
        if label=="B":
            for j,flux in enumerate(y):
                if b[j*n//nz]<=0:
                    require(flux==0.,"no conducting face across this cut in B")
            if name=="bottom":require(abs(r["upper"])<1.e-8,"buried bridge")
            if name=="cap":require(abs(1.-r["upper"])<1.e-6,"upper bridge")
        ref=base["results"]
        require(all(isclose(r[k],ref[k],abs_tol=1.e-6,rel_tol=1.e-7)
                    for k in ["ohms","upper","vertical"]),"fresh solution")
        require(max(abs(u-t)for u,t in zip(y,ref["cut"],strict=True))<1.e-6,"cut profile")
    expected={(name,label,dx,z,16,.5)for name in profiles for label in labels
              for dx,z in [(8,16),(4,32),(2,32)]}
    extra=[(32,8,1.),(32,32,.25),(64,16,.5)]
    expected.update((name,"B",2,z,n,q)for name in ("foot","bottom","cap")for z,n,q in extra)
    require(set(rows)==expected,"coverage of sidewall transport")
    for name in ("foot","bottom","cap"):
        r=rows[name,"B",2,32,16,.5]
        changed=[rows[name,"B",2,z,n,q]for z,n,q in extra]
        print("B",name,"ohms",round(r["ohms"],4),"upper",round(r["upper"],6),
              "wall steps and z refinement",*[round(x["ohms"],4)for x in changed])
    return rows


def grading(original,root=DATA):
    previous=extract(DATA,"grade")
    actual=extract(root,"grade")if root!=DATA else previous
    rows={}
    for row,old in zip(actual,previous,strict=True):
        u,r=row["inputs"],row["results"]
        v=old["results"]
        require(u==old["inputs"],"fixed profile control")
        require(u["layers"]==16 and u["quantum"]==.5 and u["label"]=="B","B and 16 bands")
        name,dx,nz,g,t=[u[k]for k in ("name","dx","nz","grade","transfer_nm")]
        k=(name,dx,nz,g,t)
        require(k not in rows,"unique profile cases")
        rows[k]=r
        base=original[name,"B",dx,nz,16,.5]
        for col in ("cells","components","offsets","volume_nm3","active_area"):
            require(r[col]==base[col],"geometry and contacts fixed")
        geometry(row)
        y=r["cut"]
        above=1. if name=="cap" else 0.
        require(len(y)==nz and abs(sum(y)-1.)<1.e-6 and abs(sum(y[:nz//2])-above)<1.e-6 and
                abs(above-r["upper"])<1.e-6,"charge through neck")
        require(all(abs(q)<1.e-9 for h,q in enumerate(y) if r["offsets"][h*16//nz]<=0),
                "no crossing in a gap")
        require(0<r["ohms"]<2000 and 0<r["vertical"]<1 and
                0<=r["residual"]<1.e-7 and 0<=r["balance"]<1.e-6,"control convergence")
        for col in ["ohms","upper","vertical"]+(["interface"] if t else []):
            require(isclose(r[col],v[col],abs_tol=1.e-6,rel_tol=1.e-7),"repeated profile")
        require(max(abs(a-b)for a,b in zip(y,v["cut"],strict=True))<1.e-6,"repeated cut")
        if t:
            require(0<r["interface"]<r["vertical"],"interface power")
        else:require("interface" not in r,"ideal interface")
    expected={(m,d,z,g,t)for m in ("bottom","cap")for d,z in ((4,32),(2,32),(2,64))
              for t in [0,100]for g in [-1/3,0,.1,.2,.3,.4,.5]
              if not (t==0 and g==.5) and (g in [-1/3,0,.5]or (t==0 and z==32))}
    require(set(rows)==expected and len(rows)==46,"control coverage")
    for (m,d,z,g,t),r in rows.items():
        if t:
            ideal=(original[m,"B",d,z,16,.5]if g==.5 else rows[m,d,z,g,0])
            # In B three pads at the source and two at the drain, or the
            # reverse. Each pad covers 1200 nm^2 on the spanning component.
            floor=(1./3+1./2)*(2.3e-6/88.e-9)*t*t/1200.
            require(r["ohms"]>=ideal["ohms"]+floor-1.e-6,"series lower bound")
            require(r["ohms"]*r["interface"]>=floor-1.e-6,"interface lower bound")
    return rows


def power(original,grade,root=DATA):
    previous=extract(DATA,"power")
    actual=extract(root,"power")if root!=DATA else previous
    found=set()
    for row,reference in zip(actual,previous,strict=True):
        p,r=row["inputs"],row["results"]
        require(p==reference["inputs"] and p["measure"]is True,"same energy settings")
        require((p["label"],p["nz"],p["layers"],p["quantum"])==("B",32,16,.5),"energy cells")
        m,d,g=p["name"],p["dx"],p["grade"]
        require((m,d,g)not in found,"unique energy solves")
        found.add((m,d,g))
        ref=original[m,"B",d,32,16,.5] if g else grade[m,d,32,g,0]
        for col in ("ohms","vertical","upper","volume_nm3","active_area"):
            require(isclose(r[col],ref[col],rel_tol=1.e-7,abs_tol=1.e-6),"energy check geometry")
        require(r["residual"]<1.e-7 and r["balance"]<1.e-6 and
                max(abs(a-b) for a,b in zip(r["cut"],ref["cut"],strict=True))<1.e-6,"energy current")
        a=r["depth_fraction"]
        require(len(a)==32 and all(len(t)==3 and min(t)>=0 for t in a),"energy profile")
        require(abs(sum(map(sum,a))-1.)<1.e-7 and
                abs(sum(q[0]for q in a)-r["vertical"])<1.e-8,"integrated energy")
        f=reference["results"]["depth_fraction"]
        require(max(abs(c-e) for u,v in zip(a,f,strict=True)
                    for c,e in zip(u,v,strict=True))<1.e-7,"power by cell")
    require(found==set(itertools.product(["bottom","cap"],[2,4],[0.,.5])),"energy coverage")
    print("Power by axis and depth matches all",len(found),"sets of terminal readings.")


def optical(root=DATA):
    previous=extract(DATA,"light")
    actual=extract(root,"light")if root!=DATA else previous
    rows={}
    for row,base in zip(actual,previous,strict=True):
        require(row["inputs"]==base["inputs"],"same optical settings")
        p=row["inputs"]
        name,label,rule,h,n,q=[p[k]for k in ("name","label","rule","h","layers","quantum")]
        key=name,label,rule,h,q
        require(key not in rows and n==16,"unique sidewall optics")
        b=geometry(row)
        rows[key]=row["results"]
        values=rows[key]["orders"]
        require(len(b)==16 and len(values)==2,"both polarizations")
        for z,w in zip(values,base["results"]["orders"],strict=True):
            require(len(z)==12 and all(isfinite(v)and 0.<v<1. for v in z),"positive powers")
            require(abs(sum(z[:9])-z[9])<1.e-8 and abs(sum(z[9:])-1.)<1.e-10,"order sum")
            require(max(abs(i-j)for i,j in zip(z,w,strict=True))<1.e-8,"repeated optical test")
        if q:
            mesh=extract_match(name,label)
            require(b==mesh,"same lateral shape at every depth")
    expected={(m,l,r,h,q)for l in labels for r in ("direct","inverse")
              for m in profiles for h,q in ((7,.5),(9,.5),(11,.5),(9,0.))
              if not (h==11 and m not in ("plain","foot"))
              and (q or m in ("foot","bottom","cap"))}
    require(set(rows)==expected,"coverage of sidewall calculations")
    return rows


def extract_match(name,label):
    return next(row["results"]["offsets"]for row in extract(DATA,"electrical")
                if row["inputs"]["name"]==name and row["inputs"]["label"]==label and
                row["inputs"]["layers"]==16)


def records(root=DATA):
    a=electrical(root)
    grade=grading(a,root)
    power(a,grade,root)
    b=optical(root)
    print(len(grade),"gradient controls,",len(a),"sidewall transport records and",2*len(b),"optical input polarizations verified.")

def circuit(grade=.5,transfer=0.):
    import numpy as np
    import wafer_sidewalls as w
    # Two separated columns, joined only in the four lower planes. The
    # design is deliberately asymmetric in all three coordinates.
    nz=7
    dx=np.array([1.3,3.4,5.2,9.6,3.8])
    dy=np.array([11.4,4.3,19.8])
    pad=np.zeros((3,5),int)
    pad[:,0]=1
    pad[1:,-1]=-1
    live=np.ones((nz,3,5),bool)
    live[:3,:,2]=False
    live[3:,1,2]=False
    live[3:,2,1]=False
    ids=np.full_like(live,-1,dtype=np.int32)
    ids[live]=np.arange(live.sum())
    m,rhs,_,_,_,_,_,c=w.system(dict(ids=ids,dx=dx,dy=dy,pad=pad),nz,grade,transfer)
    # In SI units, solve for each cell center and keep the actual surface
    # contact voltage. Assemble each nodal equation from its six neighbors.
    s=(88.e-9/nz,dy*1.e-9,dx*1.e-9)
    raw=[1.+grade*(1.-(k+.5)/nz) for k in range(nz)]
    rho=np.asarray(raw)*np.mean(1./np.asarray(raw))*2.3e-6
    G=np.zeros(m.shape)
    p=np.zeros(len(G))
    for index in map(tuple,np.argwhere(live)):
        i=ids[index]
        z,y,x=index
        d=[s[0],s[1][y],s[2][x]]
        for k,sign in itertools.product(range(3),(-1,1)):
            other=list(index)
            other[k]+=sign
            if not 0<=other[k]<live.shape[k]:continue
            neighbor=tuple(other)
            j=ids[neighbor]
            if j<0:continue
            area=np.prod([d[t]for t in range(3)if t!=k])
            distance=s[k][other[k]]if k else s[0]
            r=(d[k]*rho[z]+distance*rho[other[0]])/(2*area)
            G[i,i]+=1./r
            G[i,j]-=1./r
        if z==0 and pad[y,x]:
            specific=(transfer*1.e-9)**2*2.3e-6/88.e-9
            g=d[1]*d[2]/(.5*d[0]*rho[z]+specific)
            G[i,i]+=g
            p[i]=g if pad[y,x]==1 else 0.
    reference=np.linalg.solve(G,p)
    v=np.linalg.solve(m.toarray(),rhs)+c
    error=float(abs(reference-v).max())
    require(error<1.e-10 and np.max(abs(m.toarray()-G*w.R_SHEET))<1.e-12,
            "SI directly assembled stepped body")
    print("SI stepped circuit",len(G),"active volumes, max voltage difference",error)


def numerical():
    import numpy as np
    import wafer_sidewalls as w
    from wafer_contact import mask
    from wafer_conductor import solve,Model
    from wafer_volume import grid,solve as extruded
    from wafer_rcwa import epsilon_matrix
    circuit()
    circuit(-1/3,100.)
    circuit(0.,2.7)
    # Compare the independent prismatic and arbitrary 3D solvers on the
    # same fitted lateral geometry. Use uniform 2 nm subdivisions and just
    # two vertical cells to keep this independent control lightweight.
    for label,name,form in [("A","plain","ideal"),("A","full","plus"),("B","full","plus")]:
        m=mask(label,form)
        uniform=extruded(*grid(m,w.terminals(),2),2,88.,.5,0.)
        stepped=w.current(name,label,2,2,1,.5,measure=True)
        require(abs(uniform["ohms"]/stepped["ohms"]-1.)<1.e-7,"prismatic equivalence")
        require(abs(uniform["vertical"]-stepped["vertical"])<1.e-7,"vertical dissipation")
        zones=stepped["depth_fraction"]
        require(abs(sum(map(sum,zones))-1.)<1.e-9 and
                abs(sum(z[0] for z in zones)-uniform["vertical"])<1.e-7,
                "independent power by axis")
        for rule in w.RULES:
            optical=w.light(name,label,rule,3,4,.5)
            analytic=np.asarray(optical["orders"])
            direct=solve(m,Model(layers=4),3,rule)
            require(np.max(abs(analytic-direct))<1.e-10,"constant section optical agreement")
    # Check all unique half-nm footprints independently against counted
    # areas and the DC term of the optical Fourier operator.
    for label in labels:
        g=w.material(label,w.offsets("bottom",16,.5),12,16)
        pattern=w.coupons()[0 if label=="A"else 109]
        for k,b in enumerate(w.offsets("bottom",16,.5)):
            m=g["fill"][k]
            a=(g["dx"]*g["dy"][:,None])[m].sum()
            dc=epsilon_matrix(pattern,np.array([[0,0]]),2,2.,b)
            require(abs(a-area(label,b))<1.e-6,"stepped horizontal area")
            require(abs((dc[0,0]-1.)*480000.-a)<1.e-6,"harmonic area")
    print("Three constant-width conductors and all half-nanometer sections agree.")


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--numerical",action="store_true")
    p.add_argument("--controls-only",action="store_true")
    p.add_argument("--compare",type=Path,default=DATA)
    opt=p.parse_args()
    if not opt.controls_only:records(opt.compare)
    if opt.controls_only or opt.numerical:numerical()
