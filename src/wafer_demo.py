"""Small deterministic extracts for the offline field and camera atlas."""
import base64
import csv
from pathlib import Path
import json

from masks import require

DIR=Path(__file__).resolve().parents[1]/"results/wafer"
FOCUSED=("beam","move","rough","moved","other","trial")
CAMERA_CASES=["plane","flat","camera-transfer-absolute","camera-transfer-paired",
              "rough-independent","other-independent"]
for mode in FOCUSED:
    CAMERA_CASES.extend([mode,mode+"-area",mode+"-before"])
    if mode!="beam":
        CAMERA_CASES.extend([mode+"-absolute",mode+"-paired"])
MATERIALS=[("s",1.46),("n",2.)]


def rows(name):
    with (DIR/name).open(encoding="ascii",newline="") as f:
        return list(csv.DictReader(f))


def ppm(arrays):
    require(len(arrays)==2,"two incident polarizations")
    return [round((a+b)*500000,5) for a,b in zip(*arrays)]


def pupil():
    """Display four angular samples per sensor pixel before the physical stop."""
    import struct
    source=(DIR/"pupil.bin").read_bytes()
    require(len(source)==730*730*4,"angular samples")
    sensor=bytearray()
    values=[v for v, in struct.iter_unpack("<f",source)]
    for row in range(0,730,2):
        for col in range(0,730,2):
            j=row*730+col
            value=(values[j]+values[j+1]+values[j+730]+values[j+731])*.25
            sensor.extend(struct.pack("<f",value*(632.8/144000)**2))
    ctrl=json.loads((DIR/"controls.json").read_text(encoding="utf8"))
    return {"light":base64.b64encode(sensor).decode("ascii"),
            "peak":ctrl["central"]["coherent_fraction"],"fraction":ctrl["fractions"]}


def print_crops():
    records=json.loads((DIR/"edges.json").read_text(encoding="utf8"))
    return {key:value["data"] for key,value in records.items()}


def challenges():
    points=json.loads((DIR/"challenge.json").read_text(encoding="utf8"))
    settings=[points["stress"+str(i)+"_cleanA"]["setting"]for i in range(1,9)]
    scores={}
    for row in rows("challenge.csv"):
        key="/".join(row[k]for k in ("test","incident_total","readout","layout"))
        a=json.loads(row["confusion"])
        require(len(a)==9 and all(len(b)==9 and sum(b)==8192 for b in a),"nine-way test")
        require(key not in scores and int(row["total"])==73728,"unique transfer test")
        scores[key]=sum(v[i]for i,v in enumerate(a))
        require(scores[key]==int(row["correct"]),"transfer accuracy")
    require(len(scores)==704,"transfer rows")
    refined={}
    for r in rows("refine.csv"):
        k="/".join(r[x]for x in ("test","incident_total","readout","layout","library"))
        a=json.loads(r["confusion"])
        require(len(a)==9 and all(len(b)==9 and sum(b)==8192 for b in a),"refinement matrix")
        require(k not in refined and int(r["total"])==73728,"unique refined test")
        refined[k]=sum(v[i]for i,v in enumerate(a))
        require(refined[k]==int(r["correct"]),"refinement accuracy")
    require(len(refined)==1248,"refined transfers")
    return dict(challenge=scores,refined=refined,settings=settings,prints=print_crops())


def pack_potential(record):
    """Byte 0 is a gap and 1 is floating ITO. The other 254 levels
    display the solved potentials, with no filtering across an edge.
    """
    import zlib
    import sys
    import array
    v=array.array("f")
    v.frombytes(zlib.decompress(base64.b64decode(record["voltage"],validate=True)))
    if sys.byteorder=="big":v.byteswap()
    require(record["shape"]==[940,640] and len(v)==601600,"voltage map")
    cells=(0 if x==-1. else 1 if x==-2. else 2+round(x*253)for x in v)
    return encode_map(cells)


def encode_map(cells):
    from itertools import groupby
    out=bytearray()
    for level,g in groupby(cells):
        n=sum(1 for _ in g)
        while n>255:
            out.extend([255,level])
            n-=255
        out.extend([n,level])
    return base64.b64encode(out).decode("ascii")


def pack_plane(raw,name):
    """Reduce 16-bit potentials to the display palette. Preserve both sentinels."""
    from array import array
    import base64
    import zlib
    import sys
    a=array("H")
    a.frombytes(zlib.decompress(base64.b64decode(raw,validate=True)))
    if sys.byteorder=="big":a.byteswap()
    require(a.itemsize==2 and len(a)==(88 if name=="xz" else 940)*640,"voltage plane")
    table=bytes([0,1]+[2+round(253*i/65533) for i in range(65534)])
    return encode_map(table[z]for z in a)


def volume_sections():
    samples=json.loads((DIR/"planes.json").read_text("ascii"))
    require(len(samples)==15,"volume planes")
    return {k:dict(depth=row["depth_nm"],
                   **{name:pack_plane(row[name],name) for name in ("top","middle","base","xz")})
            for k,row in samples.items()}


def sheets():
    samples=json.loads((DIR/"voltage.json").read_text(encoding="ascii"))
    data=json.loads((DIR/"sheet.json").read_text(encoding="ascii"))
    bits={name:pack_potential(v)for name,v in samples.items()}
    values={r["form"]+"_"+r["label"]:r["ohms"]for r in data if r["spacing_nm"]==.5}
    band=[]
    tests=rows("contacts.csv")
    for bias in (-2,0,2):
        group=[r for r in tests if int(r["seed"])!=1729 and int(r["bias"])==bias]
        require(len(group)==64,"edge fields")
        band.append([sum(int(r["spanning_"+s])>0 for r in group)for s in "AB"])
    return dict(sheets=values,voltage=bits,paths=band)


def conductor():
    top={}
    sections=volume_sections()
    for r in rows("volume.csv"):
        if r["level_nm"] not in ("1","2"):continue
        s=r["form"]+"_"+r["label"]+"_"+("fine" if r["level_nm"]=="1"else r["contact"])
        top[s]=[float(r[k])for k in ("ohms","horizontal","vertical","contacts")]
    require(len(top)==15,"top contact sets")
    optical={}
    for r in rows("conductor.csv"):
        if r["name"]!=r["form"]:continue
        key="_".join(r[k]for k in ("form","label","h","rule"))
        a=optical.setdefault(key,[0.,0.])
        a[0]+=float(r["R2"])*500000.
        a[1]+=float(r["absorbed"])*50.
    require(len(optical)==88,"periodic graded film")
    return {**sheets(),"volume":top,"optical":optical,"sections":sections}


def replay():
    example=json.loads((DIR/"one.json").read_text("ascii"))
    trace=json.loads((DIR/"trace.json").read_text("ascii"))
    sparse={}
    for r in rows("ablation.csv"):
        k="/".join(r[x]for x in ("test","readout","layout"))
        require(int(r["total"])==73728,"paired draw count")
        sparse[k]=int(r["correct"])
    require(len(sparse)==24,"three stages of the same draws")
    return dict(shot=example,noise=sparse,photons=trace["beam10"]["signal"]["means"])


def gradient_set(plan,values,dx=2):
    # Polarity of the effect is more informative than a perturbation on a
    # single specimen. Keep the paired devices together at each setting.
    material={}
    for row in list(plan)+list(values):
        p,r=row["inputs"],row["results"]
        if (p["dx"],p["nz"],p["layers"],p["label"])!=(dx,32,16,"B"):continue
        if p["name"]not in ("bottom","cap"):continue
        k=(p["name"],p.get("grade",.5),p.get("transfer_nm",0))
        require(k not in material,"paired depth responses")
        material[k]=r
    pairs=[]
    for g in [-1/3,0,.1,.2,.3,.4,.5]:
        for length in [0,100]:
            if length and g not in [-1/3,0,.5]:continue
            lo,hi=[material[key,g,length]for key in ("bottom","cap")]
            require(abs(lo["volume_nm3"]-hi["volume_nm3"])<1.e-5,"volume preservation")
            pairs.append(["2/3" if g<0 else f"{1+g:.1f}",length,
                          lo["ohms"],hi["ohms"],lo.get("interface"),hi.get("interface")])
    require(len(pairs)==10,"electrical sensitivity")
    return pairs


def grades():
    read=lambda name:json.loads((DIR/("sidewall_"+name+".json")).read_text("ascii"))
    return gradient_set(read("electrical"),read("grade"))


def sidewalls():
    body={}
    read=lambda name:json.loads((DIR/("sidewall_"+name+".json")).read_text("ascii"))
    rows=read("electrical")
    for r in rows:
        p,v=r["inputs"],r["results"]
        if p["dx"]!=2 or p["nz"]!=32 or p["layers"]!=16:continue
        k=p["name"]
        lab=p["label"]
        d=body.setdefault(k,dict(offsets=v["offsets"],electrical={},light={},variants=[]))
        require(d["offsets"]==v["offsets"],"same wall")
        d["electrical"][lab]=dict(ohms=v["ohms"],profile=v.get("cut"))
    for r in rows:
        p,v=r["inputs"],r["results"]
        if p["label"]!="B":continue
        n=p["name"]
        body[n]["variants"].append([p[k]for k in ("dx","nz","quantum")]+[v["ohms"],v.get("upper")])
    for r in read("light"):
        p,v=r["inputs"],r["results"]
        if p["quantum"]==0.:continue
        d=body[p["name"]]
        require(d["offsets"]==v["offsets"],"same geometry for both solvers")
        key=p["label"]+"_"+str(p["h"])+"_"+p["rule"]
        d["light"][key]=sum(x[1]for x in v["orders"])*5.e5
    require(len(body)==5 and sum(len(x["light"])for x in body.values())==48,"wall optics")
    require(all(len(x["offsets"])==16 and len(x["electrical"])==2 for x in body.values()),"wall geometry")
    return body


def wafer():
    periodic=json.loads((DIR/"periodic.json").read_text("utf8"))
    wave=[]
    for material,_ in MATERIALS:
        for dx in [10.,20/3,5.,4.,2.5]:
            row=[material,"yee",round(dx,3)]
            for k in "AB":
                sim=periodic[f"{material}{k}_{dx:.5f}"]
                row.append(ppm([pol[-1]['monitor'] for pol in sim['outputs']]))
            wave.append(row)
    for method,name in [("direct","wafer.csv"),("inverse","wafer_li.csv")]:
        raw=rows(name)
        for material,cond in [('s','silica'),('n','nominal')]:
            for h in [7,9,13,17,19,21]:
                row=[material,method,h]
                for label in ['0','109']:
                    part=[[float(r[f'R{i}']) for i in range(1,9)] for r in raw
                          if int(r['h'])==h and r['condition']==cond and r['label']==label]
                    row.append(ppm(part))
                wave.append(row)
    camera={}
    image=pupil()
    for r in rows("camera.csv"):
        if r["test"] not in CAMERA_CASES:
            continue
        if r["test"].endswith("-area"):
            f=image["fraction"][r["profile"]]
            r["photons"]=str(round(f*int(r["photons"])))
            require(int(r["photons"]) in [10**i for i in range(7,11)],"panel dose")
        key="/".join(r[k] for k in ["test","photons","readout","layout"])
        mat=json.loads(r["confusion"])
        require(int(r["classes"])==9 and all(sum(z)==8192 for z in mat),"copy trial size")
        require(key not in camera,"duplicate camera row")
        camera[key]=mat
    require(len(camera)==len(CAMERA_CASES)*4*2*4,"camera extraction")
    slices=(DIR/"fields.bin").read_bytes()
    require(len(slices)==2*300*300*8,"field slices")
    return {**challenges(),**replay(),**conductor(),"walls":sidewalls(),"grades":grades(),"pupil":image,"camera":camera,"waves":wave,"layers":base64.b64encode(slices).decode("ascii")}
