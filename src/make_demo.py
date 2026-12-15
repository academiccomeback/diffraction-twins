"""Package a single-file, offline laboratory. No server required."""
from pathlib import Path
import argparse,csv,json
from masks import EXAMPLES,repeated,require
from wafer_demo import wafer
root=Path(__file__).resolve().parent.parent
ui=root/"ui"
out=root/"results"


def csv_rows(name):
    with (out/name).open(encoding="utf-8") as f:
        return list(csv.DictReader(f))


def inspection():
    """Exact scalar inputs rounded for display and polarization-averaged wave results."""
    import math
    import panel
    def result(name):
        return json.loads((out/"coupon"/(name+".json")).read_text("utf-8"))
    single=result("positions")
    panel_table,receipt=panel.table()
    rows=result("panel")
    require(receipt==rows["tilt"],"finite array")
    motif=[[int(z)/int(single["oblique_denominator"])]
           +[a+b*math.sqrt(3) for a,b in powers]
           for z,powers in zip(single["oblique_powers"],single["quadratic_powers"])]
    waves={}
    for d in [79,80,81]:
        inputs=csv_rows(f"coupon/orders_13_{d}.csv")
        require([(int(m["label"]),m["polarization"]) for m in inputs]
                ==[(i,j) for i in range(110) for j in "xy"],"wave library")
        waves[d]=[[(float(l[f"R{j}"])+float(r[f"R{j}"]))/2 for j in range(1,9)]
                  for l,r in zip(inputs[::2],inputs[1::2])]
    scalar=[r for r in result("scalar")["rows"]
            if r["clean_axial_count"] in [10**6,10**7]]
    vector=[r for r in result("vector")["rows"] if r["train_h"]==r["test_h"]==13]
    require((len(motif),len(panel_table),len(scalar),len(rows["rows"]),len(vector))
            ==(109,973,12,12,12),"inspection data")
    return dict(motif=motif,panel=panel_table,reflected=waves,
                panelTrials=rows["rows"],singleTrials=scalar,waveTrials=vector)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--preliminary",action="store_true")
    opt=ap.parse_args()
    tmp=root/"build" if opt.preliminary else out
    report=json.loads((tmp/"summary.json").read_text("utf-8"))
    atlas=json.loads((tmp/"atlas.json").read_text("utf-8"))
    lab=report["examples"]
    dim,a,b=repeated(3,10)
    lab["long"]=dict(shape=dim,on=a,off=b,kappa=3,lam=10)
    detectors=json.loads((out/"measurements.json").read_text("utf-8"))["detectors"]
    fields=("shape","on","off","xy_cost","xz_cost","count","kappa","lam","corners","corner_robust")
    data={"wafer":wafer(),"inspection":inspection(),"lab":lab,"detectors":detectors,"atlas":[{k:i[k] for k in fields} for i in atlas],
          "flows":[[r["design"],int(r["mesh"]),float(r["epsilon"]),float(r["GA"]),float(r["GB"])]
                   for r in csv_rows("conductance.csv")],
          "bounds":[[r["design"],int(r["epsilon_den"]),int(r["mesh"]),float(r["lower"]),float(r["upper"])]
                    for r in csv_rows("enclosures.csv")]}
    page=(ui/"index.html").read_text("utf-8")
    for k,f in (("CSS","style.css"),("ENGINE","engine.js"),("APP","app.js"),("RECOVERY","recover.js"),("FIND","find.js"),("INSPECT","inspect.js"),("SURFACE","wafer.html"),("WAFER","wafer.js"),("LAYERS","wafer.css"),("PAGES","pages.js")):
        token="/*"+k+"*/"
        require(page.count(token)==1,"bad template "+k)
        page=page.replace(token,(ui/f).read_text("utf-8"))
    page=page.replace("/*DATA*/",json.dumps(data,separators=(",",":")).replace("</","<\\/"))
    require("src=\"http" not in page and "fetch(" not in page,"network access")
    folder=root/"output"
    folder.mkdir(exist_ok=True)
    (folder/"experiment.html").write_text(page,encoding="utf-8",newline="\n")
    print(len(page),"characters,",len(atlas),"pairs")


if __name__=="__main__":
    main()
