"""Package a single-file, offline laboratory. No server required."""
from pathlib import Path
import argparse,csv,json
from masks import EXAMPLES,repeated,require
root=Path(__file__).resolve().parent.parent
ui=root/"ui"
out=root/"results"


def csv_rows(name):
    with (out/name).open(encoding="utf-8") as f:
        return list(csv.DictReader(f))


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
    data={"lab":lab,"detectors":detectors,"atlas":[{k:i[k] for k in fields} for i in atlas],
          "flows":[[r["design"],int(r["mesh"]),float(r["epsilon"]),float(r["GA"]),float(r["GB"])]
                   for r in csv_rows("conductance.csv")],
          "bounds":[[r["design"],int(r["epsilon_den"]),int(r["mesh"]),float(r["lower"]),float(r["upper"])]
                    for r in csv_rows("enclosures.csv")]}
    page=(ui/"index.html").read_text("utf-8")
    for k,f in (("CSS","style.css"),("ENGINE","engine.js"),("APP","app.js"),("RECOVERY","recover.js"),("FIND","find.js"),("PAGES","pages.js")):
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
