"""Resolution follow-up with fixed test settings and paired library comparisons."""
from dataclasses import replace
import argparse
from pathlib import Path
import numpy as np

import wafer_challenge as hold
from wafer_camera import NEGATIVE, REPLICATES, camera, frame_pair, Sensor, pixels, save, DATA
from wafer_suite import ROOT, D
from masks import require


def settings():
    for s in hold.settings():
        yield replace(s,dx=5. if s.tag in hold.PLANES else D)


def predictions(source,profile):
    """Smooth or rough 20/3 nm matched-illumination reference for every label."""
    return np.asarray([np.mean([axis["red"]for axis in source[profile+"_"+key]["pixels"]],axis=0)
                       for key in NEGATIVE])


def study(fine,base,coarse,trials=REPLICATES):
    # Keep the primary seeds, criteria, pixel order and frame accounting.
    # The same synthetic image is passed to both transfer libraries.
    for s in settings():
        stress=s.tag in hold.MODES
        field=hold.flatfield(s)
        def powers(key):
            x,y=[np.asarray(r["red"])for r in fine[s.tag+"_"+key]["pixels"]]
            return (s.x_fraction*x+(1-s.x_fraction)*y)*field
        truth=np.array([powers(k)for k in NEGATIVE])
        profile="beam" if stress else s.tag
        libraries=[("10",pixels(coarse,profile,10.)),("20/3",predictions(base,profile))]
        sensor=Sensor(gain_sd=.005 if stress else 0.)
        def cond(kind,source):
            return dict(test=s.tag+"-"+kind,profile=s.tag,mesh=s.dx,library=source,
                        window="offset" if stress else "nominal")
        for total in hold.DOSES:
            yield from camera(truth[1:],truth[1:],total,cond("matched","matched"),trials,sensor)
            for name,ref in libraries:
                yield from camera(truth[1:],ref[1:],total,cond("transfer",name),trials,sensor)
                if stress:
                    for how,blank in [("before",truth[0]),("drift-before",powers("drift")),
                                      ("independent",powers("independent"))]:
                        yield from frame_pair(truth[1:],ref[1:],ref[0],blank,total//2,
                                              cond(how,name),trials,sensor)


def collect(work,out):
    data={}
    for s in settings():
        for key,label,p in hold.cases(s):
            name=f"{s.tag}_{key}_{s.dx:.5f}"
            obj=hold.read(work/"readings"/(name+".json"))
            require(obj["case"]["id"]==label and obj["case"]["exposure"]==hold.plain(hold.asdict(p))
                    and obj["setting"]==hold.plain(hold.asdict(s)),"refined inputs "+name)
            data[s.tag+"_"+key]=obj
    require(len(data)==116,"full refinement")
    hold.json_save(out/"refine.json",data)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("stage",choices=("solve","collect","scores","all"))
    ap.add_argument("--work",type=Path,default=ROOT/"build/wafer-rerun")
    ap.add_argument("--output",type=Path,default=ROOT/"build/wafer-rerun/tables")
    ap.add_argument("--data",type=Path,default=DATA)
    ap.add_argument("--device",type=int,default=0)
    ap.add_argument("--sets",nargs="+",choices=hold.PLANES+hold.MODES)
    args=ap.parse_args()
    args.output.mkdir(exist_ok=True,parents=True)
    if args.stage in ("solve","all"):
        ctx=hold.context(args.device)
        for s in settings():
            if args.sets and s.tag not in args.sets:continue
            for key,label,p in hold.cases(s):
                hold.unit(args.work,ctx,s,key,label,p)
    if args.stage in ("collect","all"):
        collect(args.work,args.output)
    if args.stage in ("scores","all"):
        root=args.output if args.stage=="all" else args.data
        save(args.output/"refine.csv",study(hold.read(root/"refine.json"),hold.read(root/"challenge.json"),
                                           hold.read(root/"pixels.json")))


if __name__=="__main__":
    main()
