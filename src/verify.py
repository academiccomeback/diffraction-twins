"""Audit coverage, exact witnesses and equivalence classes from native output.

This reads complete logs. Coverage of a manifest is different from correctness
of the search code. Consult the proofs, run both engines and compare the orbits.
No reliance on Python assert, floating point, FFTs or third-party libraries.
"""
from collections import Counter
from itertools import product, combinations
from pathlib import Path
from math import prod
import argparse
import json

from masks import (EXAMPLES, canonical, check, path, points,
                   repeated, require, sites)

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "results"


def expected(lo, hi, rank):
    shapes, jobs = set(), set()
    for w in range(4, hi//3+1):
        for h in range(2, hi//w+1):
            for d in range(2, h+1) if rank == 3 else (1,):
                shape = (w,h,d)
                if not lo <= prod(shape) <= hi or (w-2)*h*d < 2*w:
                    continue
                shapes.add(shape)
                for axis, length in enumerate(shape):
                    if length >= 4:
                        jobs.add((*shape, axis, 0, 0, 0))
                for v in product(range(3, w+1), range(1, h+1), range(1, d+1)):
                    if v[1]*v[2] == 1 or sum(x > y for x, y in zip(shape, v)) < 2:
                        continue
                    jobs.add((*shape, -1, *v))
    return shapes, jobs


def census(names, lo, hi, rank):
    shapes, jobs = expected(lo, hi, rank)
    got, candidates = set(), set()
    stats, stages = Counter(), Counter()
    for name in names:
        rest = 0
        for line in (OUT / (name + ".txt")).read_text("ascii").splitlines():
            c = line.split()
            kind = c[0]
            if kind in {"hit", "witness"}:
                require(rest > 0, "extra hit")
                rest -= 1
                dim = tuple(map(int, c[1:4])) if kind == "hit" else (*map(int,c[1:3]), 1)
                n, a, b = c[-3:]
                require(key[:3] == dim and int(n) == a.count("#") == b.count("#"), "bad hit")
                require(len(a) == len(b) == prod(dim) and set(a+b) <= {"#", "."}, "malformed hit")
                candidates.add((dim,a,b))
                stats["emitted"] += 1
                continue
            require(rest == 0, "truncated job")
            if kind == "box":
                w,h,u,v = map(int, c[1:5])
                key = w,h,1,-1,u,v,1
                stages["outer"] += int(c[7])
                stages["inner"] += int(c[8])
                rest = int(c[10])
            elif kind == "lines":
                w,h = map(int,c[1:3])
                key = w,h,1,{"row":0,"col":1}[c[3]],0,0,0
                stages["line_leaves"] += int(c[4])
                rest = int(c[6])
            elif kind == "case":
                key = tuple(map(int,c[1:8]))
                rest = int(c[11])
                stages["generated"] += int(c[8])
                stages["considered"] += int(c[9])
                if len(c) > 12:
                    stages[c[12] + "_jobs"] += 1
            else:
                raise ValueError(line)
            require(key in jobs and key not in got, f"bad or duplicate job {key}")
            got.add(key)
        require(rest == 0, "truncated file")
    require(jobs == got, f"missing {len(jobs-got)} jobs in {names}")
    classes = {canonical(*p) for p in candidates}
    stats.update(shapes=len(shapes), jobs=len(jobs), line_jobs=sum(k[3]>=0 for k in jobs),
                 box_jobs=sum(k[3]<0 for k in jobs), different_outputs=len(candidates), classes=len(classes))
    return classes, dict(stats=stats, stages=stages)


def crosscheck_jobs():
    """Compare outputs under each individual job label, even for empty jobs."""
    def grouped(*names):
        groups = {}
        for name in names:
            rest = 0
            for line in (OUT/(name+".txt")).read_text("ascii").splitlines():
                c = line.split()
                if c[0] == "case":
                    key = tuple(map(int, c[1:8]))
                    require(rest == 0 and key not in groups, "duplicate or truncated case")
                    groups[key] = set()
                    rest = int(c[11])
                else:
                    require(c[0]=="hit" and rest>0 and tuple(map(int,c[1:4]))==key[:3], "unmatched row")
                    a,b=c[-2:]
                    require(int(c[-3])==a.count("#")==b.count("#") and
                            len(a)==len(b)==prod(key[:3]) and set(a+b)<={"#","."},"bad control")
                    groups[key].add(canonical(key[:3],a,b))
                    rest -= 1
            require(not rest, "truncated file")
        return groups

    band = grouped("volume56","volume63","extended")
    section = grouped("sections")
    require(section==band,"independent spatial searches disagree by job")
    controls = grouped("compare")
    expected_controls = {(6,5,2,-1,3,2,1), (6,6,2,-1,3,4,1), (5,7,2,-1,4,6,2),
                         (6,6,2,-1,4,5,2), (7,5,2,-1,4,2,1)}
    require(set(controls)==expected_controls,"missing paired control")
    require(all(group==band[key] for key,group in controls.items()),"paired controls disagree")
    print("Per-job orbit agreement for",len(band),"3D jobs and",len(controls),"additional controls")
    return dict(matched_jobs=len(band), extra_controls=len(controls),
                controls_with_hits=sum(bool(g) for g in controls.values()))


def verify_strips():
    jobs, classes = set(), set()
    rest = tested = 0
    for line in (OUT / "strips.txt").read_text("ascii").splitlines():
        c = line.split()
        w,h,n = map(int,c[1:4])
        if c[0] == "checked":
            require(rest == 0 and (w,h) not in jobs, "strip jobs")
            jobs.add((w,h))
            rest = int(c[4])
            tested += n
        else:
            require(c[0] == "strip" and rest > 0, "strip record")
            rest -= 1
            a,b = c[-2:]
            item = check((w,h,1),a,b,False)
            require(item["count"] == n, "strip size")
            require(any(a[i*w:(i+1)*w]=="#"*w for i in range(h)), "no full wire")
            require(any("#" not in b[x::w] for x in range(w)), "no gap")
            classes.add(canonical((w,h,1),a,b))
    require(not rest and jobs == {(w,h) for w in range(4,13) for h in range(3,37//w+1)
                                   if w*h<=36}, "strip manifest")
    require(classes == {canonical(*EXAMPLES["strip"])}, "strip result")
    return dict(shapes=len(jobs), examined=tested, classes=len(classes))


def row_profiles(w,g):
    count = 0
    for e in range(g, w//2+1):
        for a in range(1, w):
            c, rem = divmod(e*(w-e),a)
            d = a+c
            if rem or d>w-2*g:
                continue
            for k in range(min(a-g,c-g,e-g,d//2)+1):
                for j in range(w-d-2*g+1):
                    if 0<=e-g-k-j<=d-2*k:
                        count += 1
    return count


def verify_rows(complete=True):
    rows, exact = set(), set()
    count = Counter()
    limit = 11 if complete else 8
    for name in (["three_rows","three_more"] if complete else ["three_rows"]):
        for line in (OUT / (name+".txt")).read_text("ascii").splitlines():
            c = line.split()
            w,g = map(int,c[1:3])
            if c[0] == "example":
                dim = (w,3,1)
                a,b = c[-2:]
                require((w,g) in rows and w == 7*g+5 and g not in exact, "row witness")
                require(canonical(dim,a,b)==canonical(*repeated(1,g)), "different family")
                require((check(dim,a,b,False)["lam"] == g) and b.count("#") == 12*g+9, "row gap")
                exact.add(g)
            else:
                require(c[0] == "rowcheck" and (w,g) not in rows, "bad profile")
                rows.add((w,g))
                n, nodes, leaves, hits = map(int,c[3:])
                require(row_profiles(w,g)==n, "profile count")
                require(hits==(2 if w==7*g+5 else 0), f"unexpected result w={w}, g={g}")
                count.update(jobs=1, profiles=n, nodes=nodes, leaves=leaves, reported=hits)
    require(exact == set(range(1,limit+1)) and
            rows == {(w,g) for g in exact for w in range(6*g+1,7*g+6)}, "three-row coverage")
    count["max_gaps"] = limit
    return count


def examples():
    out = {}
    for name,p in EXAMPLES.items():
        dim,a,b = p
        item = check(dim,a,b,name!="strip")
        if name in ("plane","slim","spatial","stacked","forced","corners","pilot"):
            A,B = points(a,dim), points(b,dim)
            for label,m,conducting in (("on",A,True),("off",B,False)):
                item["two_"+label] = sum(bool(path(m ^ {p,q},dim)) != conducting
                                         for p,q in combinations(sites(dim),2))
        out[name] = item
    for r,s,t in product((1,2,4), (1,2,3,7), (1,2)):
        data = check(*repeated(r,s,t), one_edit=False)
        require((data["kappa"], data["lam"],data["corners"]) == (r,s*t,False), "block scaling")
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--preliminary", action="store_true",
                    help="use the first volume census through 63 and the first eight gap counts")
    args = ap.parse_args()
    report = {}
    def run(label,names,lo,hi,dim):
        classes,report[label] = census(names,lo,hi,dim)
        print(label, report[label])
        return classes
    p = run("planar",["boxes55","rows55"],1,55,2)
    require(p == run("planar_independent",["replay55"],1,55,2), "planar engines disagree")
    v = run("spatial",["sections"],1,72,3)
    baseline = run("spatial_independent",["volume56","volume63"],1,63,3)
    require(baseline == {key for key in v if prod(key[0])<=63}, "volume engines disagree <=63")
    if not args.preliminary:
        beyond = run("spatial_extended",["extended"],64,72,3)
        require(beyond == v - baseline, "volume engines disagree 64..72")
        report["comparison"] = crosscheck_jobs()
    report["solid"] = verify_strips()
    report["three_rows"] = verify_rows(not args.preliminary)
    report["examples"] = examples()
    require(p == {canonical(*EXAMPLES[k]) for k in ("plane","slim")}, "unexpected planar class")
    require(all(canonical(*EXAMPLES[k]) in v for k in ("spatial","stacked","forced","corners")), "3D class absent")
    atlas, table = [], {}
    for key in sorted(p|v, key=lambda k:(prod(k[0]),k)):
        info = check(*key)
        atlas.append(info)
        d = info["shape"]
        size = str(prod(d))
        t = table.setdefault(size,Counter())
        t["classes"] += 1
        t["orientations"] += info["orbit"]
        t["corner_off"] += int(not info["corners"])
        t["corner_robust"] += int(info["corner_robust"])
        if d[2] > 1:
            least = min(info["xy_cost"],info["xz_cost"])
            t["all_axes"] += int(least>0)
            t["all_axes_one_edit"] += int(least>1)
    require(min(prod(i["shape"]) for i in atlas if i["shape"][2]>1)==60, "3D minimum")
    require(min(prod(i["shape"]) for i in atlas if i["shape"][2]>1 and
                min(i["xy_cost"],i["xz_cost"])>0)==64, "all-axis minimum")
    require(min(prod(i["shape"]) for i in atlas if i["shape"][2]>1 and
                min(i["xy_cost"],i["xz_cost"])>1)==70, "robust all-axis minimum")
    require(min(prod(i["shape"]) for i in atlas if i["shape"][2]>1 and
                i["corner_robust"])==72, "corner minimum")
    require(len(atlas)==262,"total atlas size")
    report["counts"] = table
    print("verified", len(atlas), "canonical witnesses")
    for k,v in table.items():
        print(k,dict(v))
    print("three rows",report["three_rows"])
    print("strip",report["solid"])
    dest = ROOT/"build" if args.preliminary else OUT
    dest.mkdir(exist_ok=True)
    (dest/"atlas.json").write_text(json.dumps(atlas,sort_keys=True,indent=None)+"\n","utf-8")
    (dest/"summary.json").write_text(json.dumps(report,sort_keys=True,indent=2)+"\n","utf-8")


if __name__ == "__main__":
    main()
