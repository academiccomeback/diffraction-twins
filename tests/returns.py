"""Independent check of post-edit diffraction returns, using exact large integers.

No modular keys, FFT, hash-only comparisons or shared optical routines.
The one-dimensional packed product represents every displacement count.
At normal settings process the 6 x 9 pair only. --all adds the atlas.
"""
from pathlib import Path
from collections import Counter
import argparse
import json

ROOT = Path(__file__).resolve().parents[1]


def products(shape, obj, depth):
    w,h,d = shape
    n = len(obj)
    digits = n.bit_length()  # radix > n, hence no carry at any displacement
    cx,cy = 2*w-1,2*h-1
    exps = [(x + cx*(y + cy*z))*digits for z in range(d) for y in range(h) for x in range(w)]
    powers = [1 << i for i in exps]
    inverse = [1 << (exps[-1]-i) for i in exps]
    a = sum(q for b,q in zip(obj,powers) if b=="#")
    b = sum(q for f,q in zip(obj,inverse) if f=="#")
    def visit(start,x,y,left,code):
        yield x*y,code
        if left:
            for i in range(start,n):
                yield from visit(i+1,x^powers[i],y^inverse[i],left-1,code|(1<<i))
    return visit(0,a,b,depth,0)


def exact(shape, a, b, depth):
    def support(m):
        return tuple(i for i in range(len(a)) if m >> i & 1)
    index = {}
    for value, code in products(shape,a,depth):
        index.setdefault(value,[]).append(code)
    answers = set()
    for value, code in products(shape,b,depth):
        for other in index.get(value,()):
            if code or other:
                answers.add((support(other),support(code)))
    return answers


def check(shape,a,b,depth,log):
    found = exact(shape,a,b,depth)
    truth = {(tuple(k["toggles_A"]),tuple(k["toggles_B"])) for k in log}
    if found != truth or len(truth) != len(log):
        raise ValueError(f"record disagreement {shape}: {len(found)} vs {len(log)}")
    return Counter((len(u),len(v)) for u,v in found)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--all",action="store_true")
    parser.add_argument("--preliminary",action="store_true")
    opt = parser.parse_args()
    folder = ROOT / ("build" if opt.preliminary else "results")
    log = json.loads((folder/"changes.json").read_text("utf-8"))
    def rows(data):
        return "".join(format(x,"06b")[::-1] for x in data).translate(str.maketrans("01",".#"))
    a = rows([63,12,63,12,21,34,17,34,17])
    b = rows([51,0,51,0,29,46,29,46,21])
    pairs = check((6,9,1),a,b,4,log["plane_radius4"])
    if pairs != {(4,4):12}:
        raise ValueError(pairs)
    print("6 x 9. Exact packed autocorrelations agree with all 12 records.",flush=True)
    if not opt.all:
        return
    atlas = json.loads((folder/"atlas.json").read_text("utf-8"))
    total = Counter()
    for idx, (m,r) in enumerate(zip(atlas,log["atlas_radius3"],strict=True),1):
        if idx != r["case"]:
            raise ValueError("wrong order")
        total.update(check(m["shape"], m["on"], m["off"], 3, r["collisions"]))
        if idx % 25 == 0:
            print("Checked",idx,"of",len(atlas),flush=True)
    print("Exact atlas, radius three",total,flush=True)
    if total != {(3,3):3480}:
        raise ValueError(total)


if __name__=="__main__":
    main()
