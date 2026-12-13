"""Independent cross-check through eight edits for the two largest distances.

Use the output of matched.cpp or recompute it with --run. The archived report
uses a commutative digest of the unordered key matches and integer summaries.
The digest checks reproduction. The proof uses the comparison of integer
autocorrelations and the complete contact/interior partitions, not the digest.
"""
from functools import lru_cache
from itertools import combinations
import hashlib
import json
from math import comb
from pathlib import Path
import subprocess
import argparse
from masks import require, points, path, signature
from return_audit import ROOT, OUT


def native(binary,folder,dest,threads):
    atlas=json.loads((folder/"atlas.json").read_text("utf-8"))
    lines=[]
    for idx in (82,146):
        a=atlas[idx-1]
        lines.append(" ".join(map(str,[idx,*a["shape"],a["on"],a["off"],8])))
    with dest.open("wb") as f:
        subprocess.run([str(binary),str(threads)],input=("\n".join(lines)+"\n").encode("ascii"),
                       stdout=f,check=True)


def bits(s):
    return int(s[::-1].translate(str.maketrans('.#','01')),2)


def edits(v,at):
    total=0
    while v:
        bit=v&-v
        total|=1<<at[bit.bit_length()-1]
        v^=bit
    return total


def present(word,dim):
    return points(format(word,"072b")[::-1].translate(str.maketrans('01','.#')),dim)


def audit(log,folder):
    atlas=json.loads((folder/"atlas.json").read_text("utf-8"))
    contact=[i for i in range(72) if i%6 in (0,5)]
    inside=[i for i in range(72) if i%6 not in (0,5)]
    out=[]
    with log.open("rb") as f:
        for idx in (82,146):
            design=atlas[idx-1]
            dim=tuple(design["shape"])
            require(dim[0]==6 and dim[1]*dim[2]==12,"wrong box")
            a,b=bits(design["on"]),bits(design["off"])
            require(not ((a^b)&edits(2**24-1,contact)),"original contacts")
            for r in range(9):
                seen=confirmed=trivial=good=digest=0
                for row in f:
                    parts=row.split()
                    require(int(parts[1])==idx,"case")
                    if parts[0]==b"group":
                        ball=sum(comb(48,j) for j in range(9-r))
                        require(list(map(int,parts[2:]))==[8,r,comb(24,r),ball,seen],"coverage")
                        break
                    require(parts[0]==b"match","unexpected record")
                    c,u,v=(int(t,16)for t in parts[2:])
                    require(c.bit_count()==r and r+max(u.bit_count(),v.bit_count())<=8
                            and c|u|v,"edit sizes")
                    twist=edits(c,contact)
                    p=a^twist^edits(u,inside)
                    q=b^twist^edits(v,inside)
                    seen+=1
                    digest+=int.from_bytes(hashlib.sha256(row.strip()).digest(),"big")
                    if p==q or int(format(p,"072b")[::-1],2)==q:
                        # Equality/inversion preserves the face crossing.
                        confirmed+=1;trivial+=1
                        continue
                    A,B=present(p,dim),present(q,dim)
                    if signature(A)!=signature(B):continue
                    confirmed+=1
                    good+=bool(path(A,dim)) and not path(B,dim)
                else:
                    raise ValueError("incomplete group")
                require(good==0,"earlier retained pair")
                out.append(dict(case=idx,contact_edits=r,each=ball*comb(24,r),
                                filtered=seen,confirmed=confirmed,identical_or_inverted=trivial,
                                retained=good,sum_sha256_mod_2_256=f"{digest%2**256:064x}"))
            s=[t for t in out if t["case"]==idx]
            tested=sum(t["each"] for t in s)
            require(tested==sum(comb(72,j)for j in range(9)),"missing contact cases")
            print(idx,"candidates each",tested,"exact matches",sum(t["confirmed"] for t in s),
                  "retaining opposite crossings",sum(t["retained"]for t in s))
        require(not f.read(1),"extra jobs")
    return out


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--preliminary",action="store_true")
    ap.add_argument("--run",type=Path)
    ap.add_argument("-j",type=int,default=4)
    opt=ap.parse_args()
    folder=ROOT/"build" if opt.preliminary else OUT
    log=ROOT/"build"/"matched8.txt"
    log.parent.mkdir(exist_ok=True)
    if opt.run:native(opt.run.resolve(),folder,log,opt.j)
    report=audit(log,folder)
    if opt.preliminary:
        (folder/"matched_summary.json").write_text(json.dumps(report,indent=1)+"\n","utf-8")
    else:
        require(report==json.loads((OUT/"matched_summary.json").read_text("utf-8")),"rerun differs")
