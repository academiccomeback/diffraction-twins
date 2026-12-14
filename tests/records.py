"""Audit the accompanying transcripts and counts without invoking Lean or C++.

This is a consistency check of the archive. Use 'reproduce.py lean' for an
actual kernel replay and 'reproduce.py search' to repeat negative searches.
"""
from collections import Counter
from pathlib import Path
from math import comb
import csv
import json
import re
import sys
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/"src"))
from masks import require
OUT=ROOT/"results"


def proof_record():
    tasks=[s.split()[-1] for s in (ROOT/"lean"/"Audit.lean").read_text("utf8").splitlines()
           if s.startswith("#print axioms ")]
    record=(OUT/"lean"/"axioms.txt").read_text("utf8").splitlines()
    allowed={"propext","Classical.choice","Quot.sound"}
    require(len(tasks)==len(set(tasks))==len(record)==85,"audit length")
    for name,row in zip(tasks,record,strict=True):
        match=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]",row)
        require(match and name==match[1] and set(match[2].split(", "))<=allowed,"axioms")
    require("Build completed successfully" in (OUT/"lean"/"fullbuild.txt").read_text("utf8"),
            "build transcript")
    require("replaying Diffraction with --fresh" in (OUT/"lean"/"all_fresh.txt").read_text("utf8"),
            "fresh replay transcript")
    print("85 recorded dependency lists agree with Audit.lean. No live kernel was invoked.")


def searches():
    data=json.loads((OUT/"matched_summary.json").read_text("utf8"))
    require(len(data)==18,"contact groups")
    for case,total in ((82,264144),(146,208494)):
        group=[x for x in data if x["case"]==case]
        require(sorted(x["contact_edits"] for x in group)==list(range(9)),"missing contact group")
        for rec in group:
            i=rec["contact_edits"]
            require(rec["each"]==comb(24,i)*sum(comb(48,j) for j in range(9-i)),"edit partitions")
            require(0==rec["retained"]<=rec["identical_or_inverted"]<=rec["confirmed"]<=rec["filtered"],
                    "group counts")
            require(re.fullmatch("[0-9a-f]{64}",rec["sum_sha256_mod_2_256"]),"comparison digest")
        require(sum(x["each"] for x in group)==13613447560==sum(comb(72,j) for j in range(9)),"coverage")
        require(sum(x["confirmed"] for x in group)==total,"confirmed matches")
    data=json.loads((OUT/"first_returns.json").read_text("utf8"))
    constrained=json.loads((OUT/"constrained.json").read_text("utf8"))
    counts=Counter()
    for entry in data:
        cost=(entry["radius"] if entry["both"] else constrained["solutions"][str(entry["case"])][0])
        counts[cost]+=1
    require(counts=={3:241,4:16,6:3,9:1,10:1},"constrained distribution")
    print("All 18 recorded partitions and the constrained return distribution agree.")


def numerical():
    checks=json.loads((OUT/"conductance_checks.json").read_text("utf8"))
    with (OUT/"conductance.csv").open(encoding="utf8") as f:
        data=list(csv.DictReader(f))
    require(len(data)==checks["rows"]==175,"simulation row count")
    require(checks["checks"]["relative_current_error"]<3.4e-6 and
            checks["checks"]["maximum_residual"]<1.9e-14,"numerical controls")
    with (OUT/"contacts.csv").open(encoding="utf8") as f:
        rows=list(csv.DictReader(f))
    require(len(rows)==25,"tile runs")
    for rec in rows:
        m=int(rec["m"])
        if m and rec["mask"]=="forced":
            require(int(rec["kappa_face"])==2*m*m and int(rec["lambda_corner"])==2*m,
                    "sharpness for spatial lifts")
    print("Recorded simulation sizes, control thresholds and lifted examples agree.")


if __name__=="__main__":
    from lean_index import check
    proof_record()
    check()
    searches()
    numerical()
