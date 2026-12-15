"""Check reported numerical tables against archived counters and raw powers."""
from pathlib import Path
import csv
import json
import math
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/"src"))
from masks import require
from panel import table

DATA = ROOT/"results/coupon"
ARTICLE = (ROOT/"paper/08-inspection.tex").read_text("utf8")
GUIDE = (ROOT/"INSPECTION.md").read_text("utf8")


def guide_row(head, entries):
    row = "| "+" | ".join([head, *entries])+" |"
    require(GUIDE.count(row) == 1, "expected in inspection guide "+row)


def percentages(scores, field="edit_correct"):
    return [f"{rate(z, field):.2f}%" for z in scores]


def read(name):
    return json.loads((DATA/(name+".json")).read_text("utf8"))


def quoted(text):
    require(ARTICLE.count(text) == 1, f"expected one instance of {text!r} in the paper")


def printed(row, values, percent=True):
    def entry(x):
        return f"{x:.2f}"+r"\%" if percent else str(x)
    quoted(row+" & "+" & ".join(map(entry, values))+r"\\")


def rate(score, field="edit_correct"):
    return 100*score[field]/score["edits"]


def single():
    rows = {(r["clean_axial_count"], r["edge_sigma_nm"]): r for r in read("scalar")["rows"]}
    for sigma in (0, .5, 1, 2):
        row = rows[10**6, sigma]
        printed(f"{sigma} nm", [rate(row[s]) for s in ("isolated_single", "axes", "four_equal_count")])
        columns = ("isolated_single", "axes", "four_equal_count", "four_ml_equal_count")
        guide_row(f"{sigma} nm", percentages(row[k] for k in columns))
    example = rows[10**6, 1]
    quoted(f'{rate(example["four"]):.2f} percent at 1 nm')
    quoted(f'{rate(example["four_ml_equal_count"]):.2f} percent on the four')
    quoted(f'from {rate(example["four_equal_count"]):.2f} to '
           f'{rate(rows[10**7, 1]["four_equal_count"]):.2f} percent')


def pair_score(means):
    """Numerical success frequency of a likelihood choice between two equal-prior inputs."""
    low, high = sorted(means)
    # Equal likelihood at count t. Charge an integer tie to the higher mean.
    threshold = math.ceil((high-low)/math.log1p((high-low)/low))
    lo, hi = int(low-14*math.sqrt(low)), math.ceil(high+14*math.sqrt(high))
    # Ratios around the mode avoid underflow from exp(-mean) at ten million.
    def tail(mu, accept):
        mode = math.floor(mu)
        weights = [0.]*(hi-lo+1)
        weights[mode-lo] = 1.
        for n in reversed(range(lo, mode)):
            weights[n-lo] = (n+1)*weights[n-lo+1]/mu
        for n in range(mode+1, hi+1):
            weights[n-lo] = mu*weights[n-lo-1]/n
        return math.fsum(w for n, w in enumerate(weights, lo) if accept(n)) / math.fsum(weights)
    return threshold, (tail(low, lambda n: n < threshold)+tail(high, lambda n: n >= threshold))/2


def array():
    rows = {(r["model"], r["expected_clean_count"]): r for r in read("panel")["rows"]}
    for b in (6, 7, 8):
        printed(f"$10^{b}$", [rate(rows[k, 10**b], "joint_correct") for k in ("one", "four", "six")])
    for k, head in zip(("one", "four", "six"), ("One tilted point", "Four orders", "Six spots")):
        r = rows[k, 10**7]
        cells = [f"{rate(r, p):.2f}%" for p in ("local_correct", "joint_correct")]
        guide_row(head, cells+[f'{r["false_alarms"]:,}'])
    six = rows["six", 10**7]
    one = rows["one", 10**7]
    require(six["false_alarms"] == 0, "false alarms")
    quoted(f'zero false alarms in {six["clean"]:,} pristine trials versus {one["false_alarms"]:,} with one')
    quoted(f'only {six["weakest_correct"]:,} of {six["edits"]//972:,} trials')
    lib, receipt = table()
    require(receipt["pair"] == [747, 522], "nearest single-spot labels")
    quoted(("$%.4f$, $%.4f$ and $%.4f$") % tuple(lib[k][5] for k in range(127, 130)))
    for i in range(3):
        guide_row(f"({i}, 0)", [f"{x:.4f}" for x in lib[127+i][1:]])
    gain = 10**7/lib[0][0]
    quoted(f'differ by just {gain*receipt["gap"]:.2f},')
    threshold, success = pair_score([lib[i][0]*gain for i in receipt["pair"]])
    require(f"{threshold:,} counts" in GUIDE and f"{success*100:.3f}%" in GUIDE,
            "two-fault likelihood example")
    for i in receipt["pair"]:
        quoted(f'standard deviation of about {math.sqrt(lib[i][0]*gain):,.0f}')


def relief():
    rows = {(r["train_h"], r["test_h"], r["height_nm"], r["incident"]): r
            for r in read("vector")["rows"]}
    for a, b, d in [(7, 9, 80), (13, 15, 80), (13, 13, 79), (13, 13, 81)]:
        spec = (f"Cutoff {a} to {b}, unchanged height" if d == 80
                else f"Cutoff {a}, test height {d} nm")
        r = rows[a, b, d, None]
        printed(spec, [r[k]["edit_correct"] for k in ("axes", "four", "eight")], False)
    for height in (79, 80, 81):
        r = rows[13, 13, height, 10**7]
        cells = percentages(r[k] for k in ("axes", "four", "eight"))
        guide_row(f"{height} nm", cells+[f'{r["axes"]["clean_false_alarms"]:,}'])
        require(not r["four"]["clean_false_alarms"] and not r["eight"]["clean_false_alarms"],
                "false alarms in grating comparison")
    v = rows[13, 13, 79, 10**7]
    quoted(f'{rate(v["axes"]):.2f}, {rate(v["four"]):.2f} and {rate(v["eight"]):.2f} '
           f'percent correct over {v["axes"]["edits"]:,} trials')
    with (DATA/"sweep.csv").open(encoding="ascii", newline="") as f:
        x = {(int(r["h"]), float(r["ridge_n"]), int(r["label"])): float(r["R2"])
             for r in csv.DictReader(f) if float(r["height_nm"]) == 80}
    quoted(f'about {x[21, 1.6, 0]*1e6:.0f} and {x[21, 1.6, 109]*1e6:.0f} parts per million')
    quoted(f'from {x[9, 1.001, 109]/x[9, 1.001, 0]:.5f} at ridge index 1.001 to '
           f'{x[9, 1.6, 109]/x[9, 1.6, 0]:.3f} at 1.60')


if __name__ == "__main__":
    single()
    array()
    relief()
    print("Matched all three paper tables, all four guide tables, count examples and clean controls to archived results.")
