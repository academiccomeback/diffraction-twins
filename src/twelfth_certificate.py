"""Regenerate the 12 by 12 channel certificate using only integers.

The 37 label pairs are a redundant cover, not a minimum-cover claim.
They can be replaced by any valid cover. Lean recomputes the two base
amplitudes, the 37 indicator bits in each row, the coverage of the
channel numbers and all intersections of the 144 bit masks.

The Python check uses cosines of lags instead of the proof's amplitude
norm polynomial. It also compares the 5,886 pairs at the two axes.
"""
import argparse
import json
from itertools import combinations
from pathlib import Path

from masks import EXAMPLES, require

ROOT = Path(__file__).resolve().parents[1]
TARGET = ROOT / "lean/Diffraction/Twelfth/Tables.lean"
_, A, B = EXAMPLES["plane"]
WITNESSES = [
    (65, 101), (12, 48), (13, 41), (17, 37), (91, 95), (46, 58),
    (53, 83), (65, 98), (33, 84), (40, 64), (33, 55), (1, 22),
    (3, 39), (14, 65), (49, 75), (6, 21), (40, 96), (4, 78),
    (0, 70), (44, 72), (70, 76), (0, 106), (1, 15), (1, 48),
    (43, 97), (7, 63), (8, 80), (0, 68), (1, 94), (3, 19),
    (40, 93), (40, 58), (42, 57), (42, 62), (13, 21), (15, 21),
    (16, 88),
]
# Twice the cosine of k twelfths of a full turn in the basis (1, sqrt 3).
COS = [(2, 0), (0, 1), (1, 0), (0, 0), (-1, 0), (0, -1),
       (-2, 0), (0, -1), (-1, 0), (0, 0), (1, 0), (0, 1)]
GAP = (9, -5)


def phase(channel, i):
    return ((channel % 12)*(i % 6) + (channel // 12)*(i // 6)) % 12


def amplitude(channel, design):
    a, b, c, d = 1, 0, 0, 0
    ring = []
    for _ in range(12):
        ring.append((a, b, c, d))
        a, b, c, d = -d, a, b+d, c
    return tuple(sum(ring[phase(channel, i)][j] for i in design) for j in range(4))


def intensity(channel, design):
    hist = [0]*12
    for i in design:
        hist[phase(channel, i)] += 1
    u, v = sum(n*n for n in hist), 0
    for i, j in combinations(range(12), 2):
        a, b = COS[j-i]
        count = hist[i]*hist[j]
        u += a*count
        v += b*count
    return u, v


def masks():
    a, b = ({i for i, x in enumerate(mask) if x == "#"} for mask in (A, B))
    return [a, *(m ^ {i} for m in (a, b) for i in range(54)), b]


def ge(x, y):
    a, b = x[0] - y[0], x[1] - y[1]
    if a >= 0:
        return b >= 0 or a*a >= 3*b*b
    return b > 0 and 3*b*b >= a*a


def delta(levels, i, j):
    x, y = levels[i], levels[j]
    if not ge(x, y):
        x, y = y, x
    return x[0] - y[0], x[1] - y[1]


def table():
    data = masks()
    require(len(data) == 110 and all(0 <= i < j < 109 for i, j in WITNESSES), "labels")
    rows, levels = [], []
    for c in range(144):
        vals = [intensity(c, m) for m in data]
        require(vals[0] == vals[-1] and len(set(vals[1:55])) < 54, "single detector")
        levels.append(vals[:-1])
        bits = sum(1 << t for t, (i, j) in enumerate(WITNESSES) if ge(GAP, delta(vals, i, j)))
        rows.append((c, amplitude(c, data[0]), amplitude(c, data[-1]), bits))
    require(all(r[3] & s[3] for r in rows for s in rows), "uncovered channel pair")
    for i, j in combinations(range(109), 2):
        ds = [delta(levels[k], i, j) for k in (1, 12)]
        require(any(ge(x, GAP) for x in ds), "axes separation")
    require([delta(levels[k], 15, 21) for k in (1, 12)] == [(0, 0), GAP], "sharpness")
    return rows, levels



def off_grid():
    """One isolated-motif detector. These phases do not lie on the periodic grid."""
    den = 1733**5 * 2117**8

    def times(x, y):
        return x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0]

    def axis(a, b, d, width):
        require(a*a+b*b == d*d, "phase norm")
        row = [(1, 0)]
        for _ in range(width):
            row.append(times(row[-1], (a, b)))
        return [times(x, (d**(width-i), 0)) for i, x in enumerate(row)]

    xs, ys = axis(1292, 1155, 1733, 5), axis(2115, -92, 2117, 8)
    units = [times(x, y) for y in ys for x in xs]
    vals = [sum(sum(units[i][j] for i in mask)**2 for j in range(2)) for mask in masks()]
    require(vals[0] == vals[-1], "clean off-grid equality")
    gap, i, j = min((abs(vals[i]-vals[j]), i, j) for i, j in combinations(range(109), 2))
    require((i, j) == (52, 63) and 6363*den**2 < 100000*gap < 6364*den**2, "off-grid gap")
    return vals, den**2



def positions():
    """The complete isolated and periodic scalar dictionaries for the demo."""
    _, levels = table()
    oblique, den = off_grid()
    axes = [1, 12, 13, 133]
    data = [[levels[c][t] for c in axes] for t in range(109)]
    # Directly check the four-sample value independently of the Lean proof.
    four = (-1, 1)
    for i, j in combinations(range(109), 2):
        ds = [delta(levels[c], i, j) for c in axes]
        require(any(ge(x, four) for x in ds), "diagonal separation")
        if (i, j) == (15, 16):
            require(all(ge(four, x) for x in ds), "four-sample sharpness")
    return dict(axis_numerators=[[1, 0], [0, 1], [1, 1], [1, -1]],
                denominator=12, quadratic_powers=data,
                x_phase=[1292, 1155, 1733], y_phase=[2115, -92, 2117],
                oblique_denominator=str(den), oblique_powers=[str(n) for n in oblique[:109]])


def amp(a):
    return f"(({a[0]},{a[1]}),({a[2]},{a[3]}))"


def lean(rows):
    w = [f"({i},{j})" for i, j in WITNESSES]
    ws = ",\n   ".join(",".join(w[i:i+7]) for i in range(0, len(w), 7))
    rs = ",\n   ".join(f"⟨{c},{amp(a)},{amp(b)},{bits}⟩" for c, a, b, bits in rows)
    return f"""import Diffraction.Twelfth.Cover

/-! Generated by src/twelfth_certificate.py. All entries are rechecked below. -/
set_option autoImplicit false
namespace Diffraction.Twelfth

def witnesses : List Witness :=
  [{ws}]

def channels : List Row :=
  [{rs}]

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem good_pairs : witnesses.all validWitness = true := by decide +kernel
theorem complete : channels.map Row.channel = List.range 144 := by decide +kernel
theorem exact_rows : channels.all (Row.valid witnesses) = true := by decide +kernel
theorem intersections : channels.all (fun r => channels.all (meets r)) = true :=
  by decide +kernel

end Diffraction.Twelfth
"""


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true", help="replace the generated Lean table")
    a = p.parse_args()
    rows, _ = table()
    path = ROOT/"results/coupon/positions.json"
    dictionary = (json.dumps(positions(), separators=(",", ":")) + "\n").encode("ascii")
    if a.write:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(dictionary)
    require(path.read_bytes() == dictionary, "demonstration dictionary differs")
    data = lean(rows).encode("utf-8")
    if a.write:
        TARGET.write_bytes(data)
    require(TARGET.read_bytes() == data, "generated certificate differs")
    print("144 channels, 37 witnesses, 20,736 channel pairs, 5,886 comparisons per layout")


if __name__ == "__main__":
    main()
