"""Standard-library audit of the archived inspection experiment.

Check every ideal fingerprint against direct exponentials. Validate the
sample denominators and scoring of the simulation tables. Recompute all
noise-free optical matches from the stored powers with a separate Python
likelihood loop. Repeating the floating-point solves and random trials is
a separate, optional calculation described in REVIEW.md.
"""
import cmath
import csv
import json
import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "results/coupon"
sys.path.insert(0, str(ROOT/"src"))
from masks import EXAMPLES, require
from twelfth_certificate import positions


def score_shape(row, n):
    edits, clean = 108*n, 2*n
    require(row["trials_per_input"] == n and row["edits"] == edits and row["clean_count"] == clean,
            "trial counts")
    require(0 <= row["edit_correct"] <= row["source_correct"] <= edits - row["missed_edits"] <= edits,
            "edit counts")
    require(0 <= row["clean_false_alarms"] <= clean and 1 <= row["weakest_label"] <= 108,
            "clean scores")
    require(0 <= row["weakest_correct"] <= n and row["weakest_correct"]*108 <= row["edit_correct"]
            and row["edit_correct"] <= row["weakest_correct"]+107*n, "worst label")
    require(len(row["nearest_pair_correct"]) == 2 and
            all(row["weakest_correct"] <= m <= n for m in row["nearest_pair_correct"]), "pair scores")


def scores(data, specs, keys):
    require(data["seed"] == 20261214 and data["trials"] == 2048, "Monte Carlo settings")
    require(len(data["rows"]) == len(specs), "condition count")
    for row, item in zip(data["rows"], specs):
        require(all(row[k] == v for k, v in zip(keys, item)), "trial ordering")
        for value in row.values():
            if isinstance(value, dict):
                score_shape(value, 1 if "incident" in row and not row["incident"] else 2048)


def check_ideal():
    dictionary = json.loads((DATA/"positions.json").read_text("ascii"))
    require(json.loads(json.dumps(positions())) == dictionary, "fingerprint table")
    _, a, b = EXAMPLES["plane"]
    ab = [{i for i, x in enumerate(m) if x == "#"} for m in [a, b]]
    images = [ab[0], *(m ^ {i} for m in ab for i in range(54))]
    dirs = [[x*math.tau/12, y*math.tau/12] for x, y in dictionary["axis_numerators"]]
    dirs += [[cmath.phase(1292+1155j), cmath.phase(2115-92j)]]
    for t, m in enumerate(images):
        powers = [abs(sum(cmath.exp(1j*(i%6*u + i//6*v)) for i in m))**2 for u, v in dirs]
        basis = [a + b*math.sqrt(3) for a, b in dictionary["quadratic_powers"][t]]
        basis += [int(dictionary["oblique_powers"][t])/int(dictionary["oblique_denominator"])]
        require(max(abs(x-y) for x, y in zip(basis, powers)) < 1e-10, "angular powers")
    s = json.loads((DATA/"scalar.json").read_text("ascii"))
    specs = [(d, b) for d in [0., .25, .5, 1., 2., 4.]
             for b in ([None, 10**6, 10**7] if d else [None, 10**4, 10**5, 10**6, 10**7, 10**8])]
    scores(s, specs, ["edge_sigma_nm", "clean_axial_count"])
    for row in s["rows"]:
        required = {"axes", "four", "axes_ml", "four_ml", "isolated_single"}
        if row["clean_axial_count"]:
            required.update(["four_equal_count", "four_ml_equal_count"])
        require(set(row) == required | {"edge_sigma_nm", "clean_axial_count"}, "scalar tests")
    for method in ("axes", "four", "axes_ml", "four_ml", "isolated_single"):
        score = s["rows"][0][method]
        require(score["edit_correct"] == score["edits"] and score["clean_false_alarms"] == 0,
                "exact scalar classification")
    print("Checked 545 scalar predictions and 21 simulated conditions.")


def orders(h, d):
    path = DATA/f"orders_{h}_{d}.csv"
    with path.open(encoding="ascii", newline="") as f:
        rdr = csv.DictReader(f)
        powers = [f"R{i}" for i in range(1, 9)]
        require(rdr.fieldnames == ["label", "polarization", *powers, "specular", "imbalance"],
                "order names")
        rows = list(rdr)
    require([(int(r["label"]), r["polarization"]) for r in rows] ==
            [(i, pol) for i in range(110) for pol in "xy"], "order coverage")
    for r in rows:
        require(all(0 < float(r[k]) < 1 for k in [*powers, "specular"]) and
                0 <= float(r["imbalance"]) < 1e-8, "reflected powers and imbalance")
        require(sum(float(r[k]) for k in [*powers, "specular"]) < 1, "reflected power")
    return [[(float(a[k])+float(b[k]))/2 for k in powers]
            for a, b in zip(rows[::2], rows[1::2])], max(float(r["imbalance"]) for r in rows)


def close(xs, ys):
    require(len(xs) == len(ys) and max(abs(x-y) for x, y in zip(xs, ys)) < 1e-12, "optical data")


def noiseless(library, data, n):
    def pick(x):
        def cost(i):
            y = library[i][:n]
            return math.fsum(v - w*math.log(v) for w, v in zip(x, y))
        return min(range(110), key=cost)
    assigned = [pick(x[:n]) for x in data]
    good = [i == assigned[i] for i in range(1, 109)]
    side = [assigned[i] not in [0, 109] and (assigned[i] <= 54) == (i <= 54) for i in range(1, 109)]
    return dict(edit_correct=sum(good), source_correct=sum(side),
                missed_edits=sum(k in [0, 109] for k in assigned[1:109]),
                clean_false_alarms=sum(assigned[i] not in [0, 109] for i in [0, 109]),
                weakest_label=good.index(min(good))+1, weakest_correct=int(min(good)),
                nearest_pair_correct=[int(good[14]), int(good[20])])


def check_wave():
    presets = [(7, 80), (9, 80), (11, 80), (13, 80), (13, 79), (13, 81), (15, 80)]
    inputs = {k: orders(*k) for k in presets}
    data = json.loads((DATA/"vector.json").read_text("ascii"))
    require(len(data["convergence"]) == len(presets), "sweep size")
    for row, key in zip(data["convergence"], presets):
        require((row["h"], row["height_nm"]) == key, "sweep order")
        model, imbalance = inputs[key]
        close(row["clean_A"], model[0])
        close(row["clean_B"], model[109])
        require(imbalance == row["max_imbalance"], "energy check")
    specs = [(i, j, d, b) for i, j, d in [(13, 13, 80), (13, 13, 79), (13, 13, 81), (7, 9, 80),
                                          (9, 11, 80), (11, 13, 80), (13, 15, 80), (15, 15, 80)]
             for b in [None, 10**7, 10**8, 10**9]]
    scores(data, specs, ["train_h", "test_h", "height_nm", "incident"])
    for row in data["rows"]:
        for count, name in [(2, "axes"), (4, "four"), (8, "eight")]:
            score = row[name]
            if row["incident"] is None:
                test = inputs[row["test_h"], row["height_nm"]][0]
                check = noiseless(inputs[row["train_h"], 80][0], test, count)
                require(all(score[k] == v for k, v in check.items()), "noise-free decoding")
    controls = json.loads((DATA/"wave_controls.json").read_text("ascii"))
    require(len(controls) == 9 and controls["raster_384"] < controls["raster_96"]/10 < 1e-5,
            "raster control")
    require(all(0 <= v < 1e-10 for k, v in controls.items() if not k.startswith("raster")),
            "transfer or analytic control")
    with (DATA/"sweep.csv").open(encoding="ascii", newline="") as f:
        rows = list(csv.DictReader(f))
    targets = [(9, 80., n) for n in [1.001, 1.005, 1.02, 1.05, 1.1, 1.2, 1.4, 1.6]]
    targets += [(9, d, 1.6) for d in [5, 10, 20, 40, 60, 100, 120, 160]]
    targets += [(h, 80., 1.6) for h in [3, 5, 17, 19, 21]]
    require([(int(r["h"]), float(r["height_nm"]), float(r["ridge_n"]), int(r["label"])) for r in rows]
            == [(*key, i) for key in targets for i in [0, 109]], "clean controls")
    for r in rows:
        require(0 <= float(r["max_imbalance"]) < 1e-8, "clean power imbalance")
        if (float(r["ridge_n"]), float(r["height_nm"]), int(r["h"])) == (1.6, 80., 9):
            close([float(r[f"R{i}"]) for i in range(1, 9)], inputs[9, 80][0][int(r["label"])])
    print("Checked 1,540 polarization records, 42 clean controls, 32 conditions and 24 noise-free decodes.")


if __name__ == "__main__":
    check_ideal()
    if "--scalar" not in sys.argv:
        check_wave()
