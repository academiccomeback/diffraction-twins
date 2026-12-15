"""Repeat the random trials or regenerate the periodic coupon simulations."""
import argparse
import csv
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
HERE = ROOT/"build/coupon-rerun"
DATA = ROOT/"results/coupon"
sys.path.insert(0, str(ROOT/"src"))


def run(path, *args):
    cmd = [sys.executable, "-B", str(ROOT/path), *map(str, args)]
    print(">", *cmd, flush=True)
    subprocess.run(cmd, cwd=ROOT, check=True)


def same_results(a, b, key=""):
    # The Monte Carlo draws, counters and labels must agree exactly.
    # Permit last-place variation in the stored floating point constants.
    if isinstance(a, dict) and isinstance(b, dict) and a.keys() == b.keys():
        for k in a:
            same_results(a[k], b[k], f"{key}/{k}")
    elif isinstance(a, list) and isinstance(b, list) and len(a) == len(b):
        for i, x in enumerate(a):
            same_results(x, b[i], f"{key}/{i}")
    elif isinstance(a, float) and isinstance(b, float) and abs(a-b) < 1e-12:
        return
    elif a != b:
        raise ValueError(f"Simulation result differs at {key}. Expected {a}, found {b}")


def compare(name):
    # The wave simulation is numerical. Compare the powers, not CSV formatting.
    with (DATA/name).open(encoding="ascii", newline="") as f:
        a = list(csv.DictReader(f))
    with (HERE/name).open(encoding="ascii", newline="") as f:
        b = list(csv.DictReader(f))
    if not len(a) == len(b) or a[0].keys() != b[0].keys():
        raise ValueError(f"CSV shape differs in {name}")
    errors = []
    for r, s in zip(a, b):
        for k in r:
            if k in ["label", "polarization", "h", "height_nm", "ridge_n", "ridge", "condition"]:
                if r[k] != s[k]:
                    raise ValueError(f"Changed experiment in {name}")
            elif k.endswith("imbalance"):
                if not 0 <= float(s[k]) < 1e-8:
                    raise ValueError(f"Energy residual in {name}")
            else:
                err = abs(float(r[k]) - float(s[k]))
                if not err < 1e-9:
                    raise ValueError(f"Reflected power differs in {name} {k} {err}")
                errors.append(err)
    print(name, "largest power difference", max(errors), flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--solve", action="store_true", help="repeat all grcwa solves, including cutoffs 17–21")
    ap.add_argument("-j", type=int, default=2, help="BLAS thread limit")
    o = ap.parse_args()
    HERE.mkdir(parents=True, exist_ok=True)
    for k in ["MKL_NUM_THREADS", "OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS"]:
        os.environ[k] = str(o.j)
    run("tests/coupon_records.py")
    run("tests/panel_records.py")
    run("src/panel.py", "--output", HERE)
    same_results(*(json.loads((folder/"panel.json").read_text("utf8")) for folder in [DATA, HERE]))
    print("All counters agree for the finite panel.", flush=True)
    for name in ["scalar", "vector"]:
        run("src/coupon_study.py", name, "--output", HERE)
        def get(path):
            return json.loads((path/(name+".json")).read_text("utf8"))
        same_results(get(DATA), get(HERE))
        print("All counters agree for", name, flush=True)
    if o.solve:
        from coupon_wave import PRESETS
        run("tests/wave_controls.py")
        run("src/coupon_sweep.py", "--output", HERE)
        compare("sweep.csv")
        run("src/coupon_materials.py", "--output", HERE)
        compare("materials.csv")
        for h, d in PRESETS:
            run("src/coupon_wave.py", "--h", h, "--height", d, "--output", HERE)
            compare(f"orders_{h}_{d}.csv")


if __name__ == "__main__":
    main()
