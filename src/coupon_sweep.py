"""Vary index contrast and thickness for the two pristine coupons.

Also repeat the nominal clean comparison at higher spatial cutoffs. This
is a numerical stability study. The truncation differences are not rigorous
error bounds for the infinite-dimensional Maxwell problem.
"""
import argparse
import csv
from pathlib import Path

from coupon_wave import coupons, response, HEIGHT, RIDGE

CONTRASTS = [1.001, 1.005, 1.02, 1.05, 1.10, 1.20, 1.40, 1.60]
HEIGHTS = [5., 10., 20., 40., 60., 100., 120., 160.]
CUTS = [3, 5, 17, 19, 21]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("build/coupon"))
    a = parser.parse_args()
    a.output.mkdir(exist_ok=True, parents=True)
    spec = [(9, HEIGHT, n) for n in CONTRASTS] + [(9, d, RIDGE) for d in HEIGHTS]
    spec += [(h, HEIGHT, RIDGE) for h in CUTS]
    data = coupons()
    with (a.output/"sweep.csv").open("w", encoding="ascii", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(["h", "height_nm", "ridge_n", "label", "R1", "R2", "R3", "R4",
                         "R5", "R6", "R7", "R8", "specular", "max_imbalance"])
        for h, d, n in spec:
            for k in (0, 109):
                r = response(data[k], h, height=d, ridge=n)
                w = r.mean(axis=0)
                w[-1] = r[:, -1].max()
                writer.writerow([h, d, n, k] + [f"{x:.13e}" for x in w])
                f.flush()
                print(h, d, n, k, "vertical", f"{w[1]:.8e}", flush=True)


if __name__ == "__main__":
    main()
