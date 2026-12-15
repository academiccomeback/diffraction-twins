"""Compare two nominal, lossless ridge indices on the same periodic geometry.

Use a silica-like (1.46) and a silicon-nitride-like (2.00) dielectric. Only the
ridge index changes. Wavelength, substrate, height, incidence and cell pitch
remain at the defaults in coupon_wave. Sources and scope are in INSPECTION.md.
"""
import argparse
import csv
from pathlib import Path
from time import perf_counter

from coupon_wave import BASE, HEIGHT, PITCH, WAVELENGTH, coupons, response
from masks import require

ROOT = Path(__file__).resolve().parents[1]
INDICES = (1.46, 2.0)
CUTOFFS = (9, 13, 17, 19, 21)
CLEAN = (0, 109)
KEYS = ["h", "ridge", "label", "polarization"]
VALUES = [f"R{j}" for j in range(1, 9)] + ["specular", "imbalance"]


def simulate(out):
    require((BASE, HEIGHT, PITCH, WAVELENGTH) == (1.46, 80, 100, 633), "optical settings")
    out.mkdir(parents=True, exist_ok=True)
    start = perf_counter()
    shapes = coupons()
    with (out / "materials.csv").open("w", encoding="ascii", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(KEYS + VALUES)
        for h in CUTOFFS:
            for index in INDICES:
                for label in CLEAN:
                    both = response(shapes[label], h, ridge=index)
                    for pol, row in zip("xy", both):
                        writer.writerow([h, index, label, pol] + [f"{x:.13e}" for x in row])
                    f.flush()
                    print(h, index, label, "R2 in ppm", round(1e6 * both[:, 1].mean(), 5),
                          "elapsed", round(perf_counter() - start, 2), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "build/coupon")
    simulate(parser.parse_args().output)
