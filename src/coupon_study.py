"""Synthetic detector stresses on the 6 x 9 homometric pair.

Separate the thin-screen model, which is the subject of the theorem,
from the finite-thickness wave simulations. Use exactly the same 108
possible single toggles plus the two pristine inputs. Both clean inputs
map to 'clean' in scoring. All Monte Carlo trials use a fixed seed.
"""
import argparse
import csv
import json
from pathlib import Path

import numpy as np
from scipy.spatial.distance import cdist

from masks import require
from coupon_wave import ORDERS, PITCH, PRESETS, coupons
from twelfth_certificate import table, off_grid

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE = ROOT / "results/coupon"
SEED = 20261214
TRIALS = 2048
ORD = np.array(ORDERS[:4])
FORM = np.prod(np.sinc(ORD/12), axis=1)
CLEAN = [0, 109]
EDITED = slice(1, 109)


def nominal():
    """Complex scalar field. Divide by the square form factor for reduced power."""
    masks = coupons()
    f = np.fft.fft2(masks, axes=(1, 2))[:, ORD[:, 0], ORD[:, 1]]
    p = abs(f)**2
    _, levels = table()
    ref = np.array([levels[1], levels[12], levels[13], levels[133]])
    exact = (ref[:, :, 0] + np.sqrt(3)*ref[:, :, 1]).T
    # Order (1,-1) on the lattice uses the same phases as (1,11).
    require(np.max(abs(p[:109] - exact)) < 1e-10, "integer reference")
    require(np.max(abs(p[0] - p[-1])) < 1e-10, "pristine masks")
    powers = np.vstack([exact, exact[0]])
    return f * FORM, powers



def isolated():
    """Isolated motif control. A single continuously placed spot.

    Compute the angular point from exact complex phase steps. It is not
    one of the orders available from the infinite periodic coupon.
    """
    steps = np.array([complex(1292, 1155)/1733, complex(2115, -92)/2117])
    k = np.angle(steps).reshape(1, 2)/(2*np.pi)
    factors = np.prod(np.sinc(k), axis=1)
    raw, den = off_grid()
    ideal = np.array([x / den for x in raw]).reshape(-1, 1)
    f = np.array([np.exp(-2j*np.pi*(np.argwhere(m) @ k.T)).sum() for m in coupons()])
    require(np.max(abs(abs(f)**2 - ideal[:, 0])) < 1e-10, "isolated phases")
    return k, factors, (f*factors)[:, None], ideal


def boundaries(mask):
    """Each exposed unit segment is represented by centre and outward normal."""
    faces = []
    for x, y in np.argwhere(mask):
        for dx, dy in [(1, 0), (-1, 0), (0, 1), (0, -1)]:
            if not mask[x+dx, y+dy]:
                faces.append((x+dx/2, y+dy/2, dx, dy))
    rows = np.array(faces)
    return rows[:, :2], rows[:, 2:]


def disturbed(mask, base, rng, sigma, trials=TRIALS, freqs=ORD/12, forms=FORM):
    """Exact integral of a mask with signed rectangular edge displacements.

    Central 80% of every exposed segment moves by an independent Gaussian
    draw, clipped to +/- 9% of pitch. The 10% guard at each corner prevents
    overlap. Negative displacements subtract strips. This is an explicit
    sensitivity experiment, not a stochastic lithography process model.
    """
    centre, normal = boundaries(mask)
    shift = np.clip(rng.normal(size=(trials, len(centre))) * (sigma/PITCH), -.09, .09)
    out = np.empty((trials, len(freqs)))
    for j, k in enumerate(freqs):
        kn = normal @ k
        kt = normal[:, ::-1] @ k
        constant = .8*np.sinc(.8*kt)*np.exp(-2j*np.pi*(centre @ k))
        depth = shift * kn
        # Integral over z in [0,shift] of exp(-2 pi i k_n z), including sign.
        strips = shift * np.sinc(depth) * np.exp(-1j*np.pi*depth)
        out[:, j] = abs(base[j] + strips @ constant)**2 / forms[j]**2
    return out


def score(pred):
    """Rows 0 and 109 are clean. Rows 1..108 contain a single change."""
    pred = pred.copy()
    pred[pred == 109] = 0
    t = np.arange(1, 109)[:, None]
    edits = pred[EDITED]
    exact = (edits == t).sum(axis=1)
    n = pred.shape[1]
    side = ((edits != 0) & ((edits <= 54) == (t <= 54))).sum()
    worst = int(exact.argmin()) + 1
    return dict(trials_per_input=n, edit_correct=int(exact.sum()), edits=108*n,
                source_correct=int(side), missed_edits=int((edits == 0).sum()),
                clean_false_alarms=int(np.count_nonzero(pred[CLEAN])), clean_count=2*n,
                weakest_label=worst, weakest_correct=int(exact.min()),
                nearest_pair_correct=[int(exact[i-1]) for i in [15, 21]])


def classify(x, library, kind, labels=None):
    """Nearest max-norm or equal-prior Poisson maximum likelihood.

    x and library are in the same units. A common known positive gain
    cancels in the likelihood ordering. Stable ordering breaks exact ties.
    """
    require(x.shape[-1] == library.shape[-1], "channels")
    data = np.ascontiguousarray(x.reshape(-1, x.shape[-1]))
    ids = np.arange(len(library)) if labels is None else labels
    output = np.empty(len(data), dtype=int)
    if kind == "poisson":
        require(library.min() > 0, "positive means")
        log_mu, total = np.log(library).T, library.sum(axis=1)
    for i in range(0, len(data), 2048):
        chunk = data[i:i+2048]
        if kind == "max":
            idx = cdist(chunk, library, metric="chebyshev").argmin(axis=1)
        elif kind == "poisson":
            idx = (chunk @ log_mu - total).argmax(axis=1)
        else:
            raise ValueError(kind)
        output[i:i+len(chunk)] = ids[idx]
    return output.reshape(x.shape[:-1])


def evaluate(observed, library, columns, kind="poisson", labels=None):
    return score(classify(observed[..., :columns], library[:, :columns], kind, labels))


def scalar():
    f, p = nominal()
    direction, factors, single_amp, single = isolated()
    masks = coupons()
    out = dict(seed=SEED, trials=TRIALS, clean=p[0].tolist(),
               form=FORM.tolist(), rows=[])
    require(evaluate(p[:, None, :], p[:109], 2, "max")["edit_correct"] == 108, "noiseless")
    # Each budget is the expected sum in the two clean axial spots.
    # The two extra spots are simultaneous at exactly the same illumination.
    clean = float(np.sum(p[0, :2] * FORM[:2]**2))
    for k, s in enumerate([0., .25, .5, 1., 2., 4.]):
        if s == 0:
            noisy1 = np.broadcast_to(single[:, None, :], (110, TRIALS, 1))
            noisy = np.broadcast_to(p[:, None, :], (110, TRIALS, 4))
        else:
            rng = np.random.default_rng([SEED, 1, k])
            noisy = np.stack([disturbed(m, b, rng, s) for m, b in zip(masks, f)])
            same = np.random.default_rng([SEED, 1, k])
            noisy1 = np.stack([disturbed(m, b, same, s, freqs=direction, forms=factors)
                               for m, b in zip(masks, single_amp)])
        budgets = [0, 10**4, 10**5, 10**6, 10**7, 10**8] if not s else [0, 10**6, 10**7]
        for budget in budgets:
            if budget:
                gain = FORM**2 * (budget/clean)
                rng = np.random.default_rng([SEED, 2, k, budget])
                sample = rng.poisson(noisy*gain)/gain
            else:
                sample = noisy
            row = dict(edge_sigma_nm=s, clean_axial_count=budget or None,
                       axes=evaluate(sample, p[:109], 2, "max"),
                       four=evaluate(sample, p[:109], 4, "max"))
            # Control the expected total number of detected photons by
            # lowering four-spot illumination until its expected clean count
            # equals the axial count. This is a separate Poisson draw.
            library = (p * FORM**2)[:109]
            row["axes_ml"] = evaluate(sample*FORM**2, library, 2)
            row["four_ml"] = evaluate(sample*FORM**2, library, 4)
            if budget:
                reduced_gain = budget/float(library[0].sum())
                rng = np.random.default_rng([SEED, 4, k, budget])
                control = rng.poisson(noisy*FORM**2 * reduced_gain)/reduced_gain
                row["four_equal_count"] = evaluate(control / FORM**2, p[:109], 4, "max")
                row["four_ml_equal_count"] = evaluate(control, library, 4)
            if budget:
                rng = np.random.default_rng([SEED, 5, k, budget])
                gain1 = budget/single[0, 0]
                sample1 = rng.poisson(noisy1*gain1)/gain1
            else:
                sample1 = noisy1
            row["isolated_single"] = evaluate(sample1, single[:109], 1, "max")
            out["rows"].append(row)
    return out


def read_orders(folder, h, height):
    name = folder / f"orders_{h}_{height}.csv"
    with name.open(encoding="ascii", newline="") as f:
        rdr = csv.reader(f)
        header = next(rdr)
        require(header == ["label", "polarization"] + [f"R{j}" for j in range(1, 9)]
                + ["specular", "imbalance"], "wave header")
        rows = list(rdr)
    require([(int(r[0]), r[1]) for r in rows] ==
            [(i, pol) for i in range(110) for pol in "xy"], "wave ordering")
    v = np.array([r[2:] for r in rows], float).reshape(110, 2, 10)
    require(v.min() >= 0 and v[:, :, -1].max() < 1e-8, "wave power")
    return v


def vector(folder):
    raw = {(h, d): read_orders(folder, h, d) for h, d in PRESETS}
    avg = {k: a.mean(axis=1)[:, :8] for k, a in raw.items()}
    out = dict(seed=SEED, trials=TRIALS, rows=[], convergence=[])
    for (h, height), f in avg.items():
        out["convergence"].append(dict(h=h, height_nm=height, clean_A=f[0].tolist(),
                                       clean_B=f[-1].tolist(),
                                       max_imbalance=float(raw[h, height][:, :, -1].max())))
    for j, (train_h, test_h, height) in enumerate(
            [(13, 13, 80), (13, 13, 79), (13, 13, 81), (7, 9, 80),
             (9, 11, 80), (11, 13, 80), (13, 15, 80), (15, 15, 80)]):
        lib = avg[train_h, 80]
        test = avg[test_h, height]
        for photons in [0, 10**7, 10**8, 10**9]:
            if photons:
                rng = np.random.default_rng([SEED, 3, j, photons])
                sample = rng.poisson(test[:, None, :]*photons, size=(110, TRIALS, 8))/photons
            else:
                sample = test[:, None, :]
            out["rows"].append(dict(train_h=train_h, test_h=test_h, height_nm=height,
                                    incident=photons or None,
                                    axes=evaluate(sample, lib, 2),
                                    four=evaluate(sample, lib, 4),
                                    eight=evaluate(sample, lib, 8)))
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", choices=["scalar", "vector"])
    parser.add_argument("--from-orders", type=Path, default=ARCHIVE)
    parser.add_argument("--output", type=Path, default=Path("build/coupon"))
    a = parser.parse_args()
    result = scalar() if a.model == "scalar" else vector(a.from_orders)
    a.output.mkdir(parents=True, exist_ok=True)
    path = a.output / (a.model + ".json")
    path.write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8", newline="\n")
    print(path, len(result["rows"]), "conditions")


if __name__ == "__main__":
    main()
