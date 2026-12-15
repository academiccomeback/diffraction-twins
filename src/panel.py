"""Single isolated fault anywhere in a finite 3 by 3 array of motifs.

Compute all 973 ideal detector signatures by integer arithmetic before
rounding the powers for the simulated photon counts. No periodic boundary
condition is imposed. Only the positions of the motifs are periodic.
"""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
import math
from pathlib import Path

from masks import EXAMPLES, require
from twelfth_certificate import COS

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "results/coupon"
SEED = 20261214
TRIALS = 2048
ORDERS = [(1, 0), (0, 1), (1, 1), (1, -1), (1, 0), (0, 1)]
COS10 = [(4, 0), (1, 1), (-1, 1), (1, -1), (-1, -1), (-4, 0),
         (-1, -1), (1, -1), (-1, 1), (1, 1)]
N = 9
SIDES = EXAMPLES["plane"][1:]
# The response of label l+1 is the fault with source l//486, local site
# (l//9)%54 and repeat l%9. Both rectangles use row-major indexing.
POINTS = [(i % 6 + 12*(r % 3), i//6 + 12*(r//3)) for i in range(54) for r in range(N)]
GRIDS = [[j for j in range(len(POINTS)) if mask[j//N] == '#'] for mask in SIDES]


def directions():
    x = 25 * (math.acos(1/16)/math.tau) - 6
    return [(x, 71*x)] + [(u/d, v/d) for (u, v), d in zip(ORDERS, [12]*4 + [10]*2)]


def channel(u, v, kernel):
    """Each kernel element represents 2 cos at one lag, on a common scale."""
    p = [u*x + v*y for x, y in POINTS]
    modulus = len(kernel)
    scale = kernel[0][0]//2
    all_levels = []
    for base in GRIDS:
        count = Counter(p[j] % modulus for j in base)
        cross = [tuple(sum(n*kernel[(t-q) % modulus][d] for q, n in count.items())
                       for d in range(2)) for t in range(modulus)]
        clean = tuple(sum(count[t]*cross[t][d] for t in count) for d in range(2))
        require(all(z % 2 == 0 for z in clean), "cosine sum")
        a, b = [z//2 for z in clean]
        if not all_levels:
            all_levels.append((a, b))
        else:
            require(all_levels[0] == (a, b), "clean panel equality")
        occupied = set(base)
        for i, t in enumerate(p):
            c, d = cross[t % modulus]
            s = -1 if i in occupied else 1
            all_levels.append((a + scale + s*c, b + s*d))
    return all_levels, scale


def tilted():
    """Exact rational arithmetic for the single-detector comparison.

    With z=exp(i arccos(1/16)), 8(z+1/z)=1. The integer recurrence
    computes 8^i times z^i+z^(-i). Take every 25th term via the same
    recurrence at z^25. All 973 powers then have a common denominator.
    """
    p = [x + 71*y for x, y in POINTS]
    degree = max(p)-min(p)
    a, b = 2, 1
    for _ in range(24):
        a, b = b, b - 64*a
    # H(t) = 8^(25t) (z^(25t)+z^(-25t)).
    h = [2, b]
    for t in range(2, degree+1):
        h.append(b*h[-1] - (h[-2] << 150))
    cos = [n << (75*(degree-t)) for t, n in enumerate(h)]
    unit = 1 << (75*degree)
    values = []
    for base in GRIDS:
        idx = [p[i] for i in base]
        clean = len(base)*unit + sum(cos[abs(x-y)] for x, y in combinations(idx, 2))
        if not values:
            values.append(clean)
        else:
            require(values[0] == clean, "clean tilted equality")
        occupied = set(base)
        for i, site in enumerate(p):
            sign = -1 if i in occupied else 1
            values.append(clean + unit + sign*sum(cos[abs(site-x)] for x in idx))
    ordered = sorted(range(len(values)), key=values.__getitem__)
    delta, i, j = min((values[j]-values[i], i, j) for i, j in zip(ordered, ordered[1:]))
    den = unit * N**2
    require(len(values) == 973 and min(values) > 0 and delta > 0, "single reading")
    require(22852*den < delta*10**9 < 22853*den, "reference gap")
    width = (max(values).bit_length()+7)//8
    digest = sha256()
    for n in values:
        digest.update(n.to_bytes(width, "big"))
    return [x/den for x in values], dict(power_bits=75*degree, bytes_per_numerator=width,
                                        sha256=digest.hexdigest(), pair=[i, j], gap=delta/den)


def table():
    single, receipt = tilted()
    signals = [single]
    for k, direction in enumerate(ORDERS):
        coefs, scale = channel(*direction, COS if k < 4 else COS10)
        factor = math.sqrt(3 if k < 4 else 5)
        signals.append([(a+b*factor)/(scale*N**2) for a, b in coefs])
    require(all(len(col) == 973 and min(col) > 0 for col in signals), "detector powers")
    return [list(z) for z in zip(*signals)], receipt


def score(got):
    import numpy as np
    # Always use the same number of trials per edit, including all nine copies.
    # The last two input groups are the two clean arrays.
    truth = np.arange(1, 973)[:, None]
    pred = got[:972]
    local = (pred-1)//9 == (truth-1)//9
    joint = pred == truth
    counts = joint.sum(axis=1)
    return dict(edits=pred.size, local_correct=int(local.sum()), joint_correct=int(joint.sum()),
                missed_edits=int((pred == 0).sum()), weakest_label=int(counts.argmin())+1,
                weakest_correct=int(counts.min()), clean=got[972:].size,
                false_alarms=int((got[972:] != 0).sum()))


def study():
    import numpy as np
    from coupon_study import classify
    values, receipt = table()
    x = np.array(values)
    f = np.array(directions())
    factors = np.prod(np.sinc(f), axis=1)**2
    results = dict(seed=SEED, trials=TRIALS, tilt=receipt, frequencies=f.tolist(),
                   clean=x[0].tolist(), rows=[])
    for j, (name, cols) in enumerate([("one", [0]), ("four", [1, 2, 3, 4]),
                                        ("six", [1, 2, 3, 4, 5, 6])]):
        candidates = x[:, cols]
        labels = np.arange(973)
        if name == "four":
            # All repeats of one site have identical order data. A forced
            # copy choice uses copy zero as a deterministic tie break.
            labels = np.r_[0, 1:973:9]
        ideal = candidates[labels]
        test = np.vstack((candidates[1:], candidates[:1], candidates[:1]))
        for budget in [None, 10**6, 10**7, 10**8]:
            if budget is None:
                y = test[:, None, :]
            else:
                rng = np.random.default_rng([SEED, 6, j, budget])
                gain = factors[cols] * (budget/np.dot(candidates[0], factors[cols]))
                y = rng.poisson(test[:, None, :]*gain, size=(974, TRIALS, len(cols)))/gain
            # Nearest Chebyshev distance, smallest label in a tie.
            pred = classify(y, ideal, "max", labels)
            record = score(pred)
            if not budget:
                require(record["joint_correct"] == len(labels)-1 and record["local_correct"] == 972
                        and not record["false_alarms"], "noiseless decoding")
            print(name, budget, record["joint_correct"], "/", record["edits"], flush=True)
            results["rows"].append(dict(model=name, expected_clean_count=budget, **record))
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=Path("build/coupon"))
    args = parser.parse_args()
    args.output.mkdir(exist_ok=True, parents=True)
    (args.output/"panel.json").write_text(json.dumps(study(), indent=2)+"\n",
                                         encoding="utf8", newline="\n")
