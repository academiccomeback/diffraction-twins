"""Verify the finite-volume numbers on page 9 using integer edge currents.

The data source is the eight checked-in potential tables. No numerical solver
or Lean installation is needed. An undirected edge is processed once and its
current enters the two adjacent node balances with opposite signs.

All conductances have denominator W = D(D+1), where D is the material
contrast. The conductances on a face are harmonic means. The current
residual is measured in units 1/(W*S), for potential denominator S. A
row-wise telescoping sum from a grounded contact and Cauchy-Schwarz give

    sum z^2 <= n^2 * D * energy(z)

for zero boundary errors and n columns. Completing the square therefore
bounds the energy loss by n^2 * D * sum(residual^2). The Lean justification
is in Recovery/VolumeEnergy.lean and its imports.
"""
import csv
from fractions import Fraction
from pathlib import Path
import re

from masks import EXAMPLES, require

ROOT = Path(__file__).resolve().parents[1]
INPUT = ROOT / "lean/Diffraction/Recovery/VolumeFields"
D = 10**6
W = D * (D+1)
S = 2**60
CASES = {("plane", 1): "66154.5", ("plane", 64): "24137.8",
         ("repeater", 1): "52139.9", ("repeater", 32): "52711.4"}


def fields(design, mesh, which):
    shape, amber, teal = EXAMPLES[design]
    w, h, d = shape
    require(d == 1, "two-dimensional trial required")
    n, m = w*mesh, h*mesh
    stem = design.capitalize() + str(mesh) + which
    data = (INPUT / (stem + ".lean")).read_text(encoding="utf8")
    spec = re.findall(r"^def design : Design := ⟨(\d+),(\d+),(\d+),(0x[0-9a-f]+),(\d+)⟩$", data, re.M)
    bits = amber if which == "A" else teal
    mask = sum(2**i for i, b in enumerate(bits) if b == "#")
    require(spec == [(str(w), str(h), str(mesh), hex(mask), str(D))], f"{stem} mask or geometry")
    rows = re.findall(r"^private def r(\d+) : Nat := (0x[0-9a-f]+)$", data, re.M)
    require(len(rows) == m, f"{stem} height")
    values = []
    weights = []
    for j, (k, packed) in enumerate(rows):
        v = int(packed, 16)
        require(k == str(j) and v.bit_length() <= 61*n, f"{stem} row {k}")
        row = [(v >> (61*i)) & (2*S-1) for i in reversed(range(n))]
        require(max(row) <= S, f"{stem} invalid voltage")
        values.extend(row)
        for i in range(n):
            weights.append(W if bits[(j//mesh)*w + i//mesh] == "#" else W//D)
    return stem, data, n, m, values, weights


def verify(design, mesh, which):
    stem, data, n, m, x, weights = fields(design, mesh, which)
    residual = [0] * len(x)
    energy = 0
    for j in range(m):
        first = j*n
        last = first+n-1
        for a, terminal in ((first, 0), (last, S)):
            delta = x[a] - terminal
            current = 2 * weights[a] * delta
            residual[a] += current
            energy += current * delta
        for a in range(first, last+1):
            for b in ((a+1,) if a < last else ()) + ((a+n,) if j+1 < m else ()):
                delta = x[a]-x[b]
                # Form the harmonic mean directly, including unlike phases.
                g, rem = divmod(2*weights[a]*weights[b], weights[a]+weights[b])
                require(rem == 0, "harmonic mean denominator")
                current = g * delta
                residual[a] += current
                residual[b] -= current
                energy += current * delta
    norm = sum(r*r for r in residual)
    claimed = re.findall(r"^theorem checked : Certified design (\d+) (\d+) :=", data, re.M)
    require(claimed == [(str(energy), str(norm))], f"{stem} energy or residual differs")
    upper = Fraction(energy, W*S*S)
    error = Fraction(n*n*D*norm, (W*S)**2)
    require(0 <= error < upper, f"{stem} inconclusive bound")
    return upper-error, upper, len(x)


def main():
    with (ROOT / "results/conductance.csv").open(encoding="utf8", newline="") as f:
        rows = list(csv.DictReader(f))
    total = 0
    for (design, mesh), target in CASES.items():
        lo_a, hi_a, na = verify(design, mesh, "A")
        lo_b, hi_b, nb = verify(design, mesh, "B")
        total += na + nb
        lo, hi = lo_a/hi_b, hi_a/lo_b
        observed = [Fraction(r["ratio"]) for r in rows if r["design"] == design
                    and int(r["mesh"]) == mesh and Fraction(r["epsilon"]) == Fraction(1, D)]
        center, margin = Fraction(target), Fraction(1, 20)
        require(center-margin < lo <= hi < center+margin, f"{design} enclosure misses rounding cell")
        require(len(observed) == 1 and abs(observed[0]-center) < margin,
                f"{design} archived solver estimate rounds differently")
        print(design, "mesh", mesh, "certified ratio to one decimal", target)
    print("Validated eight fields with", total, "cell-center potentials.")


if __name__ == "__main__":
    main()
