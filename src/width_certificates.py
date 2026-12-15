"""Reproduce the sparse binary polynomial certificates in Diffraction.Family.

Requires Python 3.9 or later with only its standard library. Run
    python src/width_certificates.py --check
to compare Binomial.lean, Trinomial.lean and the 111 Four*.lean files.
The default is also a read-only check. Use --write --directory PATH to
emit the files in a separate directory. The script uses no cached factors
or search logs. The Lean proofs verify the factorizations, irreducibility,
interval coverage, residue classes and search results independently.
"""

import argparse
from collections import Counter
from functools import cache
from math import prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / "lean" / "Diffraction" / "Family"


# Polynomials over F_2 are integers with coefficient i stored at bit i.
def mul(a, b):
    result = 0
    while b:
        bit = b & -b
        result ^= a << (bit.bit_length() - 1)
        b ^= bit
    return result


def divrem(a, b):
    if not b:
        raise ZeroDivisionError("polynomial division by zero")
    quotient = 0
    while a.bit_length() >= b.bit_length():
        power = a.bit_length() - b.bit_length()
        quotient |= 1 << power
        a ^= b << power
    return quotient, a


def mod(a, b):
    if not b:
        raise ZeroDivisionError("polynomial reduction by zero")
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def gcd(a, b):
    while b:
        a, b = b, mod(a, b)
    return a


def inverse(a, p):
    u, v = 1, 0
    while p:
        q, r = divrem(a, p)
        a, p = p, r
        u, v = v, u ^ mul(q, v)
    if a != 1:
        raise ArithmeticError("noninvertible polynomial")
    return u


# Squaring just interleaves zero coefficients.
SQUARE = [sum(((x >> i) & 1) << (2 * i) for i in range(8)) for x in range(256)]


def square(a):
    result = 0
    for i, byte in enumerate(a.to_bytes((a.bit_length() + 7) // 8, "little")):
        result |= SQUARE[byte] << (16 * i)
    return result


def trace_factor(f, k):
    """Split a squarefree product of at least two primes of degree k.

    The trace to F_2 distinguishes two components on some basis vector
    of the quotient ring by linearity and surjectivity of the trace.
    """
    for j in range(1, f.bit_length() - 1):
        x = trace = 1 << j
        for _ in range(k - 1):
            x = mod(square(x), f)
            trace ^= x
        h = gcd(trace, f)
        if h not in (1, f):
            return h
    raise ArithmeticError("no trace split found")


@cache
def primes(f):
    """Repeatedly split off a divisor of X^(2^k) + X, starting at k = 1."""
    x = 2
    for k in range(1, (f.bit_length() - 1) // 2 + 1):
        x = mod(square(x), f)
        h = gcd(x ^ 2, f)
        if h != 1:
            if h == f:
                h = trace_factor(f, k)
            return primes(h) + primes(divrem(f, h)[0])
    return (f,)


def factors(f):
    return sorted(Counter(primes(f)).items())


@cache
def record(p, multiplicity):
    """Pack the degree, multiplicity, prime, reduction hint and inverse.

    The last field witnesses that the product of X^(2^j) + X over
    1 <= j <= floor(deg(p)/2) is a unit modulo p.
    """
    d = p.bit_length() - 1
    hint = divrem(1 << (2 * d), p)[0]
    x, acc = 2, 1
    for _ in range(d // 2):
        x = mod(square(x), p)
        acc = mod(mul(acc, x ^ 2), p)
    inv = inverse(acc, p)
    bits = d + 1
    if d >= 128 or multiplicity >= 128 or max(hint, inv) >= (1 << bits):
        raise ArithmeticError("record field out of bounds")
    payload = p | (hint << bits) | (inv << (2 * bits))
    return d | (multiplicity << 7) | (payload << 14)


def encoded(fs):
    return "[" + ",".join(str(record(p, m)) for p, m in fs) + "]"


def pair(fs):
    general, symmetric = [], []
    for p, m in fs:
        word = bin(p)[2:]
        dest = symmetric if word == word[::-1] else general
        dest.append((p, m))
    return encoded(general), encoded(symmetric)


def join(names):
    if len(names) == 1:
        return names[0]
    i = len(names) // 2
    return f"(Band.join {join(names[:i])} {join(names[i:])})"


def intervals(rows, budget):
    """Split intervals using their numbers of ordered divisor choices."""
    start = cost = 0
    for i, fs in enumerate(rows):
        extra = prod(m + 1 for _, m in fs)
        if cost and cost + extra > budget:
            yield start, i
            start, cost = i, 0
        cost += extra
    yield start, len(rows)


OPTIONS = """set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option Elab.async false
namespace Diffraction.Family.Packed"""


def short_header(number):
    return f"""import Diffraction.Family.Ranges

/-! Verified factor records for the {number}-term cases. Each row lists the
compact records for successive supports. Decoding and the checks are in
`Packed.Splits` and `Packed.Frobenius`. -/

{OPTIONS}

"""


def short_body(rows):
    return ",\n".join("    " + encoded(fs) for fs in rows) + "] (by decide +kernel)\n\n"


def binomial():
    out = [short_header("two")]
    rows = [factors((1 << d) | 1) for d in range(5, 82)]
    names = []
    for a, b in intervals(rows, 400):
        name = f"b{a+5}"
        names.append(name)
        out.append(f"private theorem {name} : Band Binom {a+5} {b+5} :=\n"
                   f"  checkB (a := {a+5}) [\n")
        out.append(short_body(rows[a:b]))
    out.append(f"theorem binomials : Band Binom 5 82 :=\n  {join(names)}\n")
    return "".join(out)


def trinomial():
    out = [short_header("three")]
    groups = []
    for d in range(6, 82):
        rows = [factors((1 << d) | (1 << j) | 1) for j in range(1, d // 2 + 1)]
        names = []
        for a, b in intervals(rows, 105):
            name = f"t{d}_{a+1}"
            names.append(name)
            out.append(f"private theorem {name} : Band (fun j => Recorded 3 {d} j 0)"
                       f" {a+1} {b+1} :=\n  checkT {d} {a+1} [\n")
            out.append(short_body(rows[a:b]))
        groups.append(f"t{d}")
        out.append(f"private theorem t{d} : Band Trinom {d} {d+1} := Band.single\n"
                   f"  {join(names)}\n\n")
    out.append(f"theorem trinomials : Band Trinom 6 82 :=\n  {join(groups)}\n")
    return "".join(out)


# These boundaries are scheduling choices. Every internal cut is checked by
# Band.join and every full degree range by the type of the final theorem.
# For a degree d, the monomial exponents are 0 < j < k < d with j+k <= d.
# A file boundary is the first j assigned to the following module.
FILE_CUTS = {
    66: [14], 68: [14], 69: [9, 11], 70: [8, 16], 71: [10, 17],
    72: [3, 5, 8, 11, 12, 13, 17, 23], 73: [7, 13, 20],
    74: [4, 8, 12, 16, 24], 75: [9, 18], 76: [11, 25], 77: [10, 20],
    78: [6, 9, 15, 19, 31], 79: [7, 16, 26], 80: [5, 9, 13, 18, 26],
    81: [4, 8, 9, 10, 15, 19, 24, 34],
}

# A few large cases need separate declarations for congruence classes
# of the byte-spaced code of the first factor. Each modulus is the final
# endpoint of its partition. The preceding module orders the Lean build.
CELL_FILES = {
    (69, 9, 30): ("Four69A", [0, 12, 25, 37, 44, 54, 59]),
    (71, 11, 30): ("Four69CellF", [0, 10, 18, 19]),
    (72, 12, 30): ("Four66", [0, 6, 11, 15, 21, 26, 31, 38, 43]),
    (73, 13, 30): ("Four71CellC", [0, 12, 23]),
    (74, 14, 30): ("Four72CellH", [0, 12, 23]),
}

# Smaller residue splits are inlined in the module that uses them.
INLINE = {
    (66, 10, 46): 7, (70, 15, 25): 7, (72, 3, 39): 11, (72, 6, 54): 7,
    (72, 9, 42): 7, (72, 12, 48): 7, (72, 15, 39): 7, (72, 18, 36): 7,
    (74, 2, 36): 11, (74, 24, 30): 7, (75, 18, 33): 7, (78, 6, 24): 7,
    (78, 18, 30): 11, (80, 3, 35): 7, (80, 12, 20): 7, (81, 9, 24): 7,
    (81, 9, 36): 11, (81, 12, 33): 7, (81, 21, 30): 7, (81, 24, 33): 7,
}


def support(d, j, k):
    return factors((1 << d) | (1 << k) | (1 << j) | 1)


def cell_files(d, j, k, previous, cuts):
    a, b = pair(support(d, j, k))
    n = cuts[-1]
    names = []
    for index, (start, end) in enumerate(zip(cuts, cuts[1:])):
        module = f"Four{d}Cell{chr(65+index)}"
        out = [f"""import Diffraction.Family.Tiles
import Diffraction.Family.{previous}

/-! A disjoint part of the large affine search. -/
{OPTIONS}.Fast

private def partA := {a}
private def partB := {b}

"""]
        tiles = []
        for i in range(start, end):
            tiles.append(f"tile{i}")
            out.append(f"private theorem tile{i} : Band (CheckedCell {n} {d} {j} {k})"
                       f" {i} {i+1} :=\n  Band.single ⟨partA,partB,by decide +kernel⟩\n\n")
        names.append("verified" + module)
        out.append(f"theorem {names[-1]} : Band (CheckedCell {n} {d} {j} {k})"
                   f" {start} {end} :=\n  {join(tiles)}\n")
        if end == n:
            out.append(f"\ntheorem special{d} : Quad {d} {j} {k} :=\n"
                       f"  tiled (n := {n}) (by decide) {join(names)}\n")
        yield module, "".join(out)
        previous = module


def inline_proof(name, d, j, k, fs, n):
    a, b = pair(fs)
    out = [f"private def {name}A := {a}\nprivate def {name}B := {b}\n\n"]
    names = []
    for i in range(n):
        names.append(f"{name}t{i}")
        out.append(f"private theorem {names[-1]} : Band (Fast.CheckedCell {n} {d} {j} {k})"
                   f" {i} {i+1} :=\n"
                   f"  Band.single ⟨{name}A,{name}B,by decide +kernel⟩\n\n")
    out.append(f"private theorem {name} : Band (Quad {d} {j}) {k} {k+1} :=\n"
               f"  Band.single (Fast.tiled (n := {n}) (by decide) {join(names)})\n\n")
    return "".join(out)


def series(d, j, k, rows):
    method = "Fast.series_ok" if d >= 66 else "series_ok"
    entries = (f"    ({a},{b})" for a, b in map(pair, rows))
    return f"{method} {d} {j} {k} [\n" + ",\n".join(entries) + "] (by decide +kernel)"


def band(name, d, j, k, rows):
    header = f"private theorem {name} : Band (Quad {d} {j}) {k} {k+len(rows)} :=\n  "
    key = d, j, k
    if key in INLINE:
        if len(rows) != 1:
            raise ValueError(f"non-singleton split {key}")
        return inline_proof(name, d, j, k, rows[0], INLINE[key])
    if key in CELL_FILES:
        proof = f"Band.single Fast.special{d}"
        if len(rows) > 1:
            proof = f"Band.join ({proof}) ({series(d, j, k+1, rows[1:])})"
    elif key == (70, 15, 16) and len(rows) > 9:
        # Isolate k = 25 inside this run to permit the residue split.
        left, middle, right = name + "left", "s70_15_25", name + "right"
        return (band(left, d, j, k, rows[:9]) +
                band(middle, d, j, 25, rows[9:10]) +
                band(right, d, j, 26, rows[10:]) +
                header + f"Band.join {left} (Band.join {middle} {right})\n\n")
    else:
        proof = series(d, j, k, rows)
    return header + proof + "\n\n"


def slice_proof(d, j):
    if d == 43:
        budget = 180
    elif d < 64:
        budget = 500
    elif d < 66:
        budget = 400
    else:
        budget = 1100
    rows = [support(d, j, k) for k in range(j + 1, d - j + 1)]
    names = []
    out = []
    for start, end in intervals(rows, budget):
        k = j + 1 + start
        names.append(f"s{d}_{j}_{k}")
        out.append(band(names[-1], d, j, k, rows[start:end]))
    out.append(f"private theorem g{d}_{j} : Band (Slice {d}) {j} {j+1} := Band.single\n"
               f"  {join(names)}\n\n")
    return "".join(out)


def four_header(imports):
    header = "\n".join(f"import Diffraction.Family.{name}" for name in imports)
    return f"""{header}

/-! Four-term supports. Each pair separates general factors from the
self-reciprocal factors. Both parts and every split are checked in Lean. -/

{OPTIONS}

"""


def four_files(d):
    previous = "GroupPass" if d <= 44 else f"Four{d-2}"
    cuts = [1, *FILE_CUTS.get(d, []), (d + 1) // 2]
    names = []
    for index, (start, end) in enumerate(zip(cuts, cuts[1:])):
        last = end == cuts[-1]
        module = f"Four{d}" if last else f"Four{d}{chr(65+index)}"
        imports = []
        for key, (base, limits) in CELL_FILES.items():
            if key[0] == d and start <= key[1] < end:
                for stem, source in cell_files(*key, base, limits):
                    yield stem, source
                imports.append(stem)
        if d >= 66:
            split = any(e == d and start <= j < end for e, j, _ in INLINE)
            imports.append("Tiles" if split else "Fast")
        imports.append(previous)
        out = [four_header(imports)]
        groups = []
        for j in range(start, end):
            groups.append(f"g{d}_{j}")
            out.append(slice_proof(d, j))
        aggregate = last and index > 0
        names.append("checked" + module + ("Last" if aggregate else ""))
        out.append(f"theorem {names[-1]} : Band (Slice {d}) {start} {end} :=\n"
                   f"  {join(groups)}\n")
        if aggregate:
            out.append(f"\ntheorem checkedFour{d} : Group {d} :=\n  {join(names)}\n")
        yield module, "".join(out)
        previous = module


def files():
    yield "Binomial", binomial()
    yield "Trinomial", trinomial()
    for d in range(43, 82):
        yield from four_files(d)


def run(directory, write):
    if write:
        directory.mkdir(parents=True, exist_ok=True)
    generated = set()
    differences = []
    for stem, source in files():
        path = directory / f"{stem}.lean"
        if stem in generated:
            raise ValueError(f"duplicate module {stem}")
        generated.add(stem)
        if write:
            path.write_text(source, encoding="utf-8")
        if not path.is_file():
            differences.append(f"{path} missing")
        elif path.read_text(encoding="utf-8") != source:
            differences.append(f"{path} differs")
    if len(generated) != 113:
        raise RuntimeError(f"unexpected number of modules {len(generated)}")
    for path in directory.glob("Four[0-9]*.lean"):
        if path.stem not in generated:
            differences.append(f"{path} unexpected")
    if differences:
        raise SystemExit("\n".join(differences))
    print(f"Verified {len(generated)} Lean modules including 111 four-term modules.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--check", action="store_true", help="compare sources (default)")
    action.add_argument("--write", action="store_true", help="write generated files")
    parser.add_argument("--directory", type=Path, default=ROOT, help="Lean source directory")
    args = parser.parse_args()
    run(args.directory, args.write)
