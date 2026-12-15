"""Produce sorted separation witnesses for atlas rows 2, 149 and 150.

The integer product records one linear projection of the lags. It has
aliases. Every alias is retained and submitted to a full lag comparison.
"""
from itertools import combinations
from pathlib import Path
from atlas_returns import records
from atlas_certificate import natlist
from return_certificate import merge

OUT = Path(__file__).resolve().parents[1] / "lean/Diffraction/Sparse"


def catalog(n, a, b):
    keys, links = {}, []
    for f, m in enumerate((a, b)):
        r = int(format(m, f"0{n}b")[::-1], 2)
        for h in range(4):
            for changes in combinations(range(n), h):
                x = m ^ sum(1 << i for i in changes)
                y = r ^ sum(1 << (n-1-i) for i in changes)
                i, j, k = changes + (127,)*(3-h)
                word = i + (j << 7) + (k << 14) + (f << 21)
                if x*y in keys:
                    old, left = keys[x*y]
                    assert f and old < (1 << 21)
                    links.append((left, x))
                else:
                    keys[x*y] = (word, x)
    return sorted((k,v[0]) for k,v in keys.items()), sorted(links, key=lambda p: p[1])


def output(j, n, a, b):
    tab, pairs = catalog(n, a, b)
    end = 1 << (2*n)
    head = ["/-! Sorted product witnesses and all projected ties for this row. -/",
            "set_option autoImplicit false", "set_option maxRecDepth 32768",
            "set_option maxHeartbeats 0", "namespace Diffraction.Sparse", "open Atlas", ""]
    common = f"Inputs{j}"
    prefix = ["import Diffraction.Sparse.Catalog", "import Diffraction.Atlas.Entries", ""]
    data = [f"def case{j} : Entry := entries[{j-1}]?.getD",
            "  ⟨0,⟨0,0,0⟩,0,0,0,0,0,0,0,0,0,0,false,false,0⟩", "",
            f"def ties{j} : List (ℕ × ℕ) :=\n  " + natlist(pairs)]
    tail = ["", "end Diffraction.Sparse", ""]
    yield common, prefix + head + data + tail
    files, chunks = [], []
    width = 432 * 36
    for first in range(0, len(tab), width):
        name = f"Part{j}Batch{first//width:02}"
        files.append(f"import Diffraction.Sparse.{name}")
        out = [f"import Diffraction.Sparse.{common}", ""] + head
        sections = []
        for k in range(first, min(len(tab), first+width), 432):
            stop = min(len(tab), k+432)
            upper = tab[stop][0] if stop < len(tab) else end
            digits = sum(u << (22*i) for i, (_, u) in enumerate(tab[k:stop]))
            part = f"piece{j}_{k}"
            sections.append(part)
            out += [f"private theorem {part} : Catalog case{j} {stop-k} {tab[k][0]} {upper} :=",
                    f"  Catalog.leaf {hex(digits)} (by decide +kernel)"]
        proof = f"chunk{j}at{first}"
        chunks.append(proof)
        out += ["", f"theorem {proof} : Catalog case{j} {stop-first} {tab[first][0]} {upper} :=",
                "  " + merge(sections)]
        yield name, out + tail
    yield f"Case{j}", files + [""] + head + [
        f"theorem values{j} : Catalog case{j} {len(tab)} {tab[0][0]} {end} :=",
        "  " + merge(chunks)] + tail


if __name__ == "__main__":
    for j, row, a, b, r, _ in records():
        if j not in (2, 149, 150):
            continue
        assert r == 3
        for name, lines in output(j, len(row["on"]), a, b):
            file = OUT / f"{name}.lean"
            body = "\n".join(lines)
            if not file.exists() or file.read_text(encoding="utf8") != body:
                file.write_text(body, encoding="utf8", newline="\n")
