"""Recreate the 26 by 9 two-edit list. The kernel verifies every key."""
import argparse
from itertools import combinations
from pathlib import Path
from masks import EXAMPLES
from return_certificate import BOUND, merge

TARGET = Path(__file__).resolve().parents[1] / "lean/Diffraction/Double/List.lean"


def words():
    for b, mask in enumerate(EXAMPLES["repeater"][1:]):
        one = [1 << (i%26+51*(i//26)) for i in range(234)]
        two = list(reversed(one))
        a, c = (sum(p for p, x in zip(weights, mask) if x == "#") for weights in (one, two))
        for n in range(3):
            if b and n == 0:
                continue
            for edits in combinations(range(234), n):
                x,y = a,c
                for i in edits:
                    x ^= one[i]
                    y ^= two[i]
                i,j = edits + (255,)*(2-n)
                yield (x*y)%BOUND, i + (j << 8) + (b << 16)


def file():
    tab = sorted(words())
    assert len(tab) == 54991
    lines = ["import Diffraction.Double.Check", "",
             "/-! Output of src/double_certificate.py. Each word has two",
             "8-bit edit indices and a source bit. The low word comes first. -/",
             "set_option maxRecDepth 16384", "set_option maxHeartbeats 0",
             "namespace Diffraction.Double", ""]
    blocks = []
    for i in range(0, len(tab), 384):
        j = min(i+384, len(tab))
        hi = BOUND if j == len(tab) else tab[j][0]
        words_in_block = sum(v << (17*t) for t, (_,v) in enumerate(tab[i:j]))
        blocks.append(f"part{i}")
        lines.append(f"private theorem part{i} : Sorted {j-i} {tab[i][0]} {hi} :=")
        lines.append(f"  Sorted.leaf {hex(words_in_block)} (by decide +kernel)")
    lines += ["", f"theorem total : Sorted {len(tab)} {tab[0][0]} {BOUND} :=",
              "  " + merge(blocks).replace("Catalog.", "Sorted."), "", "end Diffraction.Double", ""]
    return "\n".join(lines).encode("utf8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    body = file()
    if args.write:
        TARGET.write_bytes(body)
    if body != TARGET.read_bytes():
        raise ValueError("changed certificate")
    print("Reproduced 54,991 different keys.")
