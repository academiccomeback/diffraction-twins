#!/usr/bin/env python3
"""Generate Lean data for the recorded job and class cross-check.

Run from any directory. Use --check to check byte identity without writing.
All C++ job labels, the principal counters, and all reported hits are kept.
Rows are sorted to match the mathematical manifest. An orientation number
is a witness for a hit and is verified independently in Lean.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from math import prod
from pathlib import Path
from typing import NamedTuple

ROOT = Path(__file__).resolve().parent.parent
RESULTS = ROOT / "results"
DEST = ROOT / "lean" / "Diffraction" / "Enumeration" / "Records"
INPUTS = ("atlas.json", "boxes55.txt", "rows55.txt", "replay55.txt",
          "sections.txt", "volume56.txt", "volume63.txt", "extended.txt", "compare.txt")
Shape = tuple[int, int, int]


class Key(NamedTuple):
    shape: Shape
    axis: int
    lengths: Shape


class Hit(NamedTuple):
    a: int
    b: int
    sites: int
    owner: int
    orientation: int


class Run(NamedTuple):
    key: Key
    generated: int
    examined: int
    tests: int
    hits: list[Hit]


def require(cond, why):
    if not cond:
        raise ValueError(why)


def packed(text):
    require(set(text) <= {".", "#"}, "invalid characters in mask")
    return sum(1 << i for i, c in enumerate(text) if c == "#")


def orient(s, m, g):
    w, h, d = s
    total = 0
    for i in range(w * h * d):
        x, y, z = i % w, (i // w) % h, i // (w * h)
        if g & 4:
            x = w - 1 - x
        if g & 2:
            y = h - 1 - y
        if g & 1:
            z = d - 1 - z
        if g & 8:
            y, z = z, y
        j = x + w * (y + h * z)
        total |= ((m >> j) & 1) << i
    return total


def owners():
    output = {}
    for k, x in enumerate(json.loads((RESULTS / "atlas.json").read_text("ascii")), 1):
        s = tuple(x["shape"])
        for g in range(16 if s[1] == s[2] else 8):
            item = (s, orient(s, packed(x["on"]), g), orient(s, packed(x["off"]), g))
            require(output.setdefault(item, (k, g))[0] == k, "overlapping atlas classes")
    return output


def read(lookup, *files):
    output = {}
    for filename in files:
        rows = iter((RESULTS / (filename + ".txt")).read_text("ascii").splitlines())
        for line in rows:
            a = line.split()
            if a[0] == "lines":
                s = int(a[1]), int(a[2]), 1
                k = Key(s, {"row": 0, "col": 1}[a[3]], (0, 0, 0))
                x, z, n = map(int, a[4:7])
                y = 0
            elif a[0] == "box":
                s = int(a[1]), int(a[2]), 1
                k = Key(s, 3, (int(a[3]), int(a[4]), 1))
                x, y, z, n = map(int, a[7:11])
            elif a[0] == "case":
                s = tuple(map(int, a[1:4]))
                axis = int(a[4])
                require(-1 <= axis <= 2, "invalid axis")
                k = Key(s, 3 if axis == -1 else axis, tuple(map(int, a[5:8])))
                x, y, z, n = map(int, a[8:12])
            else:
                raise ValueError("unmatched job " + line)
            require(k not in output, "duplicate job " + repr(k))
            hits = []
            for _ in range(n):
                q = next(rows).split()
                if q[0] == "hit":
                    dims = tuple(map(int, q[1:4]))
                else:
                    require(q[0] == "witness", "missing witness")
                    dims = int(q[1]), int(q[2]), 1
                require(dims == s, "wrong witness dimensions")
                count = int(q[-3])
                require(len(q[-2]) == len(q[-1]) == prod(s), "wrong bit count")
                require(q[-2].count("#") == count == q[-1].count("#"), "wrong population")
                first, second = packed(q[-2]), packed(q[-1])
                label, g = lookup[s, first, second]
                hits.append(Hit(first, second, count, label, g))
            output[k] = Run(k, x, y, z, hits)
    return output


def record(t):
    return "⟨" + ",".join(map(str, t)) + "⟩"


def run_text(run):
    s, i, v = run.key
    hits = "[" + ",\n     ".join(map(record, run.hits)) + "]"
    return record((record((record(s), i, record(v))), run.generated, run.examined,
                   run.tests, hits))


def chunks(first, second, controls):
    require(first.keys() == second.keys(), "job-label mismatch between recorded runs")
    require(controls.keys() <= first.keys(), "control with unknown label")
    batch, cost = [], 0
    for key in sorted(first):
        a, b, c = first[key], second[key], controls.get(key)
        weight = 1 + len(a.hits) + len(b.hits) + (len(c.hits) if c else 0)
        if batch and cost + weight > 400:
            yield batch
            batch, cost = [], 0
        extra = "some " + run_text(c) if c else "none"
        batch.append("  " + record((run_text(a), run_text(b), extra)))
        cost += weight
    if batch:
        yield batch


HEAD = """-- Generated by src/enumeration_reports.py. Check with its --check option.
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
noncomputable section
namespace Diffraction.Enumeration.Records
"""
END = "end Diffraction.Enumeration.Records\n"


def modules():
    codes = owners()
    planar = chunks(read(codes, "boxes55", "rows55"), read(codes, "replay55"), {})
    spatial = chunks(read(codes, "sections"), read(codes, "volume56", "volume63", "extended"),
                     read(codes, "compare"))
    imports, groups = [], []
    for title, batches in [("Planar", planar), ("Spatial", spatial)]:
        names = []
        for i, batch in enumerate(batches):
            module = f"{title}{i:02d}"
            name = "rows" + module
            source = "import Diffraction.Enumeration.Record\n\n" + HEAD
            source += f"\ndef {name} : List Row := [\n" + ",\n".join(batch) + "]\n\n"
            source += f"theorem {name}_check : {name}.all Row.check = true := by decide +kernel\n\n"
            yield module, source + END
            imports.append("import Diffraction.Enumeration.Records." + module)
            names.append(name)
        key = title.lower()
        groups.append(f"def {key} := " + " ++ ".join(names))
        proofs = ", ".join(name + "_check" for name in names)
        groups.append(f"theorem {key}_check : {key}.all Row.check = true := by\n"
                      f"  simp only [{key}, List.all_append, {proofs}, Bool.and_self]")
    data = "\n".join(imports) + "\n\n" + HEAD + "\n/- Input files and SHA-256 digests.\n"
    for name in INPUTS:
        data += name + " " + hashlib.sha256((RESULTS / name).read_bytes()).hexdigest() + "\n"
    yield "Data", data + "-/\n\n" + "\n\n".join(groups) + "\n\n" + END


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check without modifying files")
    args = parser.parse_args()
    if not args.check:
        DEST.mkdir(parents=True, exist_ok=True)
    count = 0
    for name, source in modules():
        path = DEST / (name + ".lean")
        data = source.encode("utf8")
        if args.check:
            require(path.is_file() and path.read_bytes() == data, "mismatch in " + str(path))
        else:
            path.write_bytes(data)
        count += 1
    print("Checked" if args.check else "Wrote", count, "Lean report modules.")


if __name__ == "__main__":
    main()

