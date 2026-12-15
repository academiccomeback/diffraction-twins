"""Generate the split points for kernel checking of all depth-two rows.

The splits control resource usage. Theorems in Diffraction.Optics check that
the resulting intervals cover every possible cost, key and multiplier.
"""
from pathlib import Path
from atlas_returns import records

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "lean/Diffraction/Optics/Checks"
ORIENTATIONS = ("", ".turn", ".reflect", ".reflect.turn")


def write(name, text, imports=("Assignments",)):
    p = DEST / (name + ".lean")
    p.parent.mkdir(parents=True, exist_ok=True)
    body = "".join("import Diffraction.Optics." + v + "\n" for v in imports)
    body += """
/-! Exhaustive two-layer tests. Positions count from zero, rows from one. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
namespace Diffraction.Optics.Checks

"""
    body += text.rstrip() + "\n\nend Diffraction.Optics.Checks\n"
    if not p.exists() or p.read_text(encoding="utf8") != body:
        p.write_text(body, encoding="utf8", newline="\n")
    return "Checks." + name


def ordinary(j, r):
    goal = f"theorem checked{j} : (atRow {j}).done = true :=\n  "
    if r == 3:
        return goal + "by decide +kernel\n\n"
    assert r == 4
    text = ""
    deps = []
    for k, tag in enumerate(ORIENTATIONS):
        n = f"case{j}_{k}"
        text += f"private theorem {n} : (atRow {j}){tag}.pair = true := by decide +kernel\n"
        deps.append(n)
    return text + "\n" + goal + "pairs_done " + " ".join(deps) + "\n\n"


def standard(rows):
    files = []
    for r, size in [(3, 7), (4, 2)]:
        seq = [j for j, _, k in rows if k == r]
        for i in range(0, len(seq), size):
            group = seq[i:i+size]
            files.append(write(f"Radius{r}Part{i//size:02d}", "".join(ordinary(j, r) for j in group)))
    return files


def layers():
    return [(j, x['shape'][0]*x['shape'][1], k)
            for j, x, a, b, k, l in records() if x["shape"][2] == 2]


# Load balancing only. The logical endpoints are proved by segment_union.
# The tuple is (layer order, tie rule, edit count) for the 6 x 6 x 2 row.
CUTS = {
    (0, 0, 1): [
        0, 11, 20, 36,
    ],
    (0, 0, 2): [
        0, 254, 330, 401, 471, 515, 586, 620, 628, 684, 722, 761, 796, 829,
        839, 867, 905, 941, 972, 998, 1048, 1199, 1296,
    ],
    (0, 0, 3): [
        0, 291, 332, 400, 405, 440, 473, 479, 512, 517, 549, 553, 582, 587,
        590, 618, 623, 625, 628, 656, 661, 664, 691, 696, 699, 701, 726, 731,
        734, 737, 739, 764, 768, 771, 773, 775, 796, 803, 806, 809, 812, 833,
        838, 840, 843, 845, 846, 848, 849, 850, 871, 876, 879, 881, 883, 885,
        887, 907, 912, 915, 918, 920, 922, 924, 944, 949, 952, 955, 958, 960,
        976, 983, 986, 989, 991, 993, 995, 997, 1012, 1021, 1025, 1028, 1031, 1033,
        1035, 1056, 1063, 1068, 1071, 1127, 1211, 1296,
    ],
    (0, 1, 1): [
        0, 34, 36,
    ],
    (0, 1, 2): [
        0, 702, 1026, 1296,
    ],
    (1, 0, 1): [
        0, 33, 36,
    ],
    (1, 0, 2): [
        0, 363, 541, 660, 795, 884, 981, 1067, 1117, 1136, 1189, 1206, 1263, 1296,
    ],
    (1, 0, 3): [
        0, 404, 548, 628, 700, 768, 810, 850, 887, 939, 957, 990, 1023, 1052,
        1070, 1100, 1120, 1130, 1138, 1145, 1171, 1182, 1198, 1207, 1214, 1219, 1220, 1256,
        1296,
    ],
    (1, 1, 1): [
        0, 31, 36,
    ],
    (1, 1, 2): [
        0, 829, 1144, 1291, 1296,
    ],
}


def cuts(j, n, view, tie, e):
    if j == 146 and view < 2 and e:
        return CUTS[view, tie, e]
    if e < 2:
        return [0, 1 if e == 0 else n]
    if e == 2:
        return [0, n*(n//2), n*n]
    return list(range(0, n*n, n*3)) + [n*n]


def fold(label, proofs):
    if len(proofs) == 1:
        return proofs[0]
    part = len(proofs)//2
    return f'({label} {fold(label, proofs[:part])} {fold(label, proofs[part:])})'


def hard(j, n):
    files = []
    decisions = []
    joins = []
    hooks = []
    for view, tag in enumerate(ORIENTATIONS):
        for tie in range(2):
            obj = f"(atRow {j})" + tag + (".swap" if tie else "")
            pieces = []
            batch = f"six{j}_{view}_{tie}"
            for e in range(4-tie):
                intervals = []
                width = 0
                if view < 2 and tie == e == 0:
                    width = {5: 5, 85: 6, 97: 5, 146: 0}[j]
                points = cuts(j, n, view, tie, e)
                for lo, hi in zip(points, points[1:]):
                    stem = f"{batch}_{e}_{lo}"
                    if width:
                        terms = []
                        for seed in range(1 << width):
                            label = f"{stem}_{seed}"
                            cmd = f"{obj}.window {tie} {e} {lo} {hi} {width} {seed}"
                            decisions.append(f"theorem {label} : {cmd} = true := by decide +kernel\n")
                            terms.append(f"(slab_leaf {label})")
                        intervals.append(f"(segment (by decide +kernel) {fold('slab_union', terms)})")
                    else:
                        cmd = f"{obj}.slice {tie} {e} {lo} {hi}"
                        decisions.append(f"theorem {stem} : {cmd} = true := by decide +kernel\n")
                        intervals.append(f"(segment_leaf {stem})")
                done = f"{batch}_{e}_full"
                joins.append(f"private theorem {done} : Segment {obj} {tie} {e} 0 (keys {obj}.n {e}) :=\n"
                             f"  {fold('segment_union', intervals)}\n")
                pieces.append(done)
            how = "works_two" if tie else "works_three"
            joins.append(f"private theorem {batch}_ready : Works {obj} {tie} :=\n"
                         f"  {how} (by decide +kernel) " + " ".join(pieces) + "\n")
            hooks.append(batch + "_ready")
    for i in range(0, len(decisions), 8):
        name = f"Six{j}Block{i//8:03}"
        files.append(write(name, "".join(decisions[i:i+8])))
    joins.append(f"theorem full{j} : Complete (atRow {j}) :=\n  ⟨" + ", ".join(hooks) + "⟩\n")
    return write(f"Six{j}", "\n".join(joins), ["Windows", *files])


def gather(rows, files):
    ordinary_ids = {j for j, _, k in rows if k in (3, 4)}
    other = [i for i in range(1, 263) if i not in ordinary_ids]
    assert other == [1, 2, 5, 82, 85, 97, 146, 149, 150]
    text = [f"def remaining : List ℕ := {other}\n",
            "def Additional := ∀ j ∈ remaining, Atlas.Covers (Atlas.get j)\n"]
    parts = []
    for start in range(1, 263, 16):
        end = min(start + 16, 263)
        cases = []
        for i in range(start, end):
            if i in other:
                cases.append(f"(one (i:={i}) (extra {i} (by decide)))")
            else:
                cases.append(f"(twinLayer {i} (by decide) (by decide +kernel) (done_ok checked{i}))")
        name = f"through{end-1}"
        argument = "extra" if any(i in other for i in range(start, end)) else "_extra"
        parts.append(f"({name} extra)")
        proof = fold("together", cases).replace("(together ", "(together\n    ")
        text.append(f"private theorem {name} ({argument} : Additional) : Span {start} {end} :=\n  {proof}\n")
    proof = fold("together", parts).replace("(together ", "(together\n    ")
    text.append(f"theorem gathered (extra : Additional) : Span 1 263 :=\n  {proof}")
    write("Aggregate", "\n".join(text), ["Sweep", *files])


if __name__ == "__main__":
    rows = layers()
    gather(rows, standard(rows))
    for j, n, r in rows:
        if r == 6:
            hard(j, n)
