"""Reproduce the additional fresh-kernel replays.

The principal replay uses tests/lean_modules.py on a clean Lake build.
This file checks the computationally expensive
branches a second way, with an empty environment for each group. Each
temporary Lean file consists solely of imports of unmodified project
modules. No replacement declarations or admitted facts are introduced.

From the repository root, after building, run

    python -B tests/lean_fresh.py list
    python -B tests/lean_fresh.py replay Short
    python -B tests/lean_fresh.py replay all
"""
import argparse
from functools import lru_cache
from hashlib import sha256
import os
from pathlib import Path
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
LOG = ROOT / "results/lean/fresh-current.txt"
MODULES = {".".join(p.relative_to(LEAN).with_suffix("").parts): p
           for p in (LEAN / "Diffraction").rglob("*.lean")}


@lru_cache(None)
def direct(name):
    return tuple(line.split()[1] for line in MODULES[name].read_text(encoding="utf8").splitlines()
                 if line.startswith("import Diffraction."))


def closure(roots):
    todo = list(roots)
    found = set()
    while todo:
        name = todo.pop()
        if name not in found:
            found.add(name)
            todo.extend(direct(name))
    return found


def group_plan():
    """Direct imports by group. All project dependencies are included implicitly."""
    groups = {}
    windows = [(0, 23), (24, 47), (48, 71), (72, 95), (96, 119), (120, 142)]
    for a, b in [(143, 194), (194, 665)]:
        windows.extend((i, min(i + 13, b - 1)) for i in range(a, b, 14))
    for low, high in windows:
        groups[f"Vertical{low:04}to{high:04}"] = [
            f"Diffraction.Enumeration.Checks.Batch{i:04}" for i in range(low, high + 1)]
    for tag, prefix, count in [
            ("Ordinary", "Optics.Checks.Radius", 42),
            ("Hard5", "Optics.Checks.Six5Block", 17),
            ("Hard85", "Optics.Checks.Six85Block", 26),
            ("Hard97", "Optics.Checks.Six97Block", 18),
            ("Hard146", "Optics.Checks.Six146Block", 27),
            ("Short", ("Sparse.Case", "Sparse.Inputs", "Sparse.Part"), 28)]:
        prefixes = (prefix,) if isinstance(prefix, str) else prefix
        groups[tag] = sorted(m for m in MODULES
                             if any(m.startswith("Diffraction." + p) for p in prefixes))
        if len(groups[tag]) != count:
            raise ValueError(f"{tag} input modules changed")
    shots = {m for m in MODULES if m.startswith("Diffraction.Twelfth.")}
    groups["TwoSamples"] = sorted(shots - {d for m in shots for d in direct(m)})
    groups["Diagonals"] = ["Diffraction.FourSamples"]
    groups["OneSample"] = ["Diffraction.OneSample"]
    groups["Pixels"] = ["Diffraction.CellIntegral"]
    groups["Copies"] = ["Diffraction.SixReadings"]
    groups["EvenWidths"] = ["Diffraction.Family.Four80"]
    groups["OddWidths"] = ["Diffraction.Family.Four81"]
    groups["DeepBox"] = ["Diffraction.Atlas.Case82"]
    groups["Conductance"] = ["Diffraction.Recovery.VolumeCertified",
                             "Diffraction.Recovery.VolumeDiagnostics"]
    # The remaining supporting theory can be replayed in one environment.
    # A module joining the outputs of two searches belongs to the full
    # per-module pass. It must not pull the searches back into this group.
    stop = {m for names in groups.values() for m in names}
    stop.update("Diffraction." + name for name in
                ("ArrayOrders", "UniqueFault", "ThinCone", "FaultCone", "Tenths", "PanelGaps"))
    stop.update(m for m in MODULES if m.startswith((
        "Diffraction.Family.Four", "Diffraction.Atlas.Case82.",
        "Diffraction.Recovery.VolumeFields.", "Diffraction.Twelfth.")))

    @lru_cache(None)
    def allowed(m):
        return m not in stop and all(allowed(d) for d in direct(m))

    core = {m for m in MODULES if allowed(m)}
    groups["Support"] = sorted(core - {p for m in core for p in direct(m)})
    for name, roots in groups.items():
        if not roots or not set(roots) <= set(MODULES):
            raise ValueError(f"invalid roots for {name}")
    return groups


@lru_cache(None)
def filehash(module):
    return sha256(MODULES[module].read_bytes()).hexdigest()


def digest(roots):
    """Commit to the wrapper and project sources. External packages are pinned by Lake."""
    material = wrapper(roots)
    for m in sorted(closure(roots)):
        material += (m + "\t" + filehash(m) + "\n").encode("ascii")
    return sha256(material).hexdigest()


def wrapper(roots):
    return "".join("import " + m + "\n" for m in roots).encode("ascii")


def record(name, roots, message):
    if message.strip() != f"replaying {name} with --fresh":
        raise ValueError(f"unexpected replay log for {name}: {message[:150]}")
    return "\t".join((name, str(len(roots)), str(len(closure(roots))), digest(roots), message.strip()))


def check():
    plan = group_plan()
    rows = LOG.read_text(encoding="utf8").splitlines()
    if len(plan) != len(rows):
        raise ValueError("fresh group count differs")
    for (name, roots), row in zip(plan.items(), rows):
        if row != record(name, roots, row.split("\t")[-1]):
            raise ValueError(f"{name} source digest, roots or record differs")
    group_modules = set().union(*(closure(r) for r in plan.values()))
    print("Fresh replay records agree with", len(plan), "groups covering",
          len(group_modules), "different project modules.")
    print("The complete per-module audit also checks", len(set(MODULES) - group_modules),
          "other project modules and the root.")


def replay(name, roots):
    # lake env is used once in main. Make all relative entries absolute
    # before moving to the fresh temporary directory.
    prefixes = [str((LEAN / p).resolve()) for p in os.environ["LEAN_PATH"].split(os.pathsep) if p]
    with tempfile.TemporaryDirectory(prefix="twins-replay-") as directory:
        wd = Path(directory)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([directory, *prefixes]))
        (wd / (name + ".lean")).write_bytes(wrapper(roots))
        subprocess.run(["lean", "-j1", "-o", name + ".olean", name + ".lean"],
                       cwd=wd, env=env, check=True)
        cmd = ["leanchecker", "-v", "--fresh", name]
        print(">", *cmd, flush=True)
        output = subprocess.check_output(cmd, cwd=wd, env=env, text=True, encoding="utf8")
        print(record(name, roots, output), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=["list", "check", "replay", "run"])
    parser.add_argument("targets", nargs="*")
    options = parser.parse_args()
    if options.action == "check":
        check()
    elif options.action == "list":
        for name, roots in group_plan().items():
            print(name, len(roots), "direct imports,", len(closure(roots)), "project modules")
    elif options.action == "replay":
        subprocess.run(["lake", "env", sys.executable, "-B", str(Path(__file__).resolve()),
                        "run", *options.targets], cwd=LEAN, check=True)
    else:
        plan = group_plan()
        selected = list(plan) if options.targets == ["all"] else options.targets
        if not selected or not set(selected) <= set(plan):
            parser.error("select one or more groups, or all")
        for name in selected:
            replay(name, plan[name])
