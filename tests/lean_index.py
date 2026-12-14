"""Check the proof index against the source tree. Optionally regenerate it in Lean."""
from pathlib import Path
import os
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
LOGS = ROOT / "results" / "lean"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def validate(data):
    modules, declarations = set(), {}
    for row in data.splitlines():
        fields = row.split("\t")
        if fields[0] == "module" and len(fields) == 2:
            if fields[1] in modules:
                raise ValueError("duplicate module " + row)
            modules.add(fields[1])
        elif fields[0] == "theorem" and len(fields) == 4:
            _, module, name, deps = fields
            if module not in modules or name in declarations:
                raise ValueError("duplicate or unknown source " + row)
            if deps != "-" and not set(deps.split(",")) <= ALLOWED:
                raise ValueError("unexpected dependency " + row)
            declarations[name] = module
        else:
            raise ValueError("invalid index " + row)
    sources = {"Diffraction"} | {
        ".".join(p.relative_to(LEAN).with_suffix("").parts)
        for p in (LEAN / "Diffraction").rglob("*.lean")
    }
    if modules != sources:
        raise ValueError(f"source/import discrepancy {modules ^ sources}")
    for name in ("Recovery.theorem2", "Family.theorem3", "Family.theorem4",
                 "Family.theorem5", "Continuum.theorem6", "Routing.theorem7",
                 "Recovery.theorem8", "Recovery.theorem9", "General.theorem11",
                 "General.grid_parseval", "General.sampling", "General.decode_correct",
                 "General.area_necessary", "General.one_change_rms",
                 "Returns.result10", "Returns.identify_coordinates",
                 "Returns.certifiedCount", "General.integral_parseval",
                 "Returns.spectra_three", "Returns.spectra_four",
                 "Margin.table", "Margin.sharp_thresholds",
                 "Double.identify", "Double.spectra",
                 "Enumeration.Manifest.coverage", "Enumeration.Manifest.spatial_split",
                 *(f"Continuum.Check.{pair}_{ratio}" for pair in ("plane", "strip", "long", "repeater")
                   for ratio in (1000, 1000000))):
        if "Diffraction." + name not in declarations:
            raise ValueError("missing proof " + name)
    return modules, declarations


def check(live=False):
    data = (LOGS / "index.txt").read_text(encoding="utf8")
    modules, declarations = validate(data)
    if live:
        cmd = ["lake", "env", "lean", "ProofAudit.lean"]
        print(">", *cmd, flush=True)
        current = subprocess.check_output(cmd, cwd=LEAN, env=os.environ, text=True, encoding="utf8")
        validate(current)
        if current != data:
            raise ValueError("the freshly computed dependency index differs")
    else:
        recorded = (LOGS / "modules-current.txt").read_text(encoding="utf8").splitlines()
        if sorted(recorded) != sorted("replaying " + m for m in modules):
            raise ValueError("module replay list differs")
        if (LOGS / "fresh-current.txt").read_text(encoding="utf8").strip() != "replaying Diffraction with --fresh":
            raise ValueError("fresh replay transcript")
        if "Build completed successfully" not in (LOGS / "build-current.txt").read_text(encoding="utf8"):
            raise ValueError("build transcript")
    print("Live" if live else "Archived", "index agrees with", len(modules),
          "modules and", len(declarations), "public theorem entries.")


if __name__ == "__main__":
    check("--live" in sys.argv)
