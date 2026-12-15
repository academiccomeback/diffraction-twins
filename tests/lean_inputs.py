"""Cross-check the data transcribed into Lean against the paper's public files.

This checks provenance. The logical conclusions use kernel-checked proofs.
Run from the repository root. All deterministic writers use a new directory,
so the comparison can never overwrite a project input or an existing proof.
"""
from collections import Counter
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
PROOFS = ROOT / "lean/Diffraction"


def run(directory, tool, *options):
    command = [sys.executable, "-B", str(directory / "src" / (tool + ".py")), *options]
    print("Checking", tool, flush=True)
    subprocess.run(command, cwd=directory, check=True)


def row_records():
    expected = Counter()
    for name in ["three_rows.txt", "three_more.txt"]:
        for line in (ROOT / "results" / name).read_text("ascii").splitlines():
            if line.startswith("rowcheck "):
                expected[tuple(map(int, line.split()[1:]))] += 1
    text = (PROOFS / "Family/RowRecord.lean").read_text(encoding="utf8")
    fields = re.findall(r"^  ⟨([0-9]+(?:,[0-9]+){5})⟩", text, re.MULTILINE)
    found = Counter(tuple(map(int, row.split(","))) for row in fields)
    if found != expected or len(found) != 121 or set(found.values()) != {1}:
        raise ValueError("RowRecord disagrees with the original rowcheck records")
    print("Matched 121 widths, gap counts, profile counts and recorded search counters.")


def regenerate():
    writers = ["atlas_certificate", "atlas_returns", "layer_certificate", "sparse_certificate",
               "return82_certificates", "fem_certificates", "transport_reports"]
    with TemporaryDirectory(prefix="twins-inputs-") as work:
        tmp = Path(work)
        (tmp / "src").mkdir()
        for p in (ROOT / "src").glob("*.py"):
            shutil.copyfile(p, tmp / "src" / p.name)
        (tmp / "results").mkdir()
        for p in (ROOT / "results").iterdir():
            if p.is_file():
                shutil.copyfile(p, tmp / "results" / p.name)
        for folder in ["Atlas", "Optics/Checks", "Sparse", "Recovery", "Recovery/Fields", "Twelfth"]:
            (tmp / "lean/Diffraction" / folder).mkdir(parents=True, exist_ok=True)
        for tool in writers:
            run(tmp, tool)
        run(tmp, "twelfth_certificate", "--write")
        files = list((tmp / "lean/Diffraction").rglob("*.lean"))
        changed = []
        for f in files:
            p = f.relative_to(tmp)
            original = ROOT / p
            if not original.is_file() or original.read_bytes() != f.read_bytes():
                changed.append(p.as_posix())
        if changed:
            raise ValueError(f"Generated proof inputs differ: {changed}")
        if len(files) != 240:
            raise ValueError(f"Expected 240 generated sources, found {len(files)}")
        print(f"Reproduced {len(files)} Lean sources byte for byte.")


def main():
    row_records()
    run(ROOT, "enumeration_reports", "--check")
    run(ROOT, "enumeration_checks", "--check")
    run(ROOT, "width_certificates", "--check")
    run(ROOT, "check_volume")
    for tool in ["return_certificate", "double_certificate", "margin_certificate"]:
        run(ROOT, tool)
    regenerate()


if __name__ == "__main__":
    main()
