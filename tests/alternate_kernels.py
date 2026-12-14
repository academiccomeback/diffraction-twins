"""Optional replay of a proof export in a second toolchain.

Run export in the pinned environment after building the Lean project. Run
check against the same directory using an independent Linux checker bundle.
The source, compiled dependencies, and original toolchain remain unchanged.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
TARGETS = tuple("Diffraction." + s for s in (
    "Recovery.theorem2", "Family.theorem3", "Family.theorem4", "Family.theorem5",
    "Continuum.theorem6", "Routing.theorem7", "Recovery.theorem8", "Recovery.theorem9",
    "Returns.result10", "General.theorem11"))
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
TOOLS = {
    "leanchecker": ["--from-export", "principal.ndjson"],
    "nanoda_bin": ["principal.json"],
    "con-ron": ["--verified", "--jobs=2", "principal.ndjson"],
    "con-leche": ["--verified", "--jobs=2", "principal.ndjson"],
    "leanchecker-paranoid": ["--from-export", "principal.ndjson"],
}


def inspect(directory):
    """Check the declaration names, export version and explicit axioms."""
    digest = sha256()
    names = {0: ""}
    axioms = set()
    targets = set()
    with (directory / "principal.ndjson").open("rb") as stream:
        head = next(stream)
        digest.update(head)
        meta = json.loads(head)["meta"]
        if meta["format"]["version"] != "3.1.0" or meta["lean"]["version"] != "4.33.1":
            raise ValueError(meta)
        for line in stream:
            digest.update(line)
            if not line.startswith((b'{"in":', b'{"thm":', b'{"axiom":')):
                continue
            obj = json.loads(line)
            if "in" in obj:
                part = obj.get("str", obj.get("num"))
                parent = names[part["pre"]]
                names[obj["in"]] = (parent + "." if parent else "") + str(
                    part.get("str", part.get("num")))
            elif "axiom" in obj:
                axioms.add(names[obj["axiom"]["name"]])
            else:
                thm = obj["thm"]
                if "value" in thm and names[thm["name"]] in TARGETS:
                    targets.add(names[thm["name"]])
    if targets != set(TARGETS) or axioms != ALLOWED:
        raise ValueError((set(TARGETS) - targets, axioms))
    print("SHA-256", digest.hexdigest(), flush=True)
    print("Explicit axioms", *sorted(axioms))
    for target in TARGETS:
        print("Proof present", target)
    return digest.hexdigest()


def export(directory, exporter):
    directory.mkdir(exist_ok=True, parents=True)
    filename = directory / "principal.ndjson"
    with filename.open("wb") as stream:
        subprocess.run(["lake", "env", exporter.resolve(), "Diffraction", "--", *TARGETS],
                       cwd=ROOT / "lean", stdout=stream, check=True)
    inspect(directory)


def check(directory, bindir):
    config = dict(export_file_path="principal.ndjson", use_stdin=False,
                  permitted_axioms=sorted(ALLOWED), unpermitted_axiom_hard_error=True,
                  nat_extension=True, string_extension=True, num_threads=2,
                  pp_declars=[], pp_to_stdout=False)
    (directory / "principal.json").write_text(json.dumps(config, indent=2), encoding="utf8")
    env = dict(os.environ, LEAN_NUM_THREADS="2", RAYON_NUM_THREADS="2")
    env["PATH"] = str(bindir) + os.pathsep + env.get("PATH", "")
    subprocess.run([bindir / "lean", "--version"], check=True, env=env)
    expected = inspect(directory)
    for name, args in TOOLS.items():
        print("Running", name, *args, flush=True)
        subprocess.run([bindir / name, *args], cwd=directory, env=env, check=True)
        print("Accepted", name, flush=True)
    if inspect(directory) != expected:
        raise RuntimeError("the export changed during replay")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("action", choices=("export", "inspect", "check"))
    p.add_argument("directory", type=Path)
    p.add_argument("--exporter", type=Path, help="lean4export executable built for the project toolchain")
    p.add_argument("--bin", type=Path, help="independent Lean 4.36.0 Linux bin directory")
    opt = p.parse_args()
    if opt.action == "export":
        if not opt.exporter:
            p.error("export requires --exporter")
        export(opt.directory, opt.exporter)
    elif opt.action == "inspect":
        inspect(opt.directory)
    else:
        if not opt.bin:
            p.error("check requires --bin")
        check(opt.directory, opt.bin.resolve())
