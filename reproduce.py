"""Rebuild independent searches in an isolated work directory and compare all records.

With no argument, check the recorded results without compiling anything.
See README.md for estimated run times and dependencies.
"""
from collections import Counter
from pathlib import Path
import argparse
import os
import platform
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
OUT = ROOT / "results"
RUN = ROOT / "build" / "rerun"
CASES = {
    "boxes55":   ("boxes",       "1 55 {j}"),
    "rows55":    ("line_cases",  "55"),
    "replay55":  ("independent", "2 55 {j}"),
    "volume56":  ("independent", "3 56 {j}"),
    "volume63":  ("independent", "3 63 {j} 57"),
    "sections":  ("sections",    "1 72 {j}"),
    "strips":    ("strips",      ""),
    "three_rows":("three_rows",  "8 5 {j}"),
    "margin":    ("margin",      ""),
    "nearby":    ("sections",    "1 72 {j}"),
    "radius":    ("radius",      ""),
    "matched":   ("matched",     ""),
    "compare":   ("independent", "3 72 {j} 60 compare"),
    "extended":  ("independent", "3 72 {j} 64"),
    "three_more":("three_rows",  "11 5 {j} 9"),
}


def execute(command, **kw):
    print(">", *command, flush=True)
    subprocess.run(command, check=True, **kw)


def search(opt):
    RUN.mkdir(parents=True, exist_ok=True)
    portable = opt.portable or platform.machine().lower() not in ("x86_64", "amd64")
    binary = {}
    for tag in opt.cases or CASES:
        name, cmd = CASES[tag]
        key = "extended" if tag == "compare" else tag if tag in ("extended","nearby") else name
        if key not in binary:
            binary[key] = RUN / (key + (".exe" if os.name == "nt" else ""))
            flags = ["-DPORTABLE"] if portable else ["-march=native"]
            if key == "extended":
                flags += ["-DEXTENDED"]
            if key == "nearby":
                flags += ["-DNEARBY"]
            if os.name != "nt":
                flags += ["-pthread"]
            execute([opt.compiler, "-O3", "-std=c++20", "-Wall", "-Wextra"] +
                    flags + [ROOT / "src" / (name + ".cpp"), "-o", binary[key]])
        path = RUN / (tag + ".txt")
        start = time.monotonic()
        if tag in ("radius","matched"):
            sys.path.insert(0, str(ROOT/"src"))
            if tag == "radius":
                from return_audit import native
                native(binary[key],OUT,path)
            else:
                import matched
                import json
                matched.native(binary[key],OUT,path,min(6,opt.jobs))
                report = matched.audit(path, OUT)
                if report != json.loads((OUT/"matched_summary.json").read_text("utf-8")):
                    raise ValueError("matched summary differs")
                print(f"{tag}: all summaries agree, {time.monotonic()-start:.2f} s", flush=True)
                continue
        else:
            with path.open("wb") as out:
                execute([binary[key]] + cmd.format(j=opt.jobs).split(), stdout=out)
        a = Counter(path.read_text("ascii").splitlines())
        b = Counter((OUT / path.name).read_text("ascii").splitlines())
        if a != b:
            raise ValueError(f"{tag}: only in rerun {(a-b).most_common(2)}, "
                             f"only in archive {(b-a).most_common(2)}")
        print(f"{tag}: all {sum(b.values()):,} records agree, "
              f"{time.monotonic()-start:.2f} s", flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("action", nargs="?", default="check",
                    choices=("check", "search", "lean", "cache", "analysis", "demo", "paper", "inputs", "coupon", "wafer"))
    ap.add_argument("--solve", action="store_true", help="include numerical wave solves for coupon or wafer")
    ap.add_argument("--device", type=int, default=0, help="OpenCL device for wafer --solve")
    ap.add_argument("--cases", nargs="+", choices=list(CASES))
    ap.add_argument("-j", "--jobs", type=int, help="worker count, defaults to 2 for Lean and 8 for search")
    ap.add_argument("--single-process", action="store_true",
                    help="use one recursive leanchecker run for the per-module replay")
    ap.add_argument("--fresh", choices=("groups", "whole", "none"), default="groups",
                    help="additional empty-kernel replay after the complete per-module audit")
    ap.add_argument("--compiler", default=os.environ.get("CXX", "clang++"))
    ap.add_argument("--portable", action="store_true", help="disable x86-specific kernels")
    opt = ap.parse_args()
    if opt.solve and opt.action not in ("coupon", "wafer"):
        ap.error("--solve is used with coupon or wafer")
    if opt.jobs is None:
        opt.jobs = min(2 if opt.action in ("lean", "cache", "coupon", "wafer") else 8, os.cpu_count() or 1)
    if not 1 <= opt.jobs <= 32:
        ap.error("choose 1..32 worker threads")
    os.chdir(ROOT)
    def script(path, *args):
        execute([sys.executable, "-B", path, *args])
    if opt.action == "search":
        search(opt)
    elif opt.action in ("lean", "cache"):
        env = dict(os.environ, MATHLIB_NO_CACHE_ON_UPDATE="1")
        env["LEAN_NUM_THREADS"] = str(opt.jobs)
        if os.name == "nt":
            n = int(env.get("GIT_CONFIG_COUNT", "0"))
            env.update({"GIT_CONFIG_COUNT": str(n+1), f"GIT_CONFIG_KEY_{n}": "core.longpaths",
                        f"GIT_CONFIG_VALUE_{n}": "true"})
        def lake(*args):
            execute(["lake", *args], cwd=ROOT/"lean", env=env)
        if opt.action == "cache":
            modules = sorted({s.split()[1] for path in (ROOT/"lean"/"Diffraction").rglob("*.lean")
                              for s in path.read_text("utf-8").splitlines()
                              if s.startswith("import Mathlib.")})
            lake("exe", "cache", "get", *modules)
        else:
            lake("build", "Diffraction")
            lake("env", "lean", "Audit.lean")
            script("tests/lean_index.py", "--live")
            if opt.single_process:
                lake("env", "leanchecker", "-v", "Diffraction")
            else:
                lake("env", sys.executable, "-B", str(ROOT / "tests/lean_modules.py"),
                     "--inside-lake", "-j", str(opt.jobs))
            if opt.fresh == "whole":
                lake("env", "leanchecker", "-v", "--fresh", "Diffraction")
            elif opt.fresh == "groups":
                lake("env", sys.executable, "-B", str(ROOT / "tests/lean_fresh.py"), "run", "all")
    elif opt.action == "inputs":
        script("tests/lean_inputs.py")
    elif opt.action == "coupon":
        script("tests/coupon_replay.py", "-j", str(opt.jobs), *(["--solve"] if opt.solve else []))
    elif opt.action == "wafer":
        script("tests/wafer_replay.py", "-j", str(opt.jobs), "--device", str(opt.device),
               *(["--solve"] if opt.solve else []))
    elif opt.action == "analysis":
        for name in ("measurement", "contacts", "transport", "enclose", "certify"):
            script(f"src/{name}.py")
    elif opt.action == "demo":
        script("src/make_demo.py")
        execute(["node", "tests/engine.cjs"])
        execute(["node", "tests/recovery.cjs", "--full"])
        execute(["node", "tests/inspect.cjs"])
        execute(["node", "tests/wafer.cjs"])
    elif opt.action == "paper":
        script("paper/build.py")
        script("paper/check_pdf.py")
    else:
        script("src/verify.py")
        script("src/certify.py")
        script("src/check_volume.py")
        script("src/changes.py")
        script("src/return_audit.py")
        script("src/nearby.py")
        script("tests/returns.py")
        script("tests/properties.py")
        script("tests/records.py")
        script("tests/matched_kernel.py")
        script("src/twelfth_certificate.py")
        script("tests/coupon_records.py")
        script("tests/panel_records.py")
        script("tests/inspection_tables.py")
        script("tests/wafer_records.py")


if __name__ == "__main__":
    main()
