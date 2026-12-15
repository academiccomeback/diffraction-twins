"""Run the pinned LeanChecker module replay with one process per target.

From the project root, after a complete Lake build:

    python -B tests/lean_modules.py -j 2

Use one worker on machines with limited memory. This is the per-module
check, distinct from tests/lean_fresh.py. We use the stock CLI on leaves.
For a name that would also match submodules, import the pinned checker and
call its replayFromImports function on that exact name. This avoids a
second recursive replay of the submodules. A generated driver contains
no project declaration and never becomes part of the library.
"""
from concurrent.futures import ThreadPoolExecutor
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parents[1]
LEAN=ROOT/"lean"
LIB=LEAN/".lake"/"build"/"lib"/"lean"


def targets():
    mods={"Diffraction"}
    mods.update(".".join(p.relative_to(LEAN).with_suffix("").parts)
                for p in (LEAN/"Diffraction").rglob("*.lean"))
    return sorted(mods)


def object_files():
    return {"Diffraction"} | {".".join(f.relative_to(LIB).with_suffix("").parts)
                            for f in (LIB/"Diffraction").rglob("*.olean")}


def plan():
    todo=targets()
    if not (LIB/"Diffraction.olean").is_file() or set(todo)!=object_files():
        raise RuntimeError("Build the project in a clean checkout before replay.")
    return [(name,i+1<len(todo) and todo[i+1].startswith(name+".")) for i,name in enumerate(todo)]


def driver(name):
    if not re.fullmatch(r"Diffraction(?:\.[A-Za-z][A-Za-z0-9_]*)*",name):
        raise ValueError("unexpected module "+name)
    return ("import LeanChecker\n\n"
            "#eval do\n"
            "  let mod := `"+name+"\n"
            "  replayFromImports mod\n"
            "  IO.println s!\"replaying {mod}\"\n")


def command(name,has_children,folder):
    if not has_children:return ["leanchecker","-v",name]
    temp=Path(folder)/"OneModule.lean"
    temp.write_text(driver(name),encoding="utf8",newline="\n")
    return ["lean","-j1",str(temp)]


def checked(name,code,output,err):
    if code or output.splitlines()!=["replaying "+name] or err.strip():
        raise RuntimeError(f"Module {name}, exit {code}\n{err}\n{output}")
    return output.splitlines()[0]


def run(job):
    name,has_children=job
    with TemporaryDirectory() as folder:
        proc=subprocess.run(command(name,has_children,folder),cwd=LEAN,
                            env=dict(os.environ,LEAN_NUM_THREADS="1"),
                            capture_output=True,text=True,encoding="utf8")
    return checked(name,proc.returncode,proc.stdout,proc.stderr)


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("-j",type=int,default=1,help="concurrent checker processes")
    cli.add_argument("--inside-lake",action="store_true",help=argparse.SUPPRESS)
    args=cli.parse_args()
    if args.j<1:cli.error("use a positive number of processes")
    if not args.inside_lake:
        env=os.environ.copy()
        env.pop("LEAN_PATH",None)
        result=subprocess.run(["lake","env",sys.executable,"-B",str(Path(__file__).resolve()),
                               "--inside-lake","-j",str(args.j)],cwd=LEAN,env=env)
        raise SystemExit(result.returncode)
    jobs=plan()
    with ThreadPoolExecutor(args.j) as pool:
        for record in pool.map(run,jobs):
            print(record,flush=True)


if __name__=="__main__":main()
