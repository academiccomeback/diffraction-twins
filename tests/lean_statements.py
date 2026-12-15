"""Match the paper's page guide to types printed by the pinned Lean executable.

From the repository root, after building, pass --live to rerun the queries.
The default check reads the archive and needs only the Python standard library.
"""
import argparse
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
QUERIES = LEAN / "Statements.lean"
INDEX = ROOT / "results/lean/index.txt"
RECORD = ROOT / "results/lean/statements.txt"
# A multiline type or body can itself start at column zero with a fully
# qualified expression. Only a declaration header starts a new response.
HEAD = re.compile(r"^(?=structure |def |abbrev |inductive |@?Diffraction\.[\w.']+(?:\.\{|[ \t]*:))"
                  r"(?:(?:structure|def|abbrev|inductive) |@)?(Diffraction\.[\w.']*[\w']+)(?=\.\{|\s|:)",
                  re.MULTILINE)
TITLE = "Diffraction twins · Selected statements and definitions printed by Lean"


def questions(source=QUERIES):
    names = {}
    pages = []
    title = None
    for line in source.read_text(encoding="utf8").splitlines():
        if line.startswith("-- Page "):
            title = line[3:]
            pages.append(int(title.split()[1]))
        elif line.startswith("#"):
            cmd, name = line.split()
            name = name.lstrip("@")
            if cmd not in ("#check", "#print") or not name.startswith("Diffraction."):
                raise ValueError(line)
            if not title or name in names:
                raise ValueError("Missing page heading or duplicate declaration " + name)
            names[name] = (title, cmd)
    if pages != list(range(2, 31)):
        raise ValueError("Unexpected page sequence " + str(pages))
    return names


def indexed(names, index=INDEX):
    theorems = {s.split("\t")[2] for s in index.read_text(encoding="utf8").splitlines()
                if s.startswith("theorem\t")}
    missing = [n for n, (_, cmd) in names.items() if cmd == "#check" and n not in theorems]
    if missing:
        raise ValueError(f"Missing from kernel dependency index {missing}")


def check_order(names, text):
    matches = list(HEAD.finditer(text))
    found = [m[1] for m in matches]
    if found != list(names):
        for k, (x, y) in enumerate(zip(names, found)):
            if x != y:
                raise ValueError(f"Expected {x} at {k + 1}, found {y}")
        raise ValueError(f"Expected {len(names)} declarations, got {len(matches)}")
    return matches


def format_output(names, output):
    matches = check_order(names, output)
    if not matches or output[:matches[0].start()].strip():
        raise ValueError("Unexpected output before the first declaration")
    lines = [TITLE, "=" * len(TITLE)]
    last = None
    for k, match in enumerate(matches):
        title, _ = names[match[1]]
        if last != title:
            lines.extend(["", "", title, "-" * len(title)])
        end = matches[k+1].start() if k+1 < len(matches) else len(output)
        lines.extend(["", output[match.start():end].rstrip()])
        last = title
    return "\n".join(lines) + "\n"


def live_output(names, cwd=LEAN):
    result = subprocess.run(["lake", "env", "lean", "-j1", "Statements.lean"],
                            capture_output=True, cwd=cwd, text=True, encoding="utf8")
    if result.returncode:
        print(result.stderr)
        print("\n".join(s for s in result.stdout.splitlines() if "error" in s))
        result.check_returncode()
    return format_output(names, result.stdout)


def check(live=False):
    names = questions()
    indexed(names)
    text = RECORD.read_text(encoding="utf8")
    check_order(names, text)
    expected = list(dict.fromkeys(t for t, _ in names.values()))
    if text.splitlines()[0] != TITLE or re.findall(r"^Page [^\n]+", text, re.MULTILINE) != expected:
        raise ValueError("The headings in the statements record do not match Statements.lean")
    if live and text != live_output(names):
        raise ValueError("Freshly printed statements differ from the archive")
    n = sum(item[1] == "#check" for item in names.values())
    print("Live" if live else "Archived", "statements agree with", n, "theorem queries and",
          len(names) - n, "definition queries on", len(expected), "pages.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--live", action="store_true")
    check(p.parse_args().live)
