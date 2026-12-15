"""Check or repeat the additional lean4lean replay of the archived proof tree.

The 205 modules refer to the source snapshot named in the log. The paper
and later proofs use the larger tree in this package. The root from the
snapshot contained import commands only. Run this script without arguments
to verify the consistency of the group records. To replay them, first build
the pinned snapshot with Lake and pass --lean PATH_TO_SNAPSHOT/lean along
with --replay PATH_TO_LEAN4LEAN. The replay needs a matching binary.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
LOG = ROOT / "results/lean/matched.txt"
COMMIT = "919aba59eaf202e6fc45f8094c442fc950122d93"
CHECKER = "61ff34ddcc852e9cec61a73f3e688b6b2011b78e"
ROOT_DIGEST = "9a0e109378c9e751c35c0a678c2cb1639ab0b7091a7b5456091eea539b970df0"


def require(test, message):
    if not test:
        raise ValueError(message)


def read():
    text = LOG.read_text(encoding="utf8")
    require(COMMIT in text and CHECKER in text and ROOT_DIGEST in text, "wrong snapshot")
    modules = set()
    parts = []
    for line in text.splitlines():
        if not line.startswith("group"):
            continue
        group, status, digest, count, *names = line.split()
        require(re.fullmatch(r"group\d{3}[ab]?", group) and status == "0", "group status")
        require(re.fullmatch("[a-f0-9]{64}", digest) and int(count) > 0, group)
        require(1 <= len(names) <= 8 and all(re.fullmatch(r"Diffraction(?:\.\w+)+", n)
                                            for n in names), group)
        for n in names:
            require(n not in modules, "duplicate module")
            modules.add(n)
        parts.append((group, digest, names))
    require(len(parts) == 28 and len(modules) == 205, "coverage")
    return parts


def check_snapshot(parts, src, exe=None):
    require(sha256((src/"Diffraction.lean").read_bytes()).hexdigest() == ROOT_DIGEST, "root hash")
    wanted = {n for _, _, names in parts for n in names}
    actual = {".".join(p.relative_to(src).with_suffix("").parts)
              for p in (src/"Diffraction").rglob("*.lean")}
    require(wanted == actual, "use a clean checkout of " + COMMIT)
    for group, digest, names in parts:
        data = b"".join((src/Path(*n.split("."))).with_suffix(".lean").read_bytes() for n in names)
        require(sha256(data).hexdigest() == digest, group)
        if exe:
            log = subprocess.check_output(["lake", "env", str(exe), "-v", *names],
                                          cwd=src, text=True, encoding="utf8",
                                          stderr=subprocess.STDOUT)
            require(set(names) <= set(re.findall(r"^replaying (\S+)", log, re.M))
                    and "found a problem" not in log, group)
            print(group, log.splitlines()[-1], flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean", type=Path)
    p.add_argument("--replay", type=Path)
    a = p.parse_args()
    parts = read()
    if a.replay and not a.lean:
        p.error("--replay needs the archived --lean directory")
    if a.lean:
        check_snapshot(parts, a.lean.resolve(), a.replay.resolve() if a.replay else None)
    print("Supplementary lean4lean record, 28 groups of 205 modules total, archived", COMMIT[:8])


if __name__ == "__main__":
    main()
