"""Build or verify a self-contained local research release with a fixed allow-list."""
from hashlib import sha256
from pathlib import Path
import argparse
import re
import zipfile

ROOT = Path(__file__).resolve().parent
STEM = "diffraction-twins"
ARCHIVE = ROOT / "output" / (STEM + ".zip")
MANIFEST = "SHA256SUMS.txt"
PATTERNS = (
    ".gitignore",".gitattributes","CITATION.cff","README.md","REVIEW.md","PROOFS.md","INSPECTION.md","WAFER.md","reproduce.py","release.py",
    "src/*.cl","src/*.hpp","src/*.cpp","src/*.py","tests/*.py","tests/*.cjs",
    "lean/*.lean","lean/lake-manifest.json","lean/lakefile.toml","lean/lean-toolchain",
    "lean/Diffraction/**/*.lean","paper/*.py","paper/*.tex","ui/*.html","ui/*.css",
    "ui/*.js","ui/package.json","results/*.json","results/*.csv","results/*.txt",
    "results/lean/*.txt","results/coupon/*.csv","results/coupon/*.json",
    "results/wafer/*.json","results/wafer/*.csv","results/wafer/protocol.md","results/wafer/refinement.md","results/wafer/sidewalls.md","results/wafer/intact.md","results/wafer/fields.bin","results/wafer/pupil.bin",
    "results/trial_fields.zip","output/experiment.html",
    "output/pdf/diffraction-twins.pdf","output/overview.png",
)


def names():
    files=set()
    for pattern in PATTERNS:
        paths=list(ROOT.glob(pattern))
        if not paths:raise ValueError("missing "+pattern)
        for p in paths:
            if not p.is_file() or p.is_symlink() or p.resolve()!=p:
                raise ValueError("unexpected file "+str(p))
            files.add(p.relative_to(ROOT).as_posix())
    return sorted(files)


def check(manifest,read):
    seen=set()
    for line in manifest.decode("utf8").splitlines():
        h,rel=line.split("  ",1)
        if (not re.fullmatch("[0-9a-f]{64}",h) or rel in seen or ".." in rel.split("/")
                or rel.startswith("/") or ":" in rel or "\\" in rel):
            raise ValueError("bad manifest row")
        if sha256(read(rel)).hexdigest()!=h:raise ValueError("changed file "+rel)
        seen.add(rel)
    if sorted(seen)!=names():raise ValueError("file list differs")
    print("Verified",len(seen),"files by SHA-256")


def pack():
    items={rel:(ROOT/rel).read_bytes() for rel in names()}
    for name,raw in items.items():
        if name.endswith((".pdf",".zip",".png",".bin")):continue
        text=raw.decode("utf8")
        if re.search(r"(?i)(?:[a-z]:[\\/]users[\\/]|sk-[a-z0-9_-]{24,}|[a-z]:[\\/]riemann[ /])", text):
            raise ValueError("check private or machine-specific material in "+name)
    manifest="".join(sha256(raw).hexdigest()+"  "+rel+"\n" for rel,raw in items.items()).encode("utf8")
    items[MANIFEST]=manifest
    ARCHIVE.parent.mkdir(exist_ok=True)
    with zipfile.ZipFile(ARCHIVE,"w") as f:
        for rel,data in items.items():
            info=zipfile.ZipInfo(STEM+"/"+rel,(2026,12,14,0,0,0))
            info.create_system=3
            info.external_attr=0o100644<<16
            method=zipfile.ZIP_STORED if rel.endswith(".zip") else zipfile.ZIP_DEFLATED
            f.writestr(info,data,compress_type=method,compresslevel=7)
    with zipfile.ZipFile(ARCHIVE) as f:
        if f.testzip() is not None or len(f.infolist())!=len(items):raise ValueError("zip integrity")
        check(f.read(STEM+"/"+MANIFEST),lambda path:f.read(STEM+"/"+path))
    (ROOT/MANIFEST).write_bytes(manifest)
    digest=sha256(ARCHIVE.read_bytes()).hexdigest()
    (ARCHIVE.with_suffix(".zip.sha256")).write_bytes((digest+"  "+ARCHIVE.name+"\n").encode("ascii"))
    print(ARCHIVE.name,ARCHIVE.stat().st_size,"bytes",digest)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("action",choices=("pack","verify"),nargs="?",default="verify")
    opt=ap.parse_args()
    if opt.action=="pack":
        pack()
    else:
        check((ROOT/MANIFEST).read_bytes(),lambda p:(ROOT/p).read_bytes())
