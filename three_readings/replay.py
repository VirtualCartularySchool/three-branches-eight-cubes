#!/usr/bin/env python3
"""Run in a fresh extraction. See README_JA.md for the offline archive option."""
from pathlib import Path
from datetime import datetime, timezone, timedelta
from hashlib import sha256
from zipfile import ZipFile
import argparse, os, shlex, subprocess, sys

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--source", type=Path, help="original zip for byte-by-byte comparison")
parser.add_argument("--archives", type=Path, help="directory with upstream NAME.tar.gz files")
parser.add_argument("--no-cache", action="store_true", help="compile upstream dependencies locally")
args = parser.parse_args()
env = dict(os.environ, LEAN_NUM_THREADS="2")
for var in ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_OPTS"]:
    env.pop(var, None)
if (root / ".lake").exists():
    sys.exit("Use a fresh extraction without .lake")
logs = root / "logs"
logs.mkdir(exist_ok=False)
summary = logs / "commands.tsv"
summary.write_text("JST\tlog\texit\tSHA256\tcommand\n")
def digest(path):
    return sha256(path.read_bytes()).hexdigest()

if args.source:
    with ZipFile(args.source) as z:
        files = {root.name + "/" + p.name: p for p in root.iterdir() if p.is_file()}
        if sorted(files) != sorted(z.namelist()) or any(
                z.read(k) != p.read_bytes() for k, p in files.items()):
            sys.exit("source zip differs from working files")
    receipt = f"{digest(args.source)}  {args.source.name}\n"
    (logs / "source.sha256").write_text(receipt)
    print("ZIP byte comparison OK", len(files), receipt.strip(), flush=True)

def run(label, *cmd):
    dt = datetime.now(timezone(timedelta(hours=9))).isoformat(timespec="seconds")
    path = logs / (label + ".log")
    print(dt, shlex.join(cmd), flush=True)
    with path.open("wb") as out:
        r = subprocess.run(cmd, cwd=root, env=env, stdout=out, stderr=subprocess.STDOUT)
    with summary.open("a") as f:
        print(dt, path.name, r.returncode, digest(path), shlex.join(cmd), sep="\t", file=f)
    print(label, "exit", r.returncode, flush=True)
    if r.returncode != 0:
        sys.exit(r.returncode)
    return path.read_text()

setup = ["python3", "setup.py"]
if args.archives:
    setup += ["--archives", str(args.archives.resolve())]
if args.no_cache:
    setup += ["--no-cache"]
run("01_inputs", "sha256sum", "-c", "SHA256SUMS.txt")
run("02_lean", "lean", "--version")
run("03_lake", "lake", "--version")
run("04_setup", *setup)
if (root / ".lake/build/lib/lean/ThreeReadings.olean").exists():
    sys.exit("unexpected prebuilt project module")
run("05_build", "lake", "build", "--wfail")
audit = run("06_audit", "lake", "env", "lean", "-DwarningAsError=true", "Audit.lean")
if "PASS modules=1" not in audit or "projectAxioms=0 forbidden=0" not in audit:
    sys.exit("audit missing")
print(audit.strip().splitlines()[-1], flush=True)
run("07_statements", "lake", "env", "lean", "-DwarningAsError=true", "Statements.lean")
kernel = run("08_kernel", "lake", "env", "leanchecker", "--verbose", "ThreeReadings")
if "replaying ThreeReadings" not in kernel.splitlines():
    sys.exit("kernel replay missing")
run("09_inputs_after", "sha256sum", "-c", "SHA256SUMS.txt")
objects = root / ".lake/build/lib/lean"
with (logs / "objects.sha256").open("w") as out:
    for suffix in ["", ".server", ".private"]:
        p = objects / ("ThreeReadings.olean" + suffix)
        print(digest(p), " " + str(p.relative_to(root)), file=out)
paths = sorted(logs.iterdir())
(logs / "SHA256SUMS.txt").write_text("".join(f"{digest(p)}  {p.name}\n" for p in paths))
print("PASS ThreeReadings", flush=True)
