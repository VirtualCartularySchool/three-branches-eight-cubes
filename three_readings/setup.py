#!/usr/bin/env python3
"""Restore the nine SHA-256-pinned upstream archives into a clean Lake workspace.

Linux, Python >= 3.12, curl, and the full Lean toolchain in lean-toolchain.
No git checkout or update is needed. With --no-cache, Lake builds from source.
With --archives DIR, DIR must contain NAME.tar.gz for each Dependencies.json row.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import subprocess
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parent
PKG = ROOT / ".lake" / "packages"
LOCK = json.loads((ROOT / "Dependencies.json").read_text())
MODULES = [line.split()[-1] for line in (ROOT / "ThreeReadings.lean").read_text().splitlines()
           if line.startswith(("import Mathlib.", "public import Mathlib."))]


def check(args):
    print("+", *args, flush=True)
    subprocess.run(args, cwd=ROOT, check=True)


def install(row, archives):
    name, url, expected = row["name"], row["url"], row["sha256"]
    revision = url.split("/")[-1]
    with tempfile.TemporaryDirectory(dir=PKG) as tmp:
        folder = Path(tmp)
        tar = (archives if archives else folder) / (name + ".tar.gz")
        if not archives:
            subprocess.run(["curl", "--fail", "--location", "--silent", "--show-error",
                            "--retry", "3", "--proto", "=https", url, "-o", str(tar)], check=True)
        with tar.open("rb") as stream:
            got = hashlib.file_digest(stream, "sha256").hexdigest()
        if got != expected:
            raise ValueError(f"{name} SHA-256 mismatch: {got} (expected {expected})")
        unpacked = folder / "unpacked"
        with tarfile.open(tar, "r:gz") as contents:
            contents.extractall(unpacked, filter="data")
        [src] = unpacked.iterdir()
        if not src.is_dir() or not src.name.endswith("-" + revision):
            raise ValueError(f"unexpected archive root for {name}")
        src.rename(PKG / name)
        return f"{name} {revision} SHA-256 {got} OK"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archives", type=Path)
    parser.add_argument("--no-cache", action="store_true")
    args = parser.parse_args()
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, text=True)
    print(version, end="", flush=True)
    if "eb6cafb7290e8bd5f2937522d8d804f58f02bafc" not in version:
        raise ValueError("expected Lean 4.35.0 release commit eb6cafb7290e")
    check(["lake", "--version"])
    PKG.mkdir(parents=True, exist_ok=True)
    if any(PKG.iterdir()):
        raise SystemExit("setup.py expects a fresh source extraction with no dependencies installed.")
    with ThreadPoolExecutor(max_workers=5) as workers:
        for message in workers.map(lambda row: install(row, args.archives), LOCK):
            print(message, flush=True)
    mathlib = PKG / "mathlib"
    pinned = {r["name"]: r["url"].split("/")[-1] for r in LOCK}
    upstream = json.loads((mathlib / "lake-manifest.json").read_text())["packages"]
    if {r["name"]: r["rev"] for r in upstream} != {k:v for k,v in pinned.items() if k != "mathlib"}:
        raise ValueError("Mathlib manifest mismatch")
    if (mathlib / "lean-toolchain").read_text().strip() != (ROOT / "lean-toolchain").read_text().strip():
        raise ValueError("Mathlib toolchain mismatch")
    print("Mathlib upstream manifest and toolchain OK", flush=True)
    if not args.no_cache:
        # Run the upstream cache command inside Mathlib, whose manifest uses git
        # while this project's manifest selects the same sources by local paths.
        links = mathlib / ".lake" / "packages"
        links.mkdir(parents=True, exist_ok=True)
        for row in upstream:
            name = row["name"]
            (links / name).symlink_to(Path("../../..") / name, target_is_directory=True)
        check(["lake", "build", "cache"])
        check(["lake", "env", "sh", "-ec",
               'cd .lake/packages/mathlib && exec .lake/build/bin/cache --repo=leanprover-community/mathlib4 get "$@"',
               "cache", *MODULES])


if __name__ == "__main__":
    main()
