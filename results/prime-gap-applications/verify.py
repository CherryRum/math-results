#!/usr/bin/env python3
"""Rebuild the analytic inputs, compile the three applications, then check their dependencies.

Requires the full-4.36.0 directory from the public p0117-v1.0.0 release, either
in the sibling prime-gap-density folder or under the directory given by --p0117.
"""
import argparse
import hashlib
import json
from pathlib import Path
import runpy
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
PIN = "612ea94b64c1acaa55b4b4597ef4699a65b6a1f6"
SCRIPT_SHA = "333281db9b6cec466a8011011cdc238c92bf5f29a1dfa0533f3ce1f4932f0981"


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def stage_extra(work):
    """Extend the pinned partial clone with the additional goldbach-proofs sources."""
    repo = work / "ga"
    modules = json.loads((HERE / "deps/modules.json").read_text(encoding="utf-8"))
    paths = [path for loc, path, _ in modules.values() if loc == "ga"]
    check(len(modules) == 567 and len(paths) == 292, "Unexpected source inventory")

    def git(*args, data=None):
        cmd = ["git", "-c", "core.autocrlf=false", "-c", "protocol.version=2", *args]
        return subprocess.run(cmd, cwd=repo, input=data, check=True, stdout=subprocess.PIPE).stdout

    tree = git("ls-tree", "-r", PIN, "--", "lean")
    index = {line.split(b"\t", 1)[1].decode(): line.split()[2] for line in tree.splitlines()
             if line.split()[1] == b"blob"}
    blobs = sorted({index[path] for path in paths})
    git("-c", "fetch.negotiationAlgorithm=noop", "fetch", "--quiet", "--no-tags",
        "--no-write-fetch-head", "--no-recurse-submodules", "--filter=blob:none",
        "--stdin", "origin", data=b"\n".join(blobs) + b"\n")
    git("checkout", PIN, "--", *paths)
    for name, (loc, path, digest) in modules.items():
        rel = name.replace(".", "/") + ".lean"
        file = repo / path if loc == "ga" else HERE / "deps/src" / rel
        raw = file.read_bytes()
        check(sha(raw) == digest, "Source mismatch for " + name)
        target = work / "src" / rel
        check(not target.exists(), "Duplicate module " + name)
        target.parent.mkdir(exist_ok=True, parents=True)
        target.write_bytes(raw)
    print("Matched all 567 additional modules including 292 pinned upstream files", flush=True)
    for name in ("GapConsequences", "UnderRH", "Linked", "Replay"):
        shutil.copyfile(HERE / (name + ".lean"), work / "src" / (name + ".lean"))
    return list(modules)


def build_extra(stage, modules, env, audit_only):
    lean = ["lean", "-j1", "-s131072"]

    def compile_one(name, flags):
        stem = name.replace(".", "/")
        subprocess.run(lean + flags + ["-o", stem + ".olean", stem + ".lean"],
                       cwd=stage, env=env, check=True)

    for i, name in enumerate(modules, 1):
        print(f"[{i}/{len(modules)}] {name}", flush=True)
        flags = (["-DmaxRecDepth=9000", "-DmaxHeartbeats=18000000"]
                 if name.startswith("Run") else ["-DmaxRecDepth=5000", "-DmaxHeartbeats=3000000"])
        compile_one(name, flags)
    for name in ("GapConsequences", "UnderRH", "Linked"):
        compile_one(name, ["-DwarningAsError=true", "-DautoImplicit=false"])
    subprocess.run(lean + ["--run", "Replay.lean"] + (["--audit"] if audit_only else []),
                   cwd=stage, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="Fresh, empty working directory")
    parser.add_argument("--p0117", type=Path, default=HERE.parent / "prime-gap-density",
                        help="Directory with the full-4.36.0 subdirectory from p0117-v1.0.0")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--sources-only", action="store_true", help="Reconstruct source files only")
    mode.add_argument("--audit-only", action="store_true", help="Skip the additional kernel replay")
    args = parser.parse_args()
    script = args.p0117.resolve() / "full-4.36.0/deps/verify.py"
    check(script.is_file() and sha(script.read_bytes()) == SCRIPT_SHA,
          "Use --p0117 with an extracted copy of P0117-Lean.zip from p0117-v1.0.0")
    base = runpy.run_path(str(script))
    work = args.work.resolve()
    work.mkdir(exist_ok=True, parents=True)
    check(not any(work.iterdir()), "Use a fresh empty working directory")
    base["fetch"](work)
    prior = base["prepare"](work)
    modules = stage_extra(work)
    if args.sources_only:
        return
    env = base["build_env"](work)
    base["compile_modules"](work / "src", prior, env)
    build_extra(work / "src", modules, env, args.audit_only)


if __name__ == "__main__":
    main()
