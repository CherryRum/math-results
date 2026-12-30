#!/usr/bin/env python3
"""Reconstruct pinned sources and check both P-0117 theorem paths with Lean 4."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile

HERE = Path(__file__).resolve().parent
GRH = "lean/Migrated/lsernau/grh-lean/grh_show_term"
GRH_SHA = "1f197f6826d1d9a1362f88d4c6d3887fdc5f125e692ae253f855c33123472c8f"
TG = "2b3a351b6d48d919680f0fc2f6d2edf83fdf921c"
TG_SHA = "4a6d9798b59964bd0bb4d004bf372eb3dbafd576f808f247d94595fd8cabb58a"
REPOS = [
    ("ga", "CGandGameEngineLearner/goldbach-proofs",
     "612ea94b64c1acaa55b4b4597ef4699a65b6a1f6", GRH),
    ("za", "anthropics/formal-math",
     "6bb031d7ecd6f25331359cd20e5d4333f389da9b", "zeta23"),
]


def check(condition, msg):
    if not condition:
        raise RuntimeError(msg)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def checkout(dest, repo, pin, subtree):
    """Fetch just the pinned subtree. Prefetch blobs in one round trip."""
    def git(*args, data=None):
        return subprocess.run(["git", "-c", "core.autocrlf=false", "-c",
                               "protocol.version=2", *args], input=data, cwd=dest,
                              check=True, stdout=subprocess.PIPE).stdout

    print("Fetching", repo, pin, flush=True)
    dest.mkdir()
    git("init", "-q")
    git("remote", "add", "origin", f"https://github.com/{repo}.git")
    git("config", "remote.origin.promisor", "true")
    git("config", "remote.origin.partialclonefilter", "blob:none")
    git("fetch", "--no-tags", "--filter=blob:none", "--depth=1", "origin", pin)
    tree = git("ls-tree", "-r", pin, "--", subtree)
    blobs = sorted({line.split()[2] for line in tree.splitlines() if line.split()[1] == b"blob"})
    check(blobs, f"Missing subtree {subtree}")
    git("-c", "fetch.negotiationAlgorithm=noop", "fetch", "--quiet", "--no-tags",
        "--no-write-fetch-head", "--no-recurse-submodules", "--filter=blob:none",
        "--stdin", "origin", data=b"\n".join(blobs) + b"\n")
    git("checkout", pin, "--", subtree)


def fetch(work):
    for dest, repo, pin, subtree in REPOS:
        checkout(work / dest, repo, pin, subtree)
    url = "https://codeload.github.com/Tom-MengTong/lean-math-papers/tar.gz/" + TG[:12]
    subprocess.run(["curl", "-fsSL", "--retry", "3", "--output",
                    str(work / "tong.tar.gz"), url], check=True)


def prepare(work):
    grh = work / "ga" / GRH / "src"
    files = sorted(grh.rglob("*.lean"))
    h = hashlib.sha256()
    for f in files:
        h.update(f.relative_to(grh).as_posix().encode() + b"\x00" + f.read_bytes() + b"\x00")
    check(len(files) == 803 and h.hexdigest() == GRH_SHA, "GRH source mismatch")
    print("Matched all 803 GRH source files", flush=True)
    archive = work / "tong.tar.gz"
    check(digest(archive.read_bytes()) == TG_SHA, "Archive SHA-256 mismatch")
    stage = work / "src"
    stage.mkdir()
    modules = json.loads((HERE / "modules.json").read_text(encoding="utf-8"))
    edits = json.loads((HERE / "edits.json").read_text(encoding="utf-8"))
    check(len(modules) == 200 and set(edits) == {m for m in modules if len(modules[m]) == 2},
          "Unexpected inventory")
    with tarfile.open(archive, "r:gz") as tg:
        check(tg.pax_headers.get("comment") == TG, "Wrong archive commit")
        base = "lean-math-papers-" + TG[:12] + "/papers/prime-gaps-07998/"
        for name, hashes in modules.items():
            rel = name + ".lean"
            if name.startswith("Run"):
                raw = (HERE / "src" / rel).read_bytes()
            elif name.startswith("Zeta23/"):
                raw = (work / "za/zeta23" / rel).read_bytes()
            else:
                path = rel if name.startswith("PrimeGaps07998/") else "Integration/" + rel
                raw = tg.extractfile(base + path).read()
            check(digest(raw) == hashes[0], "Original source mismatch in " + rel)
            if name in edits:
                s = raw.decode("utf-8")
                for start, end, replacement in reversed(edits[name]):
                    s = s[:start] + replacement + s[end:]
                raw = s.encode("utf-8")
            check(digest(raw) == hashes[-1], "Final source mismatch in " + rel)
            file = stage / rel
            file.parent.mkdir(exist_ok=True, parents=True)
            file.write_bytes(raw)
    print(f"Matched all {len(modules)} modules, including {len(edits)} adaptations", flush=True)
    for config in (HERE / "project").iterdir():
        if config.is_file():
            shutil.copyfile(config, work / config.name)
    reduction = HERE.parent.parent / "oma" / "reductions" / (
        "primes-in-almost-all-intervals-of-length-x-varepsilon-p-0117.R2.lean")
    expected = "def H2 : Prop :=" + reduction.read_text().split("def H2 : Prop :=")[1].split("\n\n")[0]
    check(expected in (HERE.parent / "H2.lean").read_text(), "H2 disagrees with R2")
    for source in ["P0117.lean", "H2.lean", "ReplayP0117.lean"]:
        shutil.copyfile(HERE.parent / source, stage / source)
    return list(modules)


def build_env(work):
    env = dict(os.environ)
    for key in ("LEAN_PATH", "LEAN_SRC_PATH"):
        env.pop(key, None)
    env["ELAN_TOOLCHAIN"] = (work / "lean-toolchain").read_text().strip()
    subprocess.run(["lean", "--version"], env=env, check=True, cwd=work)
    subprocess.run(["lake", "exe", "cache", "get"], env=env, check=True, cwd=work)
    subprocess.run(["lake", "build", "Main"], env=env, check=True, cwd=work)
    paths = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], env=env,
                                    cwd=work, text=True).strip().split(os.pathsep)
    env["LEAN_PATH"] = os.pathsep.join([str(work / "src")] + [str(work / p) for p in paths if p])
    return env


def compile_modules(stage, modules, env):
    for i, name in enumerate(modules, 1):
        print(f"[{i}/{len(modules)}] {name}", flush=True)
        directory = stage
        depth, budget = 5000, 3000000
        if name.startswith("PrimeGaps07998/"):
            directory, name = stage / "PrimeGaps07998", name.split("/")[-1]
            depth = 6000
        elif name.startswith("Run"):
            depth, budget = 9000, 18000000
        subprocess.run(["lean", "-j1", f"-DmaxRecDepth={depth}", f"-DmaxHeartbeats={budget}",
                        "-o", name + ".olean", name + ".lean"], cwd=directory, env=env, check=True)


def verify(stage, env, audit_only, h2=False):
    lean = ["lean", "-s131072", "-j1"]
    target = "H2" if h2 else "P0117"
    subprocess.run(lean + ["-DwarningAsError=true", "-o", target + ".olean", target + ".lean"],
                   cwd=stage, env=env, check=True)
    flags = (["--h2"] if h2 else []) + (["--audit"] if audit_only else [])
    subprocess.run(lean + ["--run", "ReplayP0117.lean"] + flags,
                   cwd=stage, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True, help="Fresh, empty build directory")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--sources-only", action="store_true", help="Skip all Lean checks")
    mode.add_argument("--audit-only", action="store_true", help="Skip only the extra kernel replay")
    parser.add_argument("--h2", action="store_true", help="Check the R2.H2 estimate as the target")
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(exist_ok=True, parents=True)
    check(not any(work.iterdir()), "Use an empty directory for --work")
    fetch(work)
    modules = prepare(work)
    if args.sources_only:
        return
    env = build_env(work)
    compile_modules(work / "src", modules, env)
    verify(work / "src", env, args.audit_only, args.h2)


if __name__ == "__main__":
    main()
