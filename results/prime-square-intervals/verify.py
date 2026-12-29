"""Compile the Lean sources in dependency order and replay every target in a fresh kernel."""
import argparse
import concurrent.futures as futures
import json
import os
from pathlib import Path
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parent
PIN = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
APPLICATION = {"Hilliard", "PrimeWidth", "Bridge"}


def module_path(name):
    return Path(name.replace(".", "/") + ".olean")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", nargs="?", type=Path, default=ROOT,
                        help="Lake project with Mathlib at the required commit")
    parser.add_argument("--jobs", type=int, default=2, help="Number of simultaneous compiler processes")
    parser.add_argument("--reuse", type=Path,
                        help="Development only. Trust existing build files in this directory.")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    base = args.base.resolve()
    env = os.environ.copy()
    env["ELAN_TOOLCHAIN"] = (ROOT / "lean-toolchain").read_text().strip()
    env.pop("LEAN_PATH", None)

    def query(*cmd):
        return subprocess.check_output(cmd, cwd=base, env=env, text=True).strip()

    if query("git", "-C", ".lake/packages/mathlib", "rev-parse", "HEAD") != PIN:
        raise SystemExit("Mathlib commit mismatch. Check the installation instructions.")
    paths = query("lake", "env", "printenv", "LEAN_PATH").split(os.pathsep)
    packages = [str((base / p).resolve()) for p in paths if ".lake/packages/" in p]
    print(query("lean", "--version"), PIN, flush=True)
    graph = json.loads((ROOT / "graph.json").read_text())
    if not APPLICATION.issubset(graph):
        raise SystemExit("Incomplete graph")

    with tempfile.TemporaryDirectory(prefix="square-intervals-") as tmp:
        dest = (args.reuse or Path(tmp)).resolve()
        env["LEAN_PATH"] = os.pathsep.join([str(dest)] + packages)
        compiler = ["lean", "-j2", "-s131072"]

        def build(name):
            out = dest / module_path(name)
            out.parent.mkdir(exist_ok=True, parents=True)
            source = Path("src") / module_path(name).with_suffix(".lean")
            flags = ["-DmaxHeartbeats=3000000", "-DmaxRecDepth=5000"]
            if name in APPLICATION:
                flags.append("-DwarningAsError=true")
            subprocess.run([*compiler, *flags, "-R", "src", "-o", str(out), str(source)],
                           cwd=ROOT, env=env, check=True)
            return name

        done = {n for n in graph if (dest / module_path(n)).exists()}
        print("sources", len(graph), "prebuilt", len(done), flush=True)
        pending = set(graph) - done
        running = set()
        with futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while pending or running:
                for name in sorted(pending):
                    if len(running) >= args.jobs:
                        break
                    if set(graph[name]) <= done:
                        pending.remove(name)
                        running.add(pool.submit(build, name))
                if not running:
                    raise SystemExit("Missing dependency or cycle in graph.json")
                ready, running = futures.wait(running, return_when=futures.FIRST_COMPLETED)
                for job in ready:
                    name = job.result()
                    done.add(name)
                    print(len(done), name, flush=True)

        subprocess.run([*compiler, "-DwarningAsError=true", "--run", "ReplayAll.lean"],
                       cwd=ROOT, env=env, check=True)
        print("PASS", flush=True)


if __name__ == "__main__":
    main()
