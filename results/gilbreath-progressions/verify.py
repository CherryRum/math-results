"""Compile the source tree in an isolated directory, then replay the target closures."""
import argparse
import concurrent.futures
import os
import hashlib
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('project', nargs='?', type=Path, default=root,
                    help='Existing Lake project with the same Mathlib revision')
parser.add_argument('--jobs', type=int, default=2)
args = parser.parse_args()
project = args.project.resolve()
os.chdir(root)
env = dict(os.environ)
for key in ('LEAN_PATH', 'LEAN_SRC_PATH'):
    env.pop(key, None)
env['ELAN_TOOLCHAIN'] = Path('lean-toolchain').read_text().strip()


def read(*cmd):
    return subprocess.check_output(cmd, cwd=project, text=True, env=env).strip()


rev = read('git', '-C', '.lake/packages/mathlib', 'rev-parse', 'HEAD')
if rev != 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842':
    raise RuntimeError('Unexpected Mathlib revision ' + rev)
deps = [p for p in read('lake', 'env', 'printenv', 'LEAN_PATH').split(os.pathsep)
        if '/.lake/packages/' in p.replace('\\', '/')]
print(read('lean', '--version'), flush=True)
print('Mathlib', rev, flush=True)


def source(name):
    return Path(name.replace('.', '/') + '.lean')


graph = {}


def add(name):
    if name in graph:
        return
    content = (Path('proofs') / source(name)).read_text(encoding='utf-8')
    imports = re.findall(r'^(?:public |private )?import ([\w.]+)', content, re.M)
    graph[name] = {n for n in imports if n.split('.')[0] not in
                   {'Mathlib', 'Lean', 'Std', 'Init', 'Batteries'}}
    for dependency in sorted(graph[name]):
        add(dependency)


add('Progression')
with tempfile.TemporaryDirectory(prefix='lean-check-') as tmp:
    env['LEAN_PATH'] = os.pathsep.join([tmp] + deps)
    cmd = ['lean', '-j2', '-s131072']

    def build(name):
        file = source(name)
        obj = (Path(tmp) / file).with_suffix('.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        flags = ['-DwarningAsError=true']
        subprocess.run(cmd + flags + ['-R', 'proofs', '-o', obj, Path('proofs') / file],
                       env=env, check=True)
        print(hashlib.sha256((Path('proofs') / file).read_bytes()).hexdigest(), file, flush=True)

    done, active = set(), {}
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while graph or active:
            for n in list(graph):
                if graph[n] <= done:
                    active[pool.submit(build, n)] = n
                    del graph[n]
            if not active:
                raise RuntimeError('Unresolved dependency graph')
            finished, _ = concurrent.futures.wait(active, return_when=concurrent.futures.FIRST_COMPLETED)
            for job in finished:
                job.result()
                done.add(active.pop(job))
    subprocess.run(cmd + ['-DwarningAsError=true', '--run', 'proofs/Replay.lean'],
                   env=env, check=True)
print('PASS', len(done), 'proof modules, 1 replay')
