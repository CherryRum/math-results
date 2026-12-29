"""Compile the source tree in an isolated directory, then replay the target closures."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('project', nargs='?', type=Path, default=root,
                    help='Existing Lake project with the same Mathlib revision')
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


with tempfile.TemporaryDirectory(prefix='lean-check-') as tmp:
    env['LEAN_PATH'] = os.pathsep.join([tmp] + deps)
    cmd = ['lean', '-j2', '-s131072', '-DwarningAsError=true']
    subprocess.run(cmd + ['-DautoImplicit=false', '-R', 'proofs', '-o',
                   Path(tmp) / 'TotientNeighbor.olean', 'proofs/TotientNeighbor.lean'],
                   env=env, check=True)
    print('Built TotientNeighbor', flush=True)
    subprocess.run(cmd + ['--run', 'proofs/ReplayTotientNeighbor.lean'],
                   env=env, check=True)
print('PASS 1 proof module, 1 replay')
