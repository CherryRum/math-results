"""Rebuild Parity.lean using only Mathlib packages and replay its dependencies."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('project', nargs='?', type=Path, default=root,
                    help='Optional Lake project with the same Mathlib revision')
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
paths = read('lake', 'env', 'printenv', 'LEAN_PATH').split(os.pathsep)
packages = [p for p in paths if '/.lake/packages/' in p.replace(chr(92), '/')]
print(read('lean', '--version'), flush=True)
print('Mathlib', rev, flush=True)

with tempfile.TemporaryDirectory(prefix='lean-check-') as tmp:
    env['LEAN_PATH'] = os.pathsep.join([tmp] + packages)
    cmd = ['lean', '-j2', '-s131072', '-DwarningAsError=true']
    subprocess.run(cmd + ['-DautoImplicit=false', '-R', 'proofs', '-o',
                          Path(tmp) / 'Parity.olean', 'proofs/Parity.lean'],
                   env=env, check=True)
    print('Built Parity', flush=True)
    subprocess.run(cmd + ['--run', 'proofs/ReplayParity.lean'], env=env, check=True)
print('PASS 1 proof module, 1 replay')
