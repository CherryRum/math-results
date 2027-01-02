"""Rebuild with only the pinned mathlib checkout and its Lake dependencies."""
import os, sys, subprocess, tempfile
from pathlib import Path
root = Path(__file__).resolve().parent
base = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else root
os.chdir(root)
os.environ['ELAN_TOOLCHAIN'] = Path('lean-toolchain').read_text().strip()
os.environ.pop('LEAN_PATH',None)
os.environ.pop('LEAN_SRC_PATH',None)
def read(*argv):
    return subprocess.check_output(argv,cwd=base,text=True).strip()
pin = read('git','-C','.lake/packages/mathlib','rev-parse','HEAD')
if pin != 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842':
    raise SystemExit('Unexpected mathlib revision ' + pin)
paths = [p for p in read('lake','env','printenv','LEAN_PATH').split(os.pathsep)
         if '/.lake/packages/' in p.replace(chr(92),'/')]
print(read('lean','--version'), pin,flush=True)
names = ['ConjectureLab/'+x for x in 'Brocard/Bandwidth Base/PrimeIntervals Base/SquareCounts Legendre/Statement Brocard/Statement Brocard/Fourier Brocard/Phase Brocard/Prefix Brocard/Spill Brocard/SpillSharp'.split()]
names += ['Critical','Wide','Beyond','TwoGrids','Unique','Ray','Quantitative','Rate','SharpRate','Exact','Parameter']
base_src = root / "base"
if not base_src.exists():
    base_src = root.parent / "exterior-samples" / "proofs"
modules = [(base_src,n) for n in names]
modules += [(root/"proofs",n) for n in ['BandControl', 'RecoverSignal', 'TwoNode', 'FoldError', 'Fibres', 'Pair', 'TraceBound', 'Stability', 'RationalCap', 'Readings', 'OuterCap', 'FromReadings', 'DirectBound', 'Contact', 'SlopeFree', 'Planning']]
cmd = ['lean', '-j3', '-s131072', '-DwarningAsError=true']
with tempfile.TemporaryDirectory(prefix='uniform-stability-') as tmp:
    os.environ['LEAN_PATH']=os.pathsep.join([tmp]+paths)
    for src,n in modules:
        obj = Path(tmp,n+'.olean')
        obj.parent.mkdir(parents=True,exist_ok=True)
        print('Building',n,flush=True)
        subprocess.run(cmd+['-R',str(src),'-o',str(obj),str(src/(n+'.lean'))],check=True)
    for case in ['Example.lean','Tight.lean']:
        print('Checking generated example', case, flush=True)
        subprocess.run(cmd+[case],check=True)
    for n in ['ReplayStability']:
        subprocess.run(cmd+['--run','proofs/'+n+'.lean'],check=True)
