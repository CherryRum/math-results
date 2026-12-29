#!/bin/sh
# Run "lake exe cache get" in ../lean-4.33.1 first.
set -eu
cd "$(dirname "$0")"
project="$PWD/../lean-4.33.1"
export ELAN_TOOLCHAIN="$(cat "$project/lean-toolchain")"
test "$(git -C "$project/.lake/packages/mathlib" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:$(cd "$project" && lake env printenv LEAN_PATH)"
id=primes-in-almost-all-intervals-of-length-x-varepsilon-p-0117
key=$(echo "$id" | tr '-' '_')
rev=a74eded11052131fba9681aeb9f07fbc0541e908
mkdir -p "$work/OMAStatements" "$work/OMAReductions"
st=OMAStatements/S_$key
red=OMAReductions/R_${key}_R2
curl --retry 3 -fsSL "https://raw.githubusercontent.com/lefttosolve2/open-math-agents/$rev/statements/$id.lean" -o "$work/$st.lean"
cp "reductions/$id.R2.lean" "$work/$red.lean"
cp "proofs/$id.R2.H1.lean" "$work/FiniteStep.lean"
cp FromFourthLog.lean Combined.lean "$work/"
cd "$work"
python3 - "$st.lean" <<'PY'
import hashlib, pathlib, sys
if hashlib.sha256(pathlib.Path(sys.argv[1]).read_bytes()).hexdigest() != '9d5c23e2ae6f7dd8fba3c307717c78b3e662a3bd32334fdee225c240fad96b60':
    sys.exit("Unexpected statement file")
PY
lean --version
echo "The next warning is from the unmodified upstream question template."
lean -j3 -o "$st.olean" "$st.lean"
for m in "$red" FiniteStep FromFourthLog; do
    lean -j3 -DautoImplicit=false -DwarningAsError=true -o "$m.olean" "$m.lean"
done
lean -j3 -DautoImplicit=false -DwarningAsError=true Combined.lean > audit.log
cat audit.log
python3 - <<'PY'
from pathlib import Path
import re
s = Path("audit.log").read_text()
matches = re.findall(r"'gapMomentToP0117' depends on axioms:\s*\[([^\]]*)\]", s)
if len(matches) != 1 or set(x.strip() for x in matches[0].split(',')) != {'propext', 'Classical.choice', 'Quot.sound'}:
    raise SystemExit("Unexpected axiom report for gapMomentToP0117")
PY
