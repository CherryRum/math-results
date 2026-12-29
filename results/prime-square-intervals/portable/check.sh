#!/bin/sh
set -eu
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
src="$here/PrimeWidth.lean"
test -f "$src" || src="$here/../src/PrimeWidth.lean"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp "$src" "$tmp/PrimeWidth.lean"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
export LEAN_PATH="$tmp:$(lake env printenv LEAN_PATH)"
pin=$(git -C .lake/packages/mathlib rev-parse HEAD)
test "$pin" = 0df444a360eaa60ab8c11dca51a86af692955474 || { echo 'Mathlib pin mismatch' >&2; exit 1; }
lean --version
echo "$pin"
cd "$tmp"
lean -DwarningAsError=true -o PrimeWidth.olean PrimeWidth.lean
cat > Audit.lean <<'LEAN'
import PrimeWidth
#print axioms PrimeWidth.count_or_witness
#print axioms PrimeWidth.many_widths
#print axioms PrimeWidth.infinite_of_sparse
#check PrimeWidth.infinite_of_sparse
LEAN
lean -DwarningAsError=true Audit.lean
echo PASS
