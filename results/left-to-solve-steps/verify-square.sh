#!/bin/bash
# Usage: bash verify-square.sh /path/to/mathlib
set -euo pipefail
if [[ "$#" != 1 ]]; then echo 'Supply a Mathlib checkout.' >&2; exit 2; fi
base="$(cd "$1" && pwd)"
cd "$(dirname "$0")"
test "$(git -C "$base" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
lean --version
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:$(cd "$base" && lake env printenv LEAN_PATH)"
mkdir -p "$work/OMAReductions"
cp OMAReductions/R_oeis_a111213_R2.lean "$work/OMAReductions/"
cp reductions/oeis-a111213.R2.H1.R1.lean "$work/OMAReductions/R_oeis_a111213_R2_H1_R1.lean"
cp proofs/oeis-a111213.R2.H1.R1.H1.lean "$work/Step.lean"
cp square/{Bridge,Combined}.lean "$work/"
cd "$work"
for module in OMAReductions/R_oeis_a111213_R2 OMAReductions/R_oeis_a111213_R2_H1_R1 Step Bridge Combined; do
  lean -j2 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
