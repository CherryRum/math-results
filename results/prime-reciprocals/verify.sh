#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:-$here}" && pwd)
cd "$here"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
unset LEAN_PATH LEAN_SRC_PATH
revision=$(git -C "$project/.lake/packages/mathlib" rev-parse HEAD)
test "$revision" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
libs=$(cd "$project" && lake env printenv LEAN_PATH | tr ':' '\n' | grep '/.lake/packages/' | paste -sd: -)
test -n "$libs"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:$libs"
lean --version
echo "Mathlib $revision"
cd proofs
for m in Divisor Density ReciprocalBase Weighted Shift Spacing Family Prefix Decoding Budget Threshold Scale Explicit RationalTarget RationalWindow RealWindow; do
    echo "Compiling $m"
    lean -j2 -s131072 -DwarningAsError=true -o "$work/$m.olean" "$m.lean"
done
lean -j2 -s131072 -DwarningAsError=true --run Replay.lean
