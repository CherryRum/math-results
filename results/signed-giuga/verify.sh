#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
project="$(cd "${1:-.}" && pwd)"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
test "$(git -C "$project/.lake/packages/mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
lean --version
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out:$(cd "$project" && lake env printenv LEAN_PATH)"
cd lean
mkdir -p "$out/ConjectureLab/LehmerTotient"
for src in ConjectureLab/LehmerTotient/{Statement,Structure,Separation,TailSieve,Recovery,InverseGraph,PolynomialCenters} Divisor Density Window Transfer Erdos Recover Counting; do
    echo "Checking $src"
    lean -j2 -DwarningAsError=true -s131072 -o "$out/$src.olean" "$src.lean"
done
lean -j2 -s131072 --run Replay.lean
