#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
project=$(cd "${1:-$here}" && pwd)
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
test "$(cat "$project/lean-toolchain")" = "$ELAN_TOOLCHAIN"
unset LEAN_PATH LEAN_SRC_PATH
version=$(git -C "$project/.lake/packages/mathlib" rev-parse HEAD)
test "$version" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
pkgs=$(cd "$project" && lake env printenv LEAN_PATH | tr ':' '\n' | grep '/.lake/packages/' | paste -sd: -)
test -n "$pkgs"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$here"
shasum -a 256 -c SHA256SUMS
cp proofs/*.lean core.txt "$work/"
cd "$work"
export LEAN_PATH="$work:$pkgs"
lean --version
echo "Mathlib $version"
while read -r name; do
  echo "Compiling $name"
  lean -j2 -s131072 -DwarningAsError=true -o "$name.olean" "$name.lean"
done < core.txt
for name in Obstruction Forward; do
  lean -j2 -s131072 -DwarningAsError=true -o "$name.olean" "$name.lean"
done
lean -j4 -s131072 -Dlinter.all=false -DmaxRecDepth=5000 -DmaxHeartbeats=6000000 -o A111252.olean A111252.lean
lean -j2 -s131072 -DwarningAsError=true -o Scarcity.olean Scarcity.lean
lean -j2 -s131072 --run Replay.lean
