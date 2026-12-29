#!/bin/sh
# Run from the directory with A111252.lean and the pinned Lake manifest.
set -eu
cd "$(dirname "$0")"
lake env lean --version
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$(sed -n 's/^rev = "\(.*\)"/\1/p' lakefile.toml)"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp A111252.lean "$work/"
cp Replay.lean.in "$work/Replay.lean"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
cd "$work"
set -- -s131072 -j4 -Dlinter.all=false
case "$ELAN_TOOLCHAIN" in
  *:v4.36.0) set -- "$@" -DmaxRecDepth=5000 -DmaxHeartbeats=6000000 ;;
esac
lean "$@" -o A111252.olean A111252.lean
echo 'A111252.lean compiled'
lean -s131072 --run Replay.lean
