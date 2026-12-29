#!/bin/sh
# From this directory run lake exe cache get once before the first check.
set -eu
cd "$(dirname "$0")"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
lake env lean --version
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "$(sed -n 's/^rev = "\(.*\)"/\1/p' lakefile.toml)"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp MomentToIntervals.lean Check.lean Replay.lean "$work/"
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
cd "$work"
set -- -j2 -s131072 -DautoImplicit=false -DwarningAsError=true
lean "$@" -o MomentToIntervals.olean MomentToIntervals.lean
lean "$@" Check.lean
lean -j1 -s131072 --run Replay.lean
