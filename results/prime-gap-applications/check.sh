#!/bin/sh
# First run lake exe cache get in this directory.
set -eu
cd "$(dirname "$0")"
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
lake env lean --version
test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp GapConsequences.lean Replay.lean "$work/"
export LEAN_PATH="$work:$(lake env printenv LEAN_PATH)"
cd "$work"
lean -j2 -s131072 -DautoImplicit=false -DwarningAsError=true -o GapConsequences.olean GapConsequences.lean
lean -j1 -s131072 --run Replay.lean --standalone
