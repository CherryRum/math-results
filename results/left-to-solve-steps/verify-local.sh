#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ "$#" != 1 ]]; then echo 'Usage: bash verify-local.sh /path/to/mathlib' >&2; exit 2; fi
base="$(cd "$1" && pwd)"
test "$(git -C "$base" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
lean --version
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:$(cd "$base" && lake env printenv LEAN_PATH)"
mkdir -p "$work/OMAReductions"
cp OMAReductions/R_oeis_a339907_R1.lean "$work/OMAReductions/"
cp proofs/oeis-a339907.R1.H1.lean "$work/H1.lean"
cp Replay33.lean "$work/"
cd "$work"
lean -j2 OMAReductions/R_oeis_a339907_R1.lean -o OMAReductions/R_oeis_a339907_R1.olean
lean -s131072 -j1 -o H1.olean H1.lean
lean -s131072 -j2 --run Replay33.lean
