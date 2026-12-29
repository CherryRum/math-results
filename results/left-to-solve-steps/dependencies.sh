#!/bin/bash
set -eu
cd "$(dirname "$0")"
test -d "$1"
export MATHLIB_CACHE_DIR="$1/cache"
git clone -q --depth 1 --branch v4.33.1 https://github.com/leanprover-community/mathlib4.git "$1/mathlib"
cd "$1/mathlib"
test "$(git rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
lake exe cache get Mathlib.Data.Nat.Squarefree Mathlib.Data.Nat.Totient Mathlib.Algebra.BigOperators.ModEq Mathlib.Tactic.Ring Mathlib.Data.Nat.Prime.Factorial
lake env lean --version
