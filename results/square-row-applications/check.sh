#!/bin/sh
# After running "lake exe cache get" in the original Lean 4.36.0 project,
# pass its directory as the first argument. The default path is for repository users.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
base=$(cd "${1:-$here/../prime-width-dyadic/lean-4.36.0}" && pwd)
if [ "$#" -ge 1 ]; then shift; fi
if [ "$#" -gt 1 ] || { [ "$#" -eq 1 ] && [ "$1" != "--audit" ]; }; then
  echo 'Usage: sh check.sh [A111252-project-directory [--audit]]' >&2
  exit 2
fi
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
test "$(cat "$base/lean-toolchain")" = "$ELAN_TOOLCHAIN"
test "$(git -C "$base/.lake/packages/mathlib" rev-parse HEAD)" = fc4f59e577feb1a4956671bc04ac18aaaf8cd842
python3 - "$base/A111252.lean" <<'PY'
from pathlib import Path
import hashlib, sys
if hashlib.sha256(Path(sys.argv[1]).read_bytes()).hexdigest() != "06c861d1e8ddde32d03c7e5a33a8b5aa394e3b01602faaef3d294ab099233ef0":
    raise SystemExit("Use A111252.lean from the Lean 4.36.0 standalone archive for squares-v1.1.0")
PY
lean --version
pkgs=$(cd "$base" && lake env printenv LEAN_PATH | tr ':' '\n' | grep '/.lake/packages/' | paste -sd: -)
test -n "$pkgs"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp "$base/A111252.lean" "$here/Applications.lean" "$here/PairRows.lean" "$here/Replay.lean" "$work/"
export LEAN_PATH="$work:$pkgs"
cd "$work"
lean -s131072 -j4 -Dlinter.all=false -DmaxRecDepth=5000 -DmaxHeartbeats=6000000 -o A111252.olean A111252.lean
for name in Applications PairRows; do
  lean -j2 -s131072 -DwarningAsError=true -o "$name.olean" "$name.lean"
done
lean -j2 -s131072 --run Replay.lean "$@"
