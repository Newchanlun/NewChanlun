#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
base=2b35ab0b1297ee2cdf127b482eab6f5d8b7e9ea3
defaultLean="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
lean=${SECTOR_LEAN:-$defaultLean}
if [[ -n "${SECTOR_REPO:-}" ]]; then
  repo=$(cd "$SECTOR_REPO" && pwd)
  git -C "$repo" diff --quiet "$base" HEAD -- formal_math formal_lab || { echo '请选指定正式库版本。' >&2; exit 2; }
  math="$repo/formal_math/.lake"
  lab="$repo/formal_lab/.lake"
else
  cache=${SECTOR_CACHE:-/var/tmp/review-2773-f2a01e.4bn8bo}
  math="$cache/mathLake"
  lab="$cache/labLake"
fi
test -f "$lab/build/lib/lean/ChanLab/Proved/Fin/Expiry/KlineTowerWitness.olean"
obj=$(mktemp -d "${TMPDIR:-/tmp}/sector-index-order.XXXXXXXX")
trap 'rm -rf "$obj"' EXIT
mkdir "$obj/SectorIndex"
export LEAN_PATH="$obj:$lab/build/lib/lean:$math/build/lib/lean"
for p in "$math"/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$p"; done
"$lean" --version
for m in Arithmetic Fixed Counter Structure Reader Windows Examples Raw Consume; do
  echo "从源码重编 SectorIndex.$m"
  "$lean" -j1 -DautoImplicit=false -DwarningAsError=true -o "$obj/SectorIndex/$m.olean" "SectorIndex/$m.lean"
done
echo '九模块从源码通过。'
