#!/bin/bash
set -euo pipefail
root=/var/tmp/fm-pre-w4-audit-draft-fm81
cd "$root/src"
export FM_TMPDIR="$root/tmp"
source scripts/fm_env.sh
cd formal_math
mkdir -p .lake
p="$PWD/.lake/packages"
gold=/mnt/mac/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
cp -a "$gold" "$p"
test "$(realpath "$p")" = "$p"
test "$(realpath "$p/mathlib")" = "$p/mathlib"
test -z "$(find "$p" -type l -print -quit)"
test -f "$p/mathlib/.lake/build/lib/lean/Mathlib/Algebra/BigOperators/Fin.olean"
printf '独占依赖副本：%s\n' "$p"
du -sh "$p"
lake env lean --version
