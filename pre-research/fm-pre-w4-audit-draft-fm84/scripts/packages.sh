#!/usr/bin/env bash
set -eo pipefail
root=/var/tmp/fm-pre-w4-audit-draft-fm84
cd "$root/repo"
export FM_TMPDIR="$root/tmp"
source scripts/fm_env.sh
cd formal_math
gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
mkdir -p .lake
cp -a "$gold" .lake/packages
entry="$PWD/.lake/packages"
test "$(realpath "$entry")" = "$entry"
test "$(realpath "$entry/mathlib")" = "$entry/mathlib"
test -z "$(find "$entry" -type l -print -quit)"
find "$entry" \( -type d -o -type f \) -exec chmod u+w {} +
printf '依赖副本=%s\n' "$entry"
lake build --no-build +Mathlib.Data.Rat.Defs
