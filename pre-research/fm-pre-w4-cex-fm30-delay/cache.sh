#!/bin/bash
set -eo pipefail
root=/var/tmp/fm-pre-w4-cex-fm30-delay
cd "$root/repo"
export FM_TMPDIR="$root/tmp"
source scripts/fm_env.sh
set -u
cd formal_math
gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
entry="$PWD/.lake/packages"
mkdir -p .lake
cp -a "$gold" "$entry"
test "$(realpath "$entry")" = "$entry"
test "$(realpath "$entry/mathlib")" = "$entry/mathlib"
test -z "$(find "$entry" -type l -print -quit)"
realpath "$entry" "$entry/mathlib"
df -h "$entry"
