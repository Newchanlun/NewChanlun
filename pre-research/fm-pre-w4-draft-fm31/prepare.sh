#!/usr/bin/env bash
set -euo pipefail
cd /var/tmp/fm-pre-w4-draft-fm31
export FM_TMPDIR="$PWD/.tmp"
source scripts/fm_env.sh
entry="$PWD/formal_math/.lake/packages"
mkdir -p "${entry%/*}"
test ! -e "$entry"
cp -a /Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0 "$entry"
test "$(realpath "$entry")" = "$entry"
test "$(realpath "$entry/mathlib")" = "$entry/mathlib"
test -d "$entry/mathlib/.lake/build/lib/lean/Mathlib"
find "$entry" -type l -print -quit
cd formal_math
lake env lean --version
