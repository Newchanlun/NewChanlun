#!/bin/bash
set -eo pipefail
root=/var/tmp/fm-pre-verify-2635-r2
cd "$root/repo/formal_math"
export FM_TMPDIR="$root/tmp"
source ../scripts/fm_env.sh
mkdir -p .lake
p="$PWD/.lake/packages"
test ! -e "$p"
cp -a /Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0 "$p"
test "$(realpath "$p")" = "$p"
test "$(realpath "$p/mathlib")" = "$p/mathlib"
echo "独占副本：$(realpath "$p/mathlib")"

