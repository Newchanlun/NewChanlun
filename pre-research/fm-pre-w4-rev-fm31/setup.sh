#!/bin/bash
set -eo pipefail
task=/var/tmp/fm-pre-w4-rev-fm31
cd "$task/baseline/formal_math"
export FM_TMPDIR="$task/tmp"
source ../scripts/fm_env.sh
gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
mkdir -p .lake
cp -a "$gold" .lake/packages
test "$(realpath .lake/packages)" = "$PWD/.lake/packages"
test "$(realpath .lake/packages/mathlib)" = "$PWD/.lake/packages/mathlib"
find .lake/packages -type l -print
lean --version
