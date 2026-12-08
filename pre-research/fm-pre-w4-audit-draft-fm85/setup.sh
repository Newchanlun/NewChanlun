#!/bin/bash
set -eo pipefail
t=/var/tmp/fm-pre-w4-audit-draft-fm85
cd "$t/baseline"
export FM_TMPDIR="$t/tmp" LEAN_NUM_THREADS=2
source scripts/fm_env.sh
cd formal_math
mkdir -p .lake
gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
cp -a "$gold" .lake/packages
test "$(realpath .lake/packages)" = "$PWD/.lake/packages"
test "$(realpath .lake/packages/mathlib)" = "$PWD/.lake/packages/mathlib"
test -z "$(find .lake/packages -type l -print -quit)"
test -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Algebra/BigOperators/Fin.olean
readlink -f .lake/packages .lake/packages/mathlib
lake env lean --version
