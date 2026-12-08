#!/usr/bin/env bash
set -eo pipefail
cd /var/tmp/fm-pre-w4-audit-draft-fm83/repo
export FM_TMPDIR=/var/tmp/fm-pre-w4-audit-draft-fm83/tmp
source scripts/fm_env.sh
cd formal_math
mkdir -p .lake
gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
test ! -e .lake/packages
cp -a "$gold" .lake/packages
test "$(realpath .lake/packages)" = "$PWD/.lake/packages"
test "$(realpath .lake/packages/mathlib)" = "$PWD/.lake/packages/mathlib"
test -z "$(find .lake/packages -type l -print -quit)"
test -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Algebra/BigOperators/Fin.olean
lake env lean --version
