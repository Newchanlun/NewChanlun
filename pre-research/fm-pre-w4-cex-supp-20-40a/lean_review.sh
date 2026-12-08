#!/bin/bash
set -eo pipefail
task=/var/tmp/fm-pre-w4-cex-supp-20-40a
cd "$task/repo"
export FM_TMPDIR="$task/tmp"
source scripts/fm_env.sh
cd formal_math
test "$(realpath .lake/packages)" = "$task/packages"
test "$(realpath .lake/packages/mathlib)" = "$task/packages/mathlib"
exec lake env python3 "$task/lean_review.py" "$@"
