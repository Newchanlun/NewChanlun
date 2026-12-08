#!/usr/bin/env bash
set -eo pipefail
d=/var/tmp/fm-pre-w4-supp-20-40a
cd "$d/repo/formal_math"
export FM_TMPDIR="$d/tmp"
source ../scripts/fm_env.sh
test "$(realpath .lake/packages)" = "$PWD/.lake/packages"
test "$(realpath .lake/packages/mathlib)" = "$PWD/.lake/packages/mathlib"
python3 "$(dirname "$0")/build.py" "$@"
