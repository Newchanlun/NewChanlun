#!/usr/bin/env bash
set -eo pipefail
root=/var/tmp/fm-pre-w4-audit-draft-fm84
cd "$root/repo"
export FM_TMPDIR="$root/tmp"
source scripts/fm_env.sh
cd formal_math
test "$(realpath .lake/packages)" = "$PWD/.lake/packages"
test "$(realpath .lake/packages/mathlib)" = "$PWD/.lake/packages/mathlib"
test "$(realpath .lake/packages/batteries/docs/README.md)" = "$PWD/.lake/packages/batteries/README.md"
exec lake env python3 /Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-draft-fm84/scripts/check.py "$@"
