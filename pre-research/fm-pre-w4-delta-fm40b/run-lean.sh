#!/usr/bin/env bash
set -euo pipefail
task=/var/tmp/fm-pre-w4-delta-fm40b
cd "$task/repo/formal_math"
export FM_TMPDIR="$task/tmp"
source ../scripts/fm_env.sh
root="$PWD/.lake/build/lib/lean"
mkdir -p "$root"
export LEAN_PATH="$root"
for p in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do
  test -d "$p" && LEAN_PATH+=":$p"
done
test -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/NormNum.olean
if [ "$#" -gt 0 ]; then exec "$@"; fi
python3 /Volumes/AgentStorage/fm/tmp/fm-pre-w4-delta-fm40b/compile.py
