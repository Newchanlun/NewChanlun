#!/usr/bin/env bash
set -euo pipefail
task=/var/tmp/fm-pre-w4-cex-fm40c
out=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm40c
cd "$task/repo/formal_math"
export FM_TMPDIR="$task/tmp"
source ../scripts/fm_env.sh
export LEAN_PATH="$task:$(lake env printenv LEAN_PATH)"
cp "$out/Independent.lean" "$task/Independent.lean"
cd "$task"
lean --run Independent.lean
