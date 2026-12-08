#!/usr/bin/env bash
set -euo pipefail
task=/var/tmp/fm-pre-w4-cex-fm40c
out=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm40c
cd "$task/repo/formal_math"
export FM_TMPDIR="$task/tmp"
source ../scripts/fm_env.sh
lake build --old +ChanTest.Closeout2322Regressions
export LEAN_PATH="$task:$(lake env printenv LEAN_PATH)"
cp "$out/IndependentOnline.lean" "$task/IndependentOnline.lean"
cd "$task"
lean IndependentOnline.lean
