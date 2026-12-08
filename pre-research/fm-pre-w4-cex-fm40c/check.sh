#!/usr/bin/env bash
set -euo pipefail
task=/var/tmp/fm-pre-w4-cex-fm40c
out=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm40c
cd "$task/repo/formal_math"
export FM_TMPDIR="$task/tmp"
source ../scripts/fm_env.sh
python3 "$out/probes.py" "$task"
export LEAN_PATH="$task:$(lake env printenv LEAN_PATH)"
cd "$task"
lean -o Fm40cStmts.olean Fm40cStmts.lean > "$out/types.log" 2>&1
lean CheckWitnesses.lean > "$out/witnesses.log" 2>&1
for t in rfl decide simp omega grind aesop linarith; do
  rc=0
  lean "Probe_$t.lean" > "$out/probe-$t.log" 2>&1 || rc=$?
  echo "$t $rc"
done
python3 "$out/probes.py" "$task" "$out" > "$out/probe-summary.log"
