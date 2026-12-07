#!/bin/bash
set -eu
for t in rfl decide simp omega grind aesop; do
  status=0
  bash lean.sh "Probe_$t.lean" > "probe_$t.log" 2>&1 || status=$?
  printf '%s %d\n' "$t" "$status"
done
