#!/usr/bin/env bash
set -euo pipefail
d=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm21
cd /var/tmp/fm-pre-w4-draft-fm21
f="$PWD/WitnessAxioms.lean"
{
  cat "$d/Fm21Witnesses.lean"
  awk '/^theorem / {gsub(/:$/, "", $2); print "#print axioms ChanTest.LevelTowerWitnesses." $2}' "$d/Fm21Witnesses.lean"
} > "$f"
bash "$d/run-lean.sh" "$f"
