#!/usr/bin/env bash
set -euo pipefail

OUT="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm41"
REPO="/var/tmp/fm-pre-w4-rev-fm41/repo/formal_math"

cd "$REPO"
source ../scripts/fm_env.sh

echo "=== 1. VerifyProofs.lean ==="
lake env lean \
  -DautoImplicit=false \
  -DrelaxedAutoImplicit=false \
  -Dlinter.unusedVariables=true \
  "$OUT/scripts/VerifyProofs.lean" \
  > "$OUT/logs/verify_proofs.log" 2>&1
echo "verify_proofs EXIT=$?"

echo "=== 2. ProbesRev.lean ==="
lake env lean \
  -DautoImplicit=false \
  -DrelaxedAutoImplicit=false \
  -DmaxErrors=100000 \
  "$OUT/scripts/ProbesRev.lean" \
  > "$OUT/logs/probes_rev.log" 2>&1 || true
echo "probes_rev DONE"
