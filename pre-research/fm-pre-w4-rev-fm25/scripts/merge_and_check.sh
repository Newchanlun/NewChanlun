#!/usr/bin/env bash
set -euo pipefail

OUT="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm25"
cp "${OUT}/inputs/Fm25Stmts.revised.lean" "${OUT}/Fm25Stmts.lean"
cp "${OUT}/inputs/Fm25Witnesses.revised.lean" "${OUT}/Fm25Witnesses.lean"

echo "=== SHA-256 of merged deliverables ==="
shasum -a 256 "${OUT}/Fm25Stmts.lean" "${OUT}/Fm25Witnesses.lean" | tee "${OUT}/logs/deliverables_sha256.txt"

echo "=== Count theorems ==="
echo "Fm25Stmts.lean theorem count: $(grep -c '^theorem ' "${OUT}/Fm25Stmts.lean")"
echo "Fm25Stmts.lean def count: $(grep -c '^def ' "${OUT}/Fm25Stmts.lean")"
echo "Fm25Witnesses.lean theorem count: $(grep -c '^theorem ' "${OUT}/Fm25Witnesses.lean")"

echo "=== Banned constructs scan on deliverables ==="
if grep -nE '\b(native_decide|axiom|unsafe|implemented_by|set_option)\b|#eval' \
  "${OUT}/Fm25Stmts.lean" "${OUT}/Fm25Witnesses.lean"; then
  echo "ERROR: BANNED CONSTRUCT FOUND" >&2
  exit 1
else
  echo "BANNED_SCAN_ZERO_HITS"
fi
