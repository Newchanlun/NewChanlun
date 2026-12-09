#!/usr/bin/env bash
set -euo pipefail

BASE="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm33"
REPO="/var/tmp/fm-pre-w4-rev-fm33/repo/formal_math"

cp "$BASE/Fm33Stmts.lean" "$REPO/Chan/Proofs/SegmentBasics.lean"
cp "$BASE/Fm33Witnesses.lean" "$REPO/ChanTest/SegmentBasicsWitnesses.lean"

source /var/tmp/fm-pre-w4-rev-fm33/repo/scripts/fm_env.sh
cd "$REPO"

echo "=== lake build merged files ==="
lake build Chan.Proofs.SegmentBasics ChanTest.SegmentBasicsWitnesses

echo "=== lake env lean Chan/Proofs/SegmentBasics.lean ==="
lake env lean Chan/Proofs/SegmentBasics.lean

echo "=== lake env lean ChanTest/SegmentBasicsWitnesses.lean ==="
lake env lean ChanTest/SegmentBasicsWitnesses.lean

echo "=== check_merged_axioms.lean ==="
lake env lean "$BASE/scripts/check_merged_axioms.lean"

echo "=== verify_replaced_addB_kernel.lean ==="
lake env lean "$BASE/scripts/verify_replaced_addB_kernel.lean"

echo "ALL_MERGED_CHECKS_OK"
