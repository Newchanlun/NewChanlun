#!/usr/bin/env bash
set -euo pipefail
REPO="/var/tmp/fm-pre-w4-rev-fm33/repo/formal_math"
IN="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm33/inputs"

cp "$IN/Fm33Stmts.revised.lean" "$REPO/Chan/Proofs/SegmentBasics.lean"
cp "$IN/Fm33Witnesses.orig.lean" "$REPO/ChanTest/SegmentBasicsWitnesses.lean"

source /var/tmp/fm-pre-w4-rev-fm33/repo/scripts/fm_env.sh
cd "$REPO"
lake build Chan.Proofs.SegmentBasics ChanTest.SegmentBasicsWitnesses
