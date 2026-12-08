#!/usr/bin/env bash
set -euo pipefail

REPO=/var/tmp/fm-pre-w4-cex-fm23/repo
OUT=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm23
export FM_TMPDIR=/var/tmp/fm-pre-w4-cex-fm23/tmp
mkdir -p "$FM_TMPDIR"

source "$REPO/scripts/fm_env.sh"
cd "$REPO/formal_math"
lake build Chan.Proofs.SameLevelSearchLead
lake env lean "$OUT/scripts/check_premises_indep.lean" 2>&1 | tee "$OUT/logs/check_premises_indep.log"
