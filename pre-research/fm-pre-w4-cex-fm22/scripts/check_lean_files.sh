#!/usr/bin/env bash
set -euo pipefail

REPO="/var/tmp/fm-pre-w4-cex-fm22/repo"
IN="/mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm22/inputs"
LOGS="/mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm22/logs"
WORK="/var/tmp/fm-pre-w4-cex-fm22/lean_checks"

mkdir -p "$WORK"
cd "$REPO"
source scripts/fm_env.sh
cd formal_math

echo "=== CHECK Fm22Stmts.lean ===" | tee "$LOGS/check_stmts.log"
lake env lean "$IN/Fm22Stmts.lean" 2>&1 | tee -a "$LOGS/check_stmts.log"

echo "=== CHECK Fm22Witnesses.lean ===" | tee "$LOGS/check_witnesses.log"
lake env lean "$IN/Fm22Witnesses.lean" 2>&1 | tee -a "$LOGS/check_witnesses.log"
