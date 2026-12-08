#!/usr/bin/env bash
set -euo pipefail
cd /var/tmp/fm-pre-2634-verify-2681/repo
source scripts/fm_env.sh
export LEAN_NUM_THREADS=4
cd formal_lab
lake env lean /mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-2634-verify-2681/check_axioms_and_stmts.lean
