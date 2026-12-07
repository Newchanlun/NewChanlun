#!/usr/bin/env bash
set -euo pipefail
export FM_TMPDIR=/Volumes/AgentStorage/fm/tmp/fm-pre-w3-sm2-blind-n/lean-tmp
cd /Volumes/AgentStorage/fm/tmp/fm-pre-w3-sm2-blind-n/repo
source scripts/fm_env.sh
cd formal_math
lake env lean /Volumes/AgentStorage/fm/tmp/fm-pre-w3-sm2-blind-n/scratch_check.lean
