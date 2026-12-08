#!/usr/bin/env bash
set -euo pipefail
REPO=/var/tmp/fm-pre-2634-verify-2687-r3/repo
cd "$REPO"
source scripts/fm_env.sh
export LEAN_NUM_THREADS=4
python3 -I /mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-2634-verify-2687-r3/test_item2_bypasses.py
