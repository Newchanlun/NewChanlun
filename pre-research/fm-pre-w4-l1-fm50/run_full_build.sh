#!/usr/bin/env bash
set -euo pipefail

cd /var/tmp/fm-pre-w4-l1-fm50
source scripts/fm_env.sh
cd formal_math
export LEAN_NUM_THREADS=4
lake build --wfail 2>&1 | tee /mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm50/logs/full_build.log
exit "${PIPESTATUS[0]}"
