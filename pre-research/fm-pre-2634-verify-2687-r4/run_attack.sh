#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=4
export MATHLIB_NO_CACHE_ON_UPDATE=1
cd /var/tmp/fm-pre-2634-verify-2687-r4/repo
source scripts/fm_env.sh
python3 -I /Volumes/AgentStorage/fm/tmp/fm-pre-2634-verify-2687-r4/attack_memo.py
