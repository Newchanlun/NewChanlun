#!/usr/bin/env bash
set -euo pipefail
cd /var/tmp/fm-pre-2634-verify-2687-r2/repo
source scripts/fm_env.sh
export LEAN_NUM_THREADS=4
python3 -I formal_lab/tools/sm.py selftest
