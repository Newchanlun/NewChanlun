#!/usr/bin/env bash
set -euo pipefail
cd /var/tmp/fm-pre-2634-verify-2681/repo
source scripts/fm_env.sh
export LEAN_NUM_THREADS=4
export MATHLIB_NO_CACHE_ON_UPDATE=1
echo "=== ADMIT CHECK ==="
python3 -I formal_lab/tools/lab.py admit --check
echo "=== SELFTEST ==="
python3 -I formal_lab/tools/lab.py selftest
