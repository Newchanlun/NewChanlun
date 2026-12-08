#!/usr/bin/env bash
set -euo pipefail
cd /var/tmp/fm-pre-2634-rebind-2665/repo
source scripts/fm_env.sh
export LEAN_NUM_THREADS=4
cd formal_math
lake build --wfail
