#!/bin/bash
set -e
cd /var/tmp/fm-pre-2634-verify-2640/repo
export LEAN_NUM_THREADS=4
export FM_TMPDIR=/var/tmp/fm-pre-2634-verify-2640/tmp
export MATHLIB_NO_CACHE_ON_UPDATE=1
source scripts/fm_env.sh
exec python3 /private/tmp/fm-pre-2634-verify-2640/run.py "$@"
