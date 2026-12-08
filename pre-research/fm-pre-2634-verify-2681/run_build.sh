#!/usr/bin/env bash
set -euo pipefail
cd /var/tmp/fm-pre-2634-verify-2681/repo
source scripts/fm_env.sh
export LEAN_NUM_THREADS=4
export MATHLIB_NO_CACHE_ON_UPDATE=1
cd formal_lab
lake build --wfail ChanLab ChanLabTools
