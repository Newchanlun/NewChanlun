#!/usr/bin/env bash
set -euo pipefail
REPO=/var/tmp/fm-pre-2634-verify-2687-r3/repo
cd "$REPO"
source scripts/fm_env.sh
export LEAN_NUM_THREADS=4
export MATHLIB_NO_CACHE_ON_UPDATE=1
cd formal_lab
lake build --wfail ChanLab ChanLabTools
