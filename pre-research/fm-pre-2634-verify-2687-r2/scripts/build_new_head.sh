#!/usr/bin/env bash
set -euo pipefail
cd /var/tmp/fm-pre-2634-verify-2687-r2/repo
source scripts/fm_env.sh
export LEAN_NUM_THREADS=4
export MATHLIB_NO_CACHE_ON_UPDATE=1
test "$(realpath formal_math/.lake/packages)" = "/var/tmp/fm-pre-2634-verify-2687-r2/packages"
test "$(realpath formal_math/.lake/packages/mathlib)" = "/var/tmp/fm-pre-2634-verify-2687-r2/packages/mathlib"
cd formal_lab
lake build --wfail ChanLab ChanLabTools
