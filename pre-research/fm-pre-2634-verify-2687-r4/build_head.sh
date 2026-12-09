#!/usr/bin/env bash
set -euo pipefail
export LEAN_NUM_THREADS=4
export MATHLIB_NO_CACHE_ON_UPDATE=1
cd /var/tmp/fm-pre-2634-verify-2687-r4/repo
source scripts/fm_env.sh
test "$(realpath formal_math/.lake/packages)" = "/var/tmp/fm-pre-2634-verify-2687-r4/packages"
test "$(realpath formal_math/.lake/packages/mathlib)" = "/var/tmp/fm-pre-2634-verify-2687-r4/packages/mathlib"
cd formal_lab
lake build --wfail ChanLab ChanLabTools
