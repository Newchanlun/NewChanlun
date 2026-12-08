#!/usr/bin/env bash
set -euo pipefail

MODULE="${1:-Chan.Proofs.LivenessBasics}"
cd /var/tmp/fm-pre-w4-l1-fm50
source scripts/fm_env.sh >/dev/null
cd formal_math
export LEAN_NUM_THREADS=4
lake build --wfail "$MODULE"
