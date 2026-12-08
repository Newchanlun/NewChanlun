#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
cd /var/tmp/fm-pre-w4-l1-fm22/repo/formal_math
lake build --wfail "$@"
