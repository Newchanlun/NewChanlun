#!/usr/bin/env bash
set -euo pipefail

export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
unset LEAN_SYSROOT || true
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
export TMPDIR="/var/tmp/fm-pre-w4-l1-fm41/tmp"
mkdir -p "$TMPDIR"

cd /var/tmp/fm-pre-w4-l1-fm41/NewChanlun/formal_math
exec lake --offline build --wfail "$@"
