#!/bin/bash
set -eu
export LEAN_PATH=/tmp/fm-pre-verify-2578-r1/audited/.lake/build/lib/lean
for p in "$PWD"/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$p"; done
"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" "$@"
