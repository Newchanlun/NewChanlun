#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
W="$(pwd)"
orb bash -c '
set -eu
v=/var/tmp/fm-pre-verify-2601-r1
export LEAN_PATH="/Volumes/AgentStorage/fm/tmp/fm-pre-2476-step2/build/private-lib"
for p in "$v"/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$p"; done
"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" "$1/scripts/research-names.lean"
' _ "$W" > logs/research-names.log 2>&1
