#!/usr/bin/env bash
set -eu
V=/var/tmp/fm-pre-verify-2595-r2-volume
W=/Volumes/AgentStorage/fm/work/fm-pre-verify-2595-r2
export LEAN_PATH="$V/gate/audited/.lake/build/lib/lean"
for d in "$V"/packages/*/.lake/build/lib/lean; do
  if test -d "$d"; then LEAN_PATH="$LEAN_PATH:$d"; fi
done
LEAN="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
"$LEAN" --version
"$LEAN" "$W/scripts/名字.lean"
