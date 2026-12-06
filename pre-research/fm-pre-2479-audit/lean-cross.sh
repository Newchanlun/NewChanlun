#!/usr/bin/env bash
set -euo pipefail
ROOT="/Volumes/AgentStorage/fm/tmp/fm-pre-2479-audit"
SHARED="/Volumes/AgentStorage/fm/tmp/2296-source-review-new4/work_NEW4"
BIN="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
export TMPDIR="$ROOT/tmp_work"
mkdir -p "$TMPDIR"
export LEAN_PATH="/Volumes/AgentStorage/fm/tmp/fm-pre-2476-audit/NEW4/.lake/build/lib/lean:$ROOT/private-lib:$SHARED/.lake/build/lib/lean"
for p in "$SHARED"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$p"
done
cd "$ROOT/NEW4"
exec "$BIN" --threads=2 -R . "$@"
