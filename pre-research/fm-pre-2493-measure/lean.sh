#!/usr/bin/env bash
set -euo pipefail
ROOT="/Volumes/AgentStorage/fm/tmp/fm-pre-2493-measure"
PKGS="/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages"
BIN="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
export TMPDIR="$ROOT/tmp_work"
mkdir -p "$TMPDIR"
export LEAN_PATH="$ROOT/private-lib"
for p in "$PKGS"/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$p"
done
cd "$ROOT/formal_math"
exec "$BIN" --threads=2 -R . "$@"
