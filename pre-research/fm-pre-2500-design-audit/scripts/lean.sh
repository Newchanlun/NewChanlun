#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
PKGS="/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages"
BIN="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"

MODE="${1:-baseline}"
shift || true

SRC="$ROOT/$MODE"
LIB="$ROOT/build/$MODE-lib"

export TMPDIR="$ROOT/build/tmp_work"
mkdir -p "$TMPDIR" "$LIB"
export LEAN_PATH="$LIB"
for p in "$PKGS"/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$p"
done
cd "$SRC"
exec "$BIN" --threads=2 -R . "$@"
