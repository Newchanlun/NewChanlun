#!/usr/bin/env bash
set -euo pipefail
ROOT="/Volumes/AgentStorage/fm/tmp/fm-pre-2500-design"
PKGS="/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages"
BIN="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"

MODE="${1:-baseline}"
shift || true

case "$MODE" in
  baseline)
    SRC="$ROOT/baseline"
    LIB="$ROOT/build/baseline-lib"
    ;;
  proto)
    SRC="$ROOT/proto"
    LIB="$ROOT/build/proto-lib"
    ;;
  proto_nocert)
    SRC="$ROOT/proto_nocert"
    LIB="$ROOT/build/proto_nocert-lib"
    ;;
  auditor)
    SRC="$ROOT/auditor"
    LIB="$ROOT/build/auditor-lib"
    ;;
  *)
    echo "Unknown mode: $MODE" >&2
    exit 2
    ;;
esac

export TMPDIR="$ROOT/build/tmp_work"
mkdir -p "$TMPDIR" "$LIB"
export LEAN_PATH="$LIB"
for p in "$PKGS"/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$p"
done
cd "$SRC"
exec "$BIN" --threads=2 -R . "$@"
