#!/usr/bin/env bash
set -euo pipefail
ROOT="/Volumes/AgentStorage/fm/tmp/fm-pre-2493-dual-audit"
PKGS="/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages"
BIN="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"

MODE="${1:-baseline}"
shift || true

case "$MODE" in
  two) SRC="$ROOT/build/two"; LIB="$ROOT/build/two-lib" ;;

  small) SRC="$ROOT/small"; LIB="$ROOT/build/small-lib" ;;

  baseline)
    SRC="$ROOT/baseline"
    LIB="$ROOT/build/baseline-lib"
    ;;
  trial)
    SRC="$ROOT/trial"
    LIB="$ROOT/build/trial-lib"
    ;;
  research)
    SRC="$ROOT/research"
    LIB="$ROOT/build/research-lib:$ROOT/build/trial-lib"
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
mkdir -p "$TMPDIR" "$ROOT/build/baseline-lib" "$ROOT/build/trial-lib" "$ROOT/build/research-lib" "$ROOT/build/auditor-lib"
export LEAN_PATH="$LIB"
for p in "$PKGS"/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$p"
done
cd "$SRC"
exec "$BIN" --threads=2 -R . "$@"
