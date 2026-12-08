#!/usr/bin/env bash
set -euo pipefail
REPO="/var/tmp/fm-pre-w4-cex-fm50/repo"
OUT="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm50"
IN="$OUT/inputs"
WORK="/var/tmp/fm-pre-w4-cex-fm50/check"
mkdir -p "$WORK"
cp "$IN/Fm50Stmts.lean" "$WORK/Fm50Stmts.lean"
cp "$IN/Fm50Witnesses.lean" "$WORK/Fm50Witnesses.lean"

source "$REPO/scripts/fm_env.sh"
cd "$REPO/formal_math"

echo "=== Typecheck Fm50Stmts.lean ==="
lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D linter.unusedVariables=true "$WORK/Fm50Stmts.lean" 2>&1 | tee "$OUT/typecheck_stmts.log"

echo "=== Typecheck Fm50Witnesses.lean ==="
lake env lean -D autoImplicit=false -D relaxedAutoImplicit=false -D linter.unusedVariables=true "$WORK/Fm50Witnesses.lean" 2>&1 | tee "$OUT/typecheck_witnesses.log"
