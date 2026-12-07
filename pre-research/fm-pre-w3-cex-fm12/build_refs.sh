#!/usr/bin/env bash
set -eu
source "$(dirname "$0")/lean_env.sh"
python3 "$ROOT/compile_local.py" Chan.Proofs.CleanSplitUpper Chan.Proofs.PenInvariantsUniqueness Chan.Audit.Math.LiteralRefutations > "$ROOT/logs/refs-build.log" 2>&1

