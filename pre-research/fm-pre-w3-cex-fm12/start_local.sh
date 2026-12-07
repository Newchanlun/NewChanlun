#!/usr/bin/env bash
set -eu
source "$(dirname "$0")/lean_env.sh"
lean --version > "$ROOT/logs/version.log"
python3 "$ROOT/compile_local.py" Chan.Defs.Order.IntervalAlg Chan.Defs.Path.Symmetry > "$ROOT/logs/base.log" 2>&1
lean "$ROOT/Fm12Stmts.lean" > "$ROOT/logs/signatures.log" 2>&1

