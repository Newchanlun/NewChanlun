#!/usr/bin/env bash
set -eu
source "$(dirname "$0")/lean_env.sh"
python3 "$ROOT/compile_local.py" ChanTest.Fm10bChoiceSignal >> "$ROOT/logs/refs-build.log" 2>&1
lean "$ROOT/Baseline.lean" > "$ROOT/logs/baseline-check.log"

