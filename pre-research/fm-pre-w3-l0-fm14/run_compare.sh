#!/usr/bin/env bash
set -euo pipefail
export PATH="/home/silencehan/.elan/toolchains/leanprover--lean4---v4.36.0/bin:/usr/bin:/bin"
TMP="/Volumes/AgentStorage/fm/tmp/fm-pre-w3-l0-fm14"
FM="/Volumes/AgentStorage/fm/work/w3-fm14-proof/formal_math"
cd "$FM"
# Compile Fm14Frozen.lean as module Fm14Frozen into $TMP
LP="$(lake env printenv LEAN_PATH):$TMP"
LEAN_PATH="$LP" lean -R "$TMP" "$TMP/Fm14Frozen.lean" -o "$TMP/Fm14Frozen.olean"
LEAN_PATH="$LP" lean --run "$TMP/CompareEnv.lean" Fm14Frozen Chan.Proofs.SymmetryBasics
rm -f "$TMP/Fm14Frozen.olean" "$TMP/Fm14Frozen.olean.server" "$TMP/Fm14Frozen.olean.private"
