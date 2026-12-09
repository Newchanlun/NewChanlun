#!/usr/bin/env bash
set -euo pipefail

TITLE="$1"
WS="/var/tmp/fm-pre-w4-l1-fm25"
FILE="$WS/formal_math/Chan/Proofs/SignalBasics.lean"

export PATH="$HOME/.elan/bin:$PATH"
cd "$WS/formal_math"
LEAN_NUM_THREADS=4 lake build --wfail Chan.Proofs.SignalBasics

if grep -qE '\bsorry\b|\badmit\b|\bnative_decide\b|\baxiom\b|\bunsafe\b|\bimplemented_by\b|\bpartial\b|set_option|#eval' "$FILE"; then
  echo "BANNED TOKEN DETECTED in $FILE" >&2
  exit 1
fi

cd "$WS"
git add formal_math/Chan/Proofs/SignalBasics.lean
git -c user.name="逢亮" -c user.email="221749430+xy7365527-lang@users.noreply.github.com" commit -m "proof(formal_math): #2708 ${TITLE}

作者模型：gemini-4-neon。"
git rev-parse HEAD
