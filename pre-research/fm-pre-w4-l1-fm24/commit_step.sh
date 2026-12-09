#!/usr/bin/env bash
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=4

SRC="/mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm24/TrendTypeBasics.lean"
REPO="/var/tmp/fm-pre-w4-l1-fm24/NewChanlun"
DST="$REPO/formal_math/Chan/Proofs/TrendTypeBasics.lean"
SUBJECT="$1"
BODY="$2"

cp "$SRC" "$DST"
cd "$REPO/formal_math"
lake build --wfail Chan.Proofs.TrendTypeBasics

cd "$REPO"
git add formal_math/Chan/Proofs/TrendTypeBasics.lean
git -c user.name="逢亮" -c user.email="221749430+xy7365527-lang@users.noreply.github.com" \
  commit -m "$SUBJECT

$BODY

作者模型：gemini-4-neon。"
git --no-pager log -1 --oneline
