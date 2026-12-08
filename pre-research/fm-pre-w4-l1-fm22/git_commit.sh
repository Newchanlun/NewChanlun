#!/usr/bin/env bash
set -euo pipefail
MSG="$1"
cd /var/tmp/fm-pre-w4-l1-fm22/repo
git add formal_math/Chan/Proofs/CarryNineBasics.lean formal_math/ChanTest/CarryNineWitnesses.lean formal_math/ChanTest/CarryNineBoundaryWitnesses.lean
git -c user.name="逢亮" -c user.email="221749430+xy7365527-lang@users.noreply.github.com" \
  commit -m "${MSG}" -m "作者模型：gemini-4-neon。"
git --no-pager rev-parse --short HEAD
