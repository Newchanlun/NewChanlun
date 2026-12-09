#!/usr/bin/env bash
set -euo pipefail

export GIT_PAGER=cat
export PAGER=cat

cd /var/tmp/fm-pre-w4-l1-fm41/NewChanlun
TITLE="$1"
BODY="${2:-}"

git --no-pager add formal_math/ChanTest/DivergenceWitnesses.lean formal_math/Chan/Proofs/DivergenceBasics.lean 2>/dev/null || \
  git --no-pager add formal_math/ChanTest/DivergenceWitnesses.lean

if [ -n "$BODY" ]; then
  git --no-pager -c user.name="逢亮" -c user.email="221749430+xy7365527-lang@users.noreply.github.com" \
    commit -m "$TITLE" -m "$BODY" -m "作者模型：gemini-4-neon。"
else
  git --no-pager -c user.name="逢亮" -c user.email="221749430+xy7365527-lang@users.noreply.github.com" \
    commit -m "$TITLE" -m "作者模型：gemini-4-neon。"
fi
git --no-pager rev-parse HEAD
