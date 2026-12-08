#!/usr/bin/env bash
set -euo pipefail

TITLE="$1"
FILE="${2:-formal_math/Chan/Proofs/LivenessBasics.lean}"
cd /var/tmp/fm-pre-w4-l1-fm50
git add "$FILE"
git -c user.name="逢亮" -c user.email="221749430+xy7365527-lang@users.noreply.github.com" \
  commit -m "$TITLE" -m "作者模型：gemini-4-neon。"
git rev-parse --short HEAD
