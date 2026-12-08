#!/usr/bin/env bash
set -euo pipefail

WORK="/var/tmp/fm-pre-w4-audit-verify-fm84"
REPO="$WORK/repo"
BASE_SHA="37cb70ab3d02c490e6c244e5d694de530c5bad6b"

rm -rf "$REPO"
mkdir -p "$WORK"
git clone --filter=blob:none --no-checkout --depth 1 https://github.com/Newchanlun/NewChanlun.git "$REPO"
cd "$REPO"
git sparse-checkout init --cone
git sparse-checkout set formal_math scripts docs/chanlun/text/blog
git fetch --depth 1 origin "$BASE_SHA"
git checkout "$BASE_SHA"
git rev-parse HEAD
