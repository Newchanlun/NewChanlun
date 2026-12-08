#!/usr/bin/env bash
set -euo pipefail

WORKDIR="/var/tmp/fm-pre-w4-audit-verify-fm81"
BASELINE="37cb70ab3d02c490e6c244e5d694de530c5bad6b"
REPO_URL="https://github.com/Newchanlun/NewChanlun.git"

rm -rf "$WORKDIR"
mkdir -p "$WORKDIR"
cd "$WORKDIR"

git clone --filter=blob:none --no-checkout --depth 1 "$REPO_URL" repo
cd repo
git sparse-checkout init --cone
git sparse-checkout set formal_math scripts docs/chanlun/text/blog
git fetch --depth 1 origin "$BASELINE"
git checkout "$BASELINE"
git rev-parse HEAD
