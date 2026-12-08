#!/usr/bin/env bash
set -euo pipefail
WORKDIR="/var/tmp/fm-pre-w4-audit-verify-fm85/repo"
rm -rf "$WORKDIR"
git clone --filter=blob:none --no-checkout --depth 1 https://github.com/Newchanlun/NewChanlun.git "$WORKDIR"
cd "$WORKDIR"
git sparse-checkout set formal_math scripts docs/chanlun/text/blog
git fetch --depth 1 origin 37cb70ab3d02c490e6c244e5d694de530c5bad6b
git checkout 37cb70ab3d02c490e6c244e5d694de530c5bad6b
git rev-parse HEAD
