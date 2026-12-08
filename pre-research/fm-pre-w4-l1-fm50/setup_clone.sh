#!/usr/bin/env bash
set -euo pipefail

WORKDIR="/var/tmp/fm-pre-w4-l1-fm50"
BASELINE="93e86d558563463f1765b880ae1eb91b454ee6b6"

git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git "$WORKDIR"
cd "$WORKDIR"
git sparse-checkout set formal_math scripts
git fetch --filter=blob:none origin "$BASELINE"
git checkout -b proof/fm-w4-fm50 "$BASELINE"
git rev-parse HEAD
