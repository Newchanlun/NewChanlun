#!/usr/bin/env bash
set -euo pipefail

WORKDIR="/var/tmp/fm-pre-w4-rev-fm34"
REPO="$WORKDIR/repo"
COMMIT="8852fec33e6a2750b45f803e6a93bb354efb75fe"

mkdir -p "$WORKDIR"
git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git "$REPO"
cd "$REPO"
git sparse-checkout init --cone
git sparse-checkout set formal_math scripts
git checkout "$COMMIT"
git rev-parse HEAD
mkdir -p "$REPO/formal_math/.lake/packages"
