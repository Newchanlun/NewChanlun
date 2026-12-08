#!/usr/bin/env bash
set -euo pipefail

WORK="/var/tmp/fm-pre-w4-cex-fm22"
REPO="$WORK/repo"
GOLDEN="/mnt/mac/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0"
BASE_SHA="93e86d558563463f1765b880ae1eb91b454ee6b6"

mkdir -p "$WORK"
if [ ! -d "$REPO/.git" ]; then
  git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git "$REPO"
fi
cd "$REPO"
git sparse-checkout set formal_math scripts
git fetch --filter=blob:none origin "$BASE_SHA"
git checkout --detach "$BASE_SHA"
git rev-parse HEAD

mkdir -p "$REPO/formal_math/.lake/packages"
if ! mountpoint -q "$REPO/formal_math/.lake/packages"; then
  sudo mount --bind "$GOLDEN" "$REPO/formal_math/.lake/packages"
  sudo mount -o remount,ro,bind "$REPO/formal_math/.lake/packages"
fi
mount | grep "$WORK"
