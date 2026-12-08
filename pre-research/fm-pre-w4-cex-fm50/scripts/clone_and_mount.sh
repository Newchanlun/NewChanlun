#!/usr/bin/env bash
set -euo pipefail
WORK="/var/tmp/fm-pre-w4-cex-fm50"
REPO="$WORK/repo"
GOLDEN="/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0"

if [ ! -d "$GOLDEN" ]; then
  if [ -d "/mnt/mac/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0" ]; then
    GOLDEN="/mnt/mac/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0"
  else
    echo "ERROR: golden packages not found"
    exit 1
  fi
fi

mkdir -p "$WORK"
git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git "$REPO"
cd "$REPO"
git sparse-checkout init --cone
git sparse-checkout set formal_math scripts
git checkout 93e86d558563463f1765b880ae1eb91b454ee6b6
git rev-parse HEAD

mkdir -p "$REPO/formal_math/.lake/packages"
sudo mount --bind "$GOLDEN" "$REPO/formal_math/.lake/packages"
sudo mount -o remount,ro,bind "$REPO/formal_math/.lake/packages"
mount | grep 'fm-pre-w4-cex-fm50'
