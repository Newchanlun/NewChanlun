#!/usr/bin/env bash
set -euo pipefail

WORK="/var/tmp/fm-pre-w4-draft-fm25"
GOLDEN="/mnt/mac/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0"
COMMIT="8852fec33e6a2750b45f803e6a93bb354efb75fe"

if [ ! -d "$WORK/.git" ]; then
  git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git "$WORK"
fi

cd "$WORK"
git sparse-checkout init --cone
git sparse-checkout set formal_math scripts
git checkout "$COMMIT"

mkdir -p "$WORK/formal_math/.lake/packages"
if ! mountpoint -q "$WORK/formal_math/.lake/packages"; then
  sudo mount --bind "$GOLDEN" "$WORK/formal_math/.lake/packages"
  sudo mount -o remount,ro,bind "$WORK/formal_math/.lake/packages"
fi

mount | grep "$WORK/formal_math/.lake/packages"
echo "HEAD=$(git rev-parse HEAD)"
ls -la "$WORK/formal_math/.lake/packages" | head -n 15
