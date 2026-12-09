#!/usr/bin/env bash
set -euo pipefail

WORK="/var/tmp/fm-pre-w4-rev-fm33"
REPO="$WORK/repo"
GOLDEN="/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0"
COMMIT="df15b54b2ff28dc41614e80c141cd0f662aa8b10"

mkdir -p "$WORK"
if mountpoint -q "$REPO/formal_math/.lake/packages" 2>/dev/null; then
  echo "ALREADY_MOUNTED"
else
  if [ -d "$REPO" ]; then
    rm -rf "$REPO"
  fi
  for i in 1 2 3 4 5; do
    if git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git "$REPO"; then
      break
    fi
    rm -rf "$REPO"
    sleep 2
  done
  git -C "$REPO" sparse-checkout init --cone
  git -C "$REPO" sparse-checkout set formal_math scripts
  for i in 1 2 3 4 5; do
    if git -C "$REPO" checkout "$COMMIT"; then
      break
    fi
    sleep 2
  done
  mkdir -p "$REPO/formal_math/.lake/packages"
  sudo mount --bind "$GOLDEN" "$REPO/formal_math/.lake/packages"
  sudo mount -o remount,ro,bind "$REPO/formal_math/.lake/packages"
fi

git -C "$REPO" rev-parse HEAD
mount | grep "$REPO/formal_math/.lake/packages"
echo "SETUP_OK"
