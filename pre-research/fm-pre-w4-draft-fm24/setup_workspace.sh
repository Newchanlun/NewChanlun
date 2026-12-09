#!/usr/bin/env bash
set -euo pipefail

WORKDIR="/var/tmp/fm-pre-w4-draft-fm24"
REPO="$WORKDIR/repo"
GOLDEN="/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0"
TARGET_SHA="df15b54b2ff28dc41614e80c141cd0f662aa8b10"

mkdir -p "$WORKDIR"
if [ ! -d "$REPO/.git" ]; then
  git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git "$REPO"
fi

git -C "$REPO" sparse-checkout set formal_math scripts
git -C "$REPO" checkout "$TARGET_SHA"

PKG_MNT="$REPO/formal_math/.lake/packages"
mkdir -p "$PKG_MNT"
if ! mountpoint -q "$PKG_MNT"; then
  sudo mount --bind "$GOLDEN" "$PKG_MNT"
  sudo mount -o remount,ro,bind "$PKG_MNT"
fi

echo "HEAD=$(git -C "$REPO" rev-parse HEAD)"
findmnt -n -o TARGET,SOURCE,OPTIONS "$PKG_MNT"
