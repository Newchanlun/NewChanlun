#!/usr/bin/env bash
set -euo pipefail

export GIT_PAGER=cat
BASE="/var/tmp/fm-pre-w4-rev-fm41"
REPO="$BASE/repo"
COMMIT="2c89ae26c469cf584fff8c918f937bbfa5173b59"
GOLDEN="/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0"

mkdir -p "$BASE"
if [ ! -d "$REPO/.git" ]; then
  git --no-pager clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git "$REPO"
fi

cd "$REPO"
git --no-pager sparse-checkout set formal_math scripts
git --no-pager fetch --depth=1 origin "$COMMIT" || git --no-pager fetch origin "$COMMIT"
git --no-pager checkout "$COMMIT"
git --no-pager rev-parse HEAD

PKG_DIR="$REPO/formal_math/.lake/packages"
mkdir -p "$PKG_DIR"
if ! mountpoint -q "$PKG_DIR"; then
  sudo mount --bind "$GOLDEN" "$PKG_DIR"
  sudo mount -o remount,ro,bind "$PKG_DIR"
fi
mount | grep "$PKG_DIR"
