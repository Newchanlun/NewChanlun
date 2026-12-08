#!/usr/bin/env bash
set -euo pipefail

WORKDIR=/var/tmp/fm-pre-w4-draft-fm22
REPO="$WORKDIR/repo"
COMMIT=93e86d558563463f1765b880ae1eb91b454ee6b6
GOLDEN=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0

mkdir -p "$WORKDIR"
cd "$WORKDIR"

if [ ! -d "$REPO/.git" ]; then
  if git clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git "$REPO" 2>/tmp/fm22_clone_https.err; then
    echo "cloned via https"
  else
    echo "https clone failed, trying ssh"
    git clone --filter=blob:none --no-checkout git@github.com:Newchanlun/NewChanlun.git "$REPO"
  fi
fi

cd "$REPO"
git sparse-checkout set formal_math scripts
git checkout "$COMMIT"
git rev-parse HEAD

mkdir -p "$REPO/formal_math/.lake/packages"
if ! mountpoint -q "$REPO/formal_math/.lake/packages"; then
  sudo mount --bind "$GOLDEN" "$REPO/formal_math/.lake/packages"
  sudo mount -o remount,ro,bind "$REPO/formal_math/.lake/packages"
fi
mount | grep "fm-pre-w4-draft-fm22"
