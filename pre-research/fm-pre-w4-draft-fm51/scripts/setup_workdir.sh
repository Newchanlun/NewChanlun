#!/usr/bin/env bash
set -euo pipefail
export GIT_PAGER=cat
export PAGER=cat

WORKDIR="/var/tmp/fm-pre-w4-draft-fm51"
REPO="$WORKDIR/repo"
GOLDEN="/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0"
COMMIT="2663371682bef0190d9b2f47372d38bd724701f3"

mkdir -p "$WORKDIR"
if [ ! -d "$REPO/.git" ]; then
  git --no-pager clone --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git "$REPO"
fi

git --no-pager -C "$REPO" sparse-checkout set formal_math scripts
git --no-pager -C "$REPO" checkout "$COMMIT"
git --no-pager -C "$REPO" rev-parse HEAD

PKGS="$REPO/formal_math/.lake/packages"
mkdir -p "$PKGS"
if ! mountpoint -q "$PKGS"; then
  sudo mount --bind "$GOLDEN" "$PKGS"
  sudo mount -o remount,ro,bind "$PKGS"
fi

findmnt "$PKGS"
ls -la "$PKGS" | head -n 20
