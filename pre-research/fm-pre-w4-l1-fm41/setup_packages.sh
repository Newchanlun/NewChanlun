#!/usr/bin/env bash
set -euo pipefail

GOLD="/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0"
if [ ! -d "$GOLD/mathlib" ]; then
  GOLD="/mnt/mac/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0"
fi

BASE="/var/tmp/fm-pre-w4-l1-fm41"
REPO="$BASE/NewChanlun"
PACKAGES="$BASE/packages"
ENTRY="$REPO/formal_math/.lake/packages"

mkdir -p "$REPO/formal_math/.lake"
if [ ! -d "$PACKAGES/mathlib" ]; then
  rm -rf "$PACKAGES"
  cp -a "$GOLD" "$PACKAGES"
fi

if [ ! -e "$ENTRY" ] && [ ! -L "$ENTRY" ]; then
  ln -s "$PACKAGES" "$ENTRY"
fi

test -d "$ENTRY/mathlib"
test "$(realpath "$ENTRY")" = "$PACKAGES"
test "$(realpath "$ENTRY/mathlib")" = "$PACKAGES/mathlib"
echo "PACKAGES_OK: $(realpath "$ENTRY")"
df -h /var/tmp
