#!/usr/bin/env bash
set -euo pipefail

GOLD="/mnt/mac/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0"
TARGET="/var/tmp/fm-pre-w4-l1-fm50/formal_math/.lake/packages"

mkdir -p "$TARGET"
if ! mountpoint -q "$TARGET"; then
  sudo mount --bind "$GOLD" "$TARGET"
  sudo mount -o remount,ro,bind "$TARGET"
fi
findmnt -no TARGET,SOURCE,OPTIONS "$TARGET"
