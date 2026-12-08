#!/bin/bash
set -euo pipefail
d=/var/tmp/fm-pre-w4-cex-fm23
G=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
P="$d/repo/formal_math/.lake/packages"
mkdir -p "$P"
if ! mountpoint -q "$P"; then
  sudo mount --bind "$G" "$P"
  sudo mount -o remount,ro,bind "$P"
fi
mount | grep "fm-pre-w4-cex-fm23"
touch "$P/.probe_write" 2>/dev/null && echo "WRITABLE_ERROR" || echo "readonly_ok"
