#!/usr/bin/env bash
set -euo pipefail

BASE="/var/tmp/fm-pre-w4-rev-fm41"
PKG_DIR="$BASE/repo/formal_math/.lake/packages"

if mountpoint -q "$PKG_DIR" 2>/dev/null; then
  sudo umount "$PKG_DIR"
fi

if mount | grep -q "$BASE"; then
  echo "ERROR: mountpoint still active under $BASE"
  mount | grep "$BASE"
  exit 1
fi

rm -rf "$BASE"
echo "ORB_CLEANUP_OK"
