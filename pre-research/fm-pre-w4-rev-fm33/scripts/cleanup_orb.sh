#!/usr/bin/env bash
set -euo pipefail

WORK="/var/tmp/fm-pre-w4-rev-fm33"
MNT="$WORK/repo/formal_math/.lake/packages"

if mountpoint -q "$MNT" 2>/dev/null; then
  sudo umount "$MNT"
fi

if mount | grep -F "$WORK" >/dev/null 2>&1; then
  echo "ERROR: mountpoint still active under $WORK" >&2
  mount | grep -F "$WORK" >&2
  exit 1
fi

rm -rf "$WORK"
if [ -e "$WORK" ]; then
  echo "ERROR: $WORK still exists" >&2
  exit 1
fi

echo "ORB_CLEANUP_OK"
