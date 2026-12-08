#!/usr/bin/env bash
set -euo pipefail

WORKDIR="/var/tmp/fm-pre-w4-l1-fm50"
MNT="$WORKDIR/formal_math/.lake/packages"

if mountpoint -q "$MNT"; then
  sudo umount "$MNT"
fi

# Double-check no mountpoints remain under WORKDIR before deleting
if mount | grep -F "$WORKDIR" >/dev/null 2>&1; then
  echo "ERROR: mountpoint still active under $WORKDIR" >&2
  mount | grep -F "$WORKDIR" >&2
  exit 1
fi

rm -rf "$WORKDIR"
echo "CLEANED $WORKDIR"
