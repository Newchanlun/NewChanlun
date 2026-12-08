#!/usr/bin/env bash
set -euo pipefail
MNT="/var/tmp/fm-pre-w4-cex-fm50/repo/formal_math/.lake/packages"
if mount | grep -q "$MNT"; then
  sudo umount "$MNT"
fi
if mount | grep -q 'fm-pre-w4-cex-fm50'; then
  echo "ERROR: leftover mount under fm-pre-w4-cex-fm50"
  mount | grep 'fm-pre-w4-cex-fm50'
  exit 1
fi
rm -rf /var/tmp/fm-pre-w4-cex-fm50
echo "CLEANED_ORB_OK"
