#!/usr/bin/env bash
set -euo pipefail

WS="/var/tmp/fm-pre-w4-rev-fm25"
MNT="${WS}/formal_math/.lake/packages"

if findmnt "$MNT" >/dev/null 2>&1; then
  sudo umount "$MNT"
fi

if findmnt "$MNT" >/dev/null 2>&1; then
  echo "ERROR: mount point still active at $MNT, refusing to remove $WS" >&2
  exit 1
fi

echo "Confirmed no active mount at $MNT"
rm -rf "$WS"
test ! -e "$WS" && echo "CLEANUP_OK: $WS removed"
