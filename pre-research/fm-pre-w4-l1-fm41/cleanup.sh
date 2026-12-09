#!/usr/bin/env bash
set -euo pipefail

BASE="/var/tmp/fm-pre-w4-l1-fm41"
REPO="$BASE/NewChanlun"
PKG_ENTRY="$REPO/formal_math/.lake/packages"
PKG_COPY="$BASE/packages"

for p in "$PKG_ENTRY" "$PKG_COPY" "$REPO" "$BASE"; do
  if mountpoint -q "$p" 2>/dev/null; then
    echo "UNEXPECTED_MOUNTPOINT: $p" >&2
    exit 1
  fi
done

if [ -d "$BASE" ]; then
  chmod -R u+w "$PKG_COPY" 2>/dev/null || true
  rm -rf "$BASE"
fi
echo "CLEANUP_OK"
df -h /var/tmp
