#!/usr/bin/env bash
set -euo pipefail

WORKDIR="/var/tmp/fm-pre-w4-draft-fm24"
PKG_MNT="$WORKDIR/repo/formal_math/.lake/packages"

if mountpoint -q "$PKG_MNT" 2>/dev/null; then
  sudo umount "$PKG_MNT"
fi

if findmnt -R "$WORKDIR" >/dev/null 2>&1; then
  echo "ERROR: mount point still exists under $WORKDIR" >&2
  findmnt -R "$WORKDIR" >&2
  exit 1
fi

rm -rf "$WORKDIR"
echo "CLEANUP_OK: $WORKDIR removed with no mounts remaining."
