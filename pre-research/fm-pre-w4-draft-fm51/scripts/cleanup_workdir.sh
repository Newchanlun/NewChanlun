#!/usr/bin/env bash
set -euo pipefail

WORKDIR="/var/tmp/fm-pre-w4-draft-fm51"
PKGS="$WORKDIR/repo/formal_math/.lake/packages"

if mountpoint -q "$PKGS" 2>/dev/null; then
  sudo umount "$PKGS"
fi

if mountpoint -q "$PKGS" 2>/dev/null; then
  echo "ERROR: mountpoint still active at $PKGS"
  exit 1
fi

if findmnt -R "$WORKDIR" >/dev/null 2>&1; then
  echo "ERROR: nested mount still present under $WORKDIR"
  findmnt -R "$WORKDIR"
  exit 1
fi

rm -rf "$WORKDIR"
echo "CLEANUP_OK: removed $WORKDIR"
