#!/usr/bin/env bash
set -euo pipefail

GOLD="/mnt/mac/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0"
PKG_DST="/var/tmp/fm-pre-w4-l1-fm22/repo/formal_math/.lake/packages"

mkdir -p "${PKG_DST}"
if ! mountpoint -q "${PKG_DST}"; then
  sudo mount --bind "${GOLD}" "${PKG_DST}"
  sudo mount -o remount,ro,bind "${PKG_DST}"
fi

findmnt -T "${PKG_DST}"
ls -la "${PKG_DST}" | head -n 15
