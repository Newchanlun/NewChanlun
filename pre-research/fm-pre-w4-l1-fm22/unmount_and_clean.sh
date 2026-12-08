#!/usr/bin/env bash
set -euo pipefail

WORKDIR="/var/tmp/fm-pre-w4-l1-fm22"
PKG_DST="${WORKDIR}/repo/formal_math/.lake/packages"

if mountpoint -q "${PKG_DST}"; then
  sudo umount "${PKG_DST}"
fi

if mountpoint -q "${PKG_DST}"; then
  echo "ERROR: ${PKG_DST} is still mounted!" >&2
  exit 1
fi

if findmnt -R "${WORKDIR}" >/dev/null 2>&1; then
  echo "ERROR: mountpoints remain under ${WORKDIR}!" >&2
  findmnt -R "${WORKDIR}" >&2
  exit 1
fi

rm -rf "${WORKDIR}"
echo "CLEANED ${WORKDIR}"
