#!/usr/bin/env bash
set -euo pipefail

WORKDIR="/var/tmp/fm-pre-w4-draft-fm25"
MNT="${WORKDIR}/formal_math/.lake/packages"

if mountpoint -q "${MNT}"; then
  sudo umount "${MNT}"
fi

if mountpoint -q "${MNT}"; then
  echo "ERROR: mountpoint still active: ${MNT}" >&2
  exit 1
fi

echo "Verified unmounted: ${MNT}"

if [ -d "${WORKDIR}" ]; then
  rm -rf "${WORKDIR}"
fi

if [ -e "${WORKDIR}" ]; then
  echo "ERROR: failed to remove ${WORKDIR}" >&2
  exit 1
fi

echo "Cleaned workspace: ${WORKDIR}"
