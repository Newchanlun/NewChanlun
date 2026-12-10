#!/usr/bin/env bash
set -euo pipefail

orb -m ubuntu bash -lc '
set -euo pipefail
MNT="/var/tmp/fm-pre-w4-l1-fm51/repo/formal_math/.lake/packages"
if findmnt -n "$MNT" >/dev/null 2>&1; then
  sudo umount "$MNT"
fi
if findmnt -R /var/tmp/fm-pre-w4-l1-fm51 >/dev/null 2>&1; then
  echo "ERROR: mount still present under /var/tmp/fm-pre-w4-l1-fm51" >&2
  findmnt -R /var/tmp/fm-pre-w4-l1-fm51 >&2
  exit 1
fi
rm -rf /var/tmp/fm-pre-w4-l1-fm51
echo "CLEANED /var/tmp/fm-pre-w4-l1-fm51"
'
