#!/usr/bin/env bash
set -euo pipefail
work=/var/tmp/fm-pre-w4-audit-draft-fm80
packages=$work/repo/formal_math/.lake/packages
cd /var/tmp
if findmnt --mountpoint "$packages" >/dev/null; then
  sudo -n umount "$packages"
fi
if [ -d "$work/copy-interrupted" ]; then
  find "$work/copy-interrupted" -type d -exec chmod u+w {} +
fi
rm -rf -- "$work"
test ! -e "$work"
df -h .
