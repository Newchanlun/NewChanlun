#!/usr/bin/env bash
set -euo pipefail
if mount | grep -q 'fm-pre-w4-cex-fm50'; then
  echo "ERROR: mount still present"
  mount | grep 'fm-pre-w4-cex-fm50'
  exit 1
fi
rm -rf /var/tmp/fm-pre-w4-cex-fm50
mkdir -p /var/tmp/fm-pre-w4-cex-fm50
df -h
