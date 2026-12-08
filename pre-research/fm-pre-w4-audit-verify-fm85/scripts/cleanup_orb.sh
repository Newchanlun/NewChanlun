#!/usr/bin/env bash
set -euo pipefail
TARGET="/var/tmp/fm-pre-w4-audit-verify-fm85"
if [ -d "$TARGET" ]; then
  find "$TARGET" \( -type d -o -type f \) -exec chmod u+w {} +
  rm -rf "$TARGET"
fi
test ! -e "$TARGET"
echo "ORB_CLEANUP_OK"
