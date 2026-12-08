#!/usr/bin/env bash
set -euo pipefail

TARGET="/var/tmp/fm-pre-w4-audit-verify-fm80"
if [ -d "$TARGET" ]; then
  chmod -R u+w "$TARGET"
  rm -rf "$TARGET"
fi
test ! -e "$TARGET"
echo "CLEANED: $TARGET"
df -h /var/tmp
