#!/usr/bin/env bash
set -euo pipefail
TARGET=/var/tmp/fm-pre-2634-verify-2687-r3
if [ -d "$TARGET" ]; then
  find "$TARGET" -type d -exec chmod u+w {} +
  rm -rf "$TARGET"
fi
test ! -e "$TARGET"
echo "ORB_CLEAN_OK"
