#!/bin/bash
set -euo pipefail
root=/var/tmp/fm-pre-w4-audit-draft-fm85
package="$root/baseline/formal_math/.lake/packages"
cd /var/tmp
if findmnt --mountpoint "$package" >/dev/null; then
  sudo -n umount "$package"
fi
if [ -d "$root/copy-interrupted" ]; then
  find "$root/copy-interrupted" -type d -exec chmod u+w {} +
fi
rm -rf -- "$root"
test ! -e "$root"
df -h .
