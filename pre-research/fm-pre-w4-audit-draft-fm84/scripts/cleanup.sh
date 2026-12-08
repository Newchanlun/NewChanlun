#!/usr/bin/env bash
set -euo pipefail
root=/var/tmp/fm-pre-w4-audit-draft-fm84
test -d "$root/repo/.git"
cd /var/tmp
find "$root/repo/formal_math/.lake/packages" -xdev -type d -exec chmod u+w {} +
rm -rf -- "$root"
test ! -e "$root"
df -h /var/tmp
