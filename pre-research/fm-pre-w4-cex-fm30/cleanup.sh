#!/bin/bash
set -eu
base=/var/tmp/fm-pre-w4-cex-fm30
cd /var/tmp
test -d "$base/formal_math/.lake/build"
test "$(findmnt -no TARGET "$base/formal_math/.lake/packages")" = "$base/formal_math/.lake/packages"
sudo -n umount "$base/formal_math/.lake/packages"
if mountpoint -q "$base/formal_math/.lake/packages"; then exit 1; fi
python3 -c 'import shutil; shutil.rmtree("/var/tmp/fm-pre-w4-cex-fm30")'
