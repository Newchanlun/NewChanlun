#!/bin/bash
set -euo pipefail
w=/var/tmp/fm-pre-verify-2646-r2
p="$w/repo/formal_math/.lake/packages"
[ "$(realpath "$w")" = "$w" ]
sudo -n umount "$p"
if findmnt -rn -o TARGET | awk -v w="$w" '$0==w || index($0,w"/")==1 {hit=1} END {exit !hit}'; then
 echo '目录下仍有挂载，停止清理' >&2; exit 1
fi
cd /var/tmp
rm -rf -- "$w"
test ! -e "$w"
