#!/bin/bash
set -euo pipefail
path=/var/tmp/fm-pre-verify-2635-r1
test -d "$path"
test "$(realpath "$path")" = "$path"
if findmnt -nro TARGET | awk -v path="$path" '$0==path || index($0,path "/")==1 {found=1} END{exit !found}'; then
 echo "目录含挂载点，未删除"; exit 1
fi
cd /
rm -rf -- "$path"
test ! -e "$path"
echo '本轮 Orb 工作目录已清理。'
