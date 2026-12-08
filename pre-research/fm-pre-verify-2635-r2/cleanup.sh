#!/bin/bash
set -eu
root=/var/tmp/fm-pre-verify-2635-r2
test "$(realpath "$root")" = "$root"
test -d "$root/repo/.git"
if findmnt -rn -o TARGET | awk -v r="$root" '$0==r || index($0,r"/")==1 {seen=1} END{exit !seen}'; then
  echo '发现挂载点，停止清理' >&2
  exit 1
fi
cd /var/tmp
find "$root" -xdev -type d -exec chmod u+w {} +
rm -rf --one-file-system -- "$root"
test ! -e "$root"
printf '已清理 %s\n' "$root"
