#!/bin/bash
set -eu
d='/var/tmp/fm-pre-verify-2636-r2'
test "$(realpath "$d")" = "$d"
test -d "$d/repo/.git"
if findmnt -rn -o TARGET | awk -v p="$d" '$0==p || index($0,p"/")==1 {n++} END {exit !n}'; then
  printf '%s\n' '目录内存在挂载点，停止删除' >&2
  exit 1
fi
rm -rf --one-file-system -- "$d"
test ! -e "$d"
