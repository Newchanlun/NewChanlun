#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
test -s comment-url.txt
r=/Volumes/AgentStorage/fm/work/verify-2607-r1
p=$r-packages
s=$r-devskim
ram=/tmp/fm-pre-verify-2607-r1
for x in "$p" "$r" "$s"; do test "$(realpath "$x")" = "$x"; done
test "$(orb realpath "$ram")" = "$ram"
orb -u root rm -rf -- "$ram"
find "$p" -type d -exec chmod u+w {} +
rm -rf -- "$p" "$s" "$r"
orb test ! -e "$ram"
for x in "$p" "$r" "$s"; do test ! -e "$x"; done
printf '本轮独占副本、内存盘工作目录、扫描目录与独立克隆已清理。\n'
