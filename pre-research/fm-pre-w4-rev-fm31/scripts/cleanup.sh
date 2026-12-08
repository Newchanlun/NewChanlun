#!/bin/bash
set -euo pipefail
task=/var/tmp/fm-pre-w4-rev-fm31
test "$(realpath "$task")" = "$task"
find "$task" -xdev -type d -user "$(id -u)" -exec chmod u+w {} +
rm -rf -- "$task"
test ! -e "$task"
echo 'Orb 临时检出与独占依赖已清理'
