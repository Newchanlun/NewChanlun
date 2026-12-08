#!/bin/bash
set -euo pipefail
task=/var/tmp/fm-pre-w4-cex-fm30-delay
cache="$task/repo/formal_math/.lake/packages"
test -O "$task"
test "$(realpath "$task")" = "$task"
test "$(realpath "$cache")" = "$cache"
test "$(stat -c %d "$cache")" = "$(stat -c %d "$task")"
find "$cache" -xdev -type d -user "$(id -un)" -exec chmod u+w {} +
rm -rf -- "$task"
test ! -e "$task"
printf '%s\n' 'Orb 任务目录已清理。'
