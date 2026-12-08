#!/usr/bin/env bash
set -euo pipefail
task=/var/tmp/fm-pre-w4-audit-draft-fm83
mount="$task/repo/formal_math/.lake/packages"
test ! -L "$task"
if mountpoint -q "$mount"; then
  findmnt -n -o OPTIONS --mountpoint "$mount" | grep -Eq '(^|,)ro(,|$)'
  sudo -n umount "$mount"
fi
rm -rf -- "$task"
test ! -e "$task"
printf '已卸载本任务金源只读入口并清理独立检出。\n'

