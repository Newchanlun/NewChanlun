#!/usr/bin/env bash
set -euo pipefail
root=/var/tmp/fm-pre-w4-audit-draft-fm82
cd /var/tmp
test -d "$root/repo/formal_math/.lake/packages"
sudo -n umount "$root/repo/formal_math/.lake/packages"
rm -rf --one-file-system -- "$root"
test ! -e "$root"
printf '%s\n' '已卸载任务专属只读挂载点并清理该任务的 Orb 原生目录。'

