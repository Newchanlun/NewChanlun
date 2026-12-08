#!/usr/bin/env bash
set -euo pipefail
root=/var/tmp/fm-pre-w4-draft-fm30-settled
test "$(realpath "$root")" = "$root"
test -O "$root"
if test -d "$root/repo/formal_math/.lake/packages"; then
  packages="$root/repo/formal_math/.lake/packages"
  test "$(realpath "$packages")" = "$packages"
  find "$packages" -xdev -type d -user "$(id -u)" ! -perm -u=w -exec chmod u+w {} +
fi
rm -rf --one-file-system -- "$root"
test ! -e "$root"
printf '已清理 OrbStack 本任务的独占检出、预编译依赖副本和构建产物。\n'
