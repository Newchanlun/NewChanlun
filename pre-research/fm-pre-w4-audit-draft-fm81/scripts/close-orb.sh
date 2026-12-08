#!/bin/bash
set -euo pipefail
root=/var/tmp/fm-pre-w4-audit-draft-fm81
test "$(realpath "$root")" = "$root"
gitdir="$root/src"
cache="$gitdir/formal_math/.lake/packages"
test "$(git -C "$gitdir" rev-parse HEAD)" = 37cb70ab3d02c490e6c244e5d694de530c5bad6b
test "$(realpath "$cache")" = "$cache"
test -z "$(GIT_OPTIONAL_LOCKS=0 git -C "$gitdir" diff --name-only HEAD -- formal_math)"
GIT_OPTIONAL_LOCKS=0 git -C "$gitdir" status --short --untracked-files=all -- formal_math
find "$cache" -type d -exec chmod u+w {} +
cd /var/tmp
rm -rf -- "$root"
test ! -e "$root"
printf '已清理本任务的 Orb 检出、依赖副本和构建输出。\n'
