#!/usr/bin/env bash
set -euo pipefail
d=/var/tmp/fm-pre-w4-supp-20-40a
repo="$d/repo"
base=37cb70ab3d02c490e6c244e5d694de530c5bad6b
git -C "$repo" diff --exit-code "$base" -- formal_math/Chan/{Proxy,Defs,Hypotheses}
test -z "$(git -C "$repo" status --porcelain)"
printf '%s\n' '受保护目录与基线一致；隔离检出无未提交改动。'
find "$repo/formal_math/.lake/packages" -type d -exec chmod u+w {} +
rm -rf -- "$d"
test ! -e "$d"
printf '%s\n' '本任务的 OrbStack 检出、业务构建产物与依赖副本均已清理。'
