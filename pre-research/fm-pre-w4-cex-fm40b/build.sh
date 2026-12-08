#!/bin/bash
set -eu
root=/var/tmp/fm-pre-w4-cex-fm40b
cd "$root/repo/formal_math"
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
gold=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0
mkdir -p .lake/packages
if ! mountpoint -q .lake/packages; then
  sudo -n mount --bind "$gold" .lake/packages
  sudo -n mount -o remount,bind,ro .lake/packages
fi
findmnt -n -o OPTIONS --mountpoint "$PWD/.lake/packages" | grep -Eq '(^|,)ro(,|$)'
lean --version
# 直接用 Lean 读取已编译外部依赖，只构建基线项目的导入闭包。
export LEAN_PATH="$PWD/.lake/build/lib/lean"
for p in "$PWD"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$p"; done
python3 "$root/build.py" "$@"
