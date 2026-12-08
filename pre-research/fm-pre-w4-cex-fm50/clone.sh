#!/usr/bin/env bash
# 在 OrbStack 内运行：无 blob 稀疏克隆并检出基线
set -euo pipefail
task=/var/tmp/fm-pre-w4-cex-fm50
base=93e86d558563463f1765b880ae1eb91b454ee6b6
mkdir -p "$task/tmp"
cd "$task"
git clone -q --filter=blob:none --no-checkout https://github.com/Newchanlun/NewChanlun.git repo
cd repo
git sparse-checkout set formal_math scripts
git checkout -q "$base"
git rev-parse HEAD
