#!/bin/zsh
set -euo pipefail
cd ${0:A:h}
repo=${1:?请传入含指定主线对象的 NewChanlun 仓库绝对路径}
rev=eb5186921d68b154185e9fa62698b6c561083e36
for f in ChanLab/**/*.lean lean-toolchain; do
  git -C "$repo" show "$rev:formal_lab/$f" | cmp - "$f"
  echo "$rev:formal_lab/$f"
done
git -C "$repo" show "$rev:formal_lab/lake-manifest.json" | cmp - baseline-manifest.json
echo "$rev:formal_lab/lake-manifest.json"
