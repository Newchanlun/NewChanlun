#!/usr/bin/env bash
# 用给定的上游模块重放本包；外部缓存只读。
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P)
fixed=${FIXED_OLEAN_DIR:?请提供同版固定层流模块目录}
universal=${UNIVERSAL_OLEAN_DIR:?请提供同版通用流模块目录}
out=${BUILD_DIR:?请提供尚不存在的仓外输出目录}
test -f "$fixed/Infinite.olean" && test -f "$universal/Universal.olean" || { echo '上游缺少 Infinite.olean 或 Universal.olean。' >&2; exit 2; }
mkdir "$out"
export LEAN_PATH="$out:$universal:$fixed:${MATHLIB_SEARCH_PATH:?请提供配套 Mathlib 搜索路径}"
lean=${LEAN_BIN:?请提供 Lean 4.36.0 可执行文件}
for f in Chart StageMap Labels Bounded Audit; do
  "$lean" -j1 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -R "$src" -o "$out/$f.olean" "$src/$f.lean"
done
