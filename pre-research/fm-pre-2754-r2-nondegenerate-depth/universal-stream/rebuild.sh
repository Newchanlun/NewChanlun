#!/usr/bin/env bash
# 重放通用流，固定层依赖只读。
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P)
fixed=${STREAM_OLEAN_DIR:?请提供同版固定深度包的完整构建目录}
test -f "$fixed/Infinite.olean" || { echo '固定深度包缺少 Infinite.olean' >&2; exit 2; }
out=${BUILD_DIR:?请提供新的仓外目录}
mkdir "$out"
export LEAN_PATH="$out:$fixed:${MATHLIB_SEARCH_PATH:?请提供配套 Mathlib 的 Lean 搜索路径}"
lean=${LEAN_BIN:?请提供 Lean 4.36.0 可执行文件}
for f in Spine Towers Readout Nested Universal; do
  "$lean" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -R "$src" -o "$out/$f.olean" "$src/$f.lean"
done
"$lean" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -R "$src" "$src/Checks.lean"
