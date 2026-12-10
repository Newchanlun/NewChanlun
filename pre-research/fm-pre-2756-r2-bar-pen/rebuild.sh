#!/usr/bin/env bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P)
: "${CHAN_OLEAN_DIR:?请指定工程模块根}" "${MATHLIB_SEARCH_PATH:?请指定同版 Mathlib 模块路径}" "${LEAN_BIN:?请指定 Lean 4.36.0 可执行文件}" "${BUILD_DIR:?请指定尚不存在的绝对目录}"
test -f "$CHAN_OLEAN_DIR/Chan/Defs/Base/Instance.olean" || { echo '缺少基线 Base.Instance 模块。' >&2; exit 2; }
mkdir "$BUILD_DIR"; cd "$BUILD_DIR"; mkdir W5BarPen
if [ -n "${ORIGINAL_EXEC:-}" ]; then
  python3 "$src/extract.py" "$ORIGINAL_EXEC" "$BUILD_DIR/extracted.lean"
  cmp "$src/Original.lean" "$BUILD_DIR/extracted.lean"
fi
export LEAN_PATH="$CHAN_OLEAN_DIR:$BUILD_DIR:$MATHLIB_SEARCH_PATH"
"$LEAN_BIN" --version
for m in Original Windows Edge FractalProof PenProof Use; do
  # 只给本包模块的 import 加前缀，不改原 Lean 文件及证明正文。
  sed -E 's/^import (Original|Windows|Edge|FractalProof|PenProof|Use)$/import W5BarPen.\1/' "$src/$m.lean" > "W5BarPen/$m.lean"
  "$LEAN_BIN" -j1 -R "$BUILD_DIR" -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -o "W5BarPen/$m.olean" "W5BarPen/$m.lean"
done
mkdir external; cp "$src/ReadBarPen.lean" external/; cd external
"$LEAN_BIN" -j1 -DwarningAsError=true ReadBarPen.lean
