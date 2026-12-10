#!/usr/bin/env bash
# 使用冻结的已编固定流和逐笔模块；项目依赖只读，补编的模块在新目录。
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd -P); out=${BUILD_DIR:?请提供尚不存在的绝对目录}
fixed=${STREAM_OLEAN_DIR:?请提供固定流模块目录}; ticks=${TICKS_OLEAN_DIR:?请提供逐笔模块目录}
: "${REPO_DIR:?请提供固定版 NewChanlun 检出}" "${MATHLIB_SEARCH_PATH:?请提供同版依赖搜索路径}" "${LEAN_BIN:?请提供 Lean 4.36.0 可执行文件}"
test -f "$ticks/Interface.olean" && test -f "$fixed/Stream.olean" || { echo '缺少 Interface.olean 或 Stream.olean。' >&2; exit 2; }
mkdir "$out"
# 工程包中的局部新模块须与上游 Chan/ChanLab 对象共享模块根。
python3 - "$fixed" "$out" <<'PY'
from pathlib import Path
from sys import argv
def linktree(src,dst):
    if src.is_dir():
        dst.mkdir()
        for item in src.iterdir(): linktree(item,dst/item.name)
    else:
        dst.symlink_to(src.resolve(strict=True))
for name in ('Chan','ChanLab'):
    linktree(Path(argv[1])/name,Path(argv[2])/name)
PY
cd "$out"
export LEAN_PATH="$out:$ticks:$fixed:$MATHLIB_SEARCH_PATH"
python3 "$src/prepare.py" "$REPO_DIR" ChanLab.Proved.Tower.BlockLengthBounds Chan.Proofs.BaseInstanceBasics
for m in EndLocal Decision Engine TickRow Envelope Gaps Tight Result Events; do
  "$LEAN_BIN" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -R "$src" -o "$out/$m.olean" "$src/$m.lean"
done
