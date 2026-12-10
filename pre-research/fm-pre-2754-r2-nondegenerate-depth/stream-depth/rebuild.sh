#!/usr/bin/env bash
# 只写全新的 BUILD_DIR；已编 Chan 缓存、项目和原包永不写入。
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd -P)
repo="${REPO_DIR:?请提供含 formal_math、formal_lab 的工作树}"
cache="${CHAN_OLEAN_DIR:?请提供编好的 Chan 模块的上级目录}"
math="${MATHLIB_SEARCH_PATH:?请提供与项目一致的 Mathlib 搜索路径}"
build="${BUILD_DIR:?请提供尚不存在的仓外目录}"
lean="${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}"
mkdir "$build"
mkdir -p "$build/Chan/Defs/Base" "$build/ChanLab/Proved/Tower" "$build/Scratch"
python3 - "$cache/Chan" "$build/Chan" <<'PY'
from pathlib import Path
from sys import argv
def overlay(src, dst):
    for p in src.iterdir():
        q = dst / p.name
        if q.is_dir():
            overlay(p, q)
        elif not (q.parent.name=="Base" and q.name.startswith("Instance.")):
            q.symlink_to(p.resolve())
overlay(Path(argv[1]).resolve(),Path(argv[2]))
PY
cp "$root"/../canonical-depth/*.lean "$build/"
cp "$root/vendor/Scratch/WF1M9RevLive.lean" "$build/Scratch/"
for m in Tick Track Flow Stream Infinite Reads; do cp "$root/$m.lean" "$build/"; done
cd "$build"
export LEAN_PATH="$build:$math"
run() { printf '%s\n' "+ lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false $*"; "$lean" -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false "$@"; }
"$lean" --version
run -R "$repo/formal_math" -o Chan/Defs/Base/Instance.olean "$repo/formal_math/Chan/Defs/Base/Instance.lean"
run -R "$build" -o Scratch/WF1M9RevLive.olean Scratch/WF1M9RevLive.lean
# 直接编原包实际依赖的模块，不依赖机器上先前的仓外 .olean。
for m in Cell Tile Coarse Row Zig Depth Decimal Realize Shift ScoreShift Stamps ScoreMs CellRank CanonRow Online; do
 run -R "$build" -o "$m.olean" "$m.lean"
done
for m in Evaluator Prefix; do
 run -R "$repo/formal_lab" -o "ChanLab/Proved/Tower/$m.olean" "$repo/formal_lab/ChanLab/Proved/Tower/$m.lean"
done
for m in Published Trigger CanonicalDepth; do run -R "$build" -o "$m.olean" "$m.lean"; done
for m in Tick Track Flow Stream Infinite; do run -R "$build" -o "$m.olean" "$m.lean"; done
run -R "$build" Reads.lean
printf '%s\n' '整包复建成功'
