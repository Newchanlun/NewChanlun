#!/bin/sh
# CORE_PATH 为按 check.sh 已编的三个本件/项目目录加第三方 Lean 搜索路径。
set -eu
D=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
: "${LEAN_PATH:?指定已复建的本件、冻结库及第三方库搜索路径}" "${LEAN_BIN:=lean}"
exec "$LEAN_BIN" --run "$D/source/PrintCycle.lean"
