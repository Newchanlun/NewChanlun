#!/bin/zsh
# 在新目录借冻结基线的 Chan / ChanLab 库，从随包源件重建 B11/C6。
set -eu
here=${0:A:h}
: "${PROJECT_ROOT:?设为 3e405c318c 的 NewChanlun 基线工作区}"
: "${X46_FRESH_PARENT:?设为不存在的输出目录}"
r=${PROJECT_ROOT:A}
[[ $(git -C "$r" rev-parse HEAD) == 3e405c318cab255d489c39f8c11a07b8232dd5b7 ]]
new=${X46_FRESH_PARENT:A}; mkdir "$new"; mkdir "$new/frozen"; tar xzf "$here/upstream/top-center-read-proof.tar.gz" -C "$new/frozen"
: "${MATHLIB_SEARCH_PATH:?设为同版 Mathlib 和传递依赖的绝对搜索路径串}"
export PROJECT_ROOT="$r" BUILD_DIR="$new/candidate"
export CHAN_OLEAN_DIR="${CHAN_OLEAN_DIR:-$r/formal_math/.lake/build/lib/lean}"
export LAB_OLEAN_DIR="${LAB_OLEAN_DIR:-$r/formal_lab/.lake/build/lib/lean}"
unset BAR_OLEAN_DIR CENTER_OLEAN_DIR EXEC_SOURCE
zsh "$new/frozen/rebuild.zsh"
print -- "重建完毕。再以 X46_PARENT=$new、X46_PROJECT_LIBS=${CHAN_OLEAN_DIR}:${LAB_OLEAN_DIR}、X46_MATHLIB=同上运行 replay.zsh。"
