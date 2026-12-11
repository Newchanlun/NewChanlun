# 由 replay.zsh 或 lean.zsh source；只读外部已编译的 Mathlib 依赖。
set -euo pipefail
D=${0:A:h}
: ${REPO:=$PWD}
: ${PACKAGES:=$REPO/formal_math/.lake/packages}
: ${LEAN_BIN:=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}
REPO=${REPO:A}
PACKAGES=${PACKAGES:A}
export LEAN_BIN=${LEAN_BIN:A}
ds=("$D/build" "$D/build/project" "$PACKAGES"/*/.lake/build/lib/lean(N))
export LEAN_PATH="${(j.:.)ds}"
cd "$D"
