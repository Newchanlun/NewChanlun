#!/bin/zsh
set -eu
D=${0:A:h}
: ${BASE_LIB:=/Volumes/AgentStorage/fm-2753-r2/joint-recursion-policy/build}
: ${CLOCK_LIB:=/Volumes/AgentStorage/review-2754-bounded-gpt.elDuory3/build}
: ${PKGS:=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0}
: ${LEAN_BIN:=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}
: ${BUILD_DIR:=$D/build}
mkdir -p "$BUILD_DIR"; B=${BUILD_DIR:A}; libs=("$PKGS"/*/.lake/build/lib/lean(N))
export LEAN_PATH="$B:$BASE_LIB:$CLOCK_LIB/new:$CLOCK_LIB/original/new:$CLOCK_LIB/original/base:${(j.:.)libs}"
cd "$D/src"; "$LEAN_BIN" --version
if [[ ${1-} == export ]]; then shift; "$LEAN_BIN" -M2400 -j1 --run TapeOut.lean "$@"; exit; fi
ms=("$@"); (( $# )) || ms=(Independent License Rotate Criterion Conservation Origin Market Experiments Identity Window Chain TapeOut)
for m in ${ms[@]}; do echo "编译 $m"; "$LEAN_BIN" -M2400 -j1 -DwarningAsError=true -DautoImplicit=false -R . -o "$B/$m.olean" "$m.lean"; done
