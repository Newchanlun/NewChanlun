#!/bin/zsh
set -eu
D=${0:A:h}
: ${CLOCK_LIB:=/Volumes/AgentStorage/review-2754-bounded-gpt.elDuory3/build}
: ${PKGS:=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0}
: ${LEAN_BIN:=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}
: ${BUILD_DIR:=$D/build}
libs=("$PKGS"/*/.lake/build/lib/lean(N))
mkdir -p "$BUILD_DIR"; B=${BUILD_DIR:A}
export LEAN_PATH="$B:$CLOCK_LIB/new:$CLOCK_LIB/original/new:$CLOCK_LIB/original/base:${(j.:.)libs}"
cd "$D/src"; "$LEAN_BIN" --version
if [[ ${1-} == export ]]; then
  shift
  "$LEAN_BIN" -M2300 -j1 --run Export.lean "$@"
  exit
fi
ms=("$@"); (( $# )) || ms=(FundFills Voices Priority Address Screen Descent Policies Cut LotGate Continuation Delivery Capital Export)
for m in ${ms[@]}; do
 echo "编译 $m"
 "$LEAN_BIN" -M2300 -j1 -DwarningAsError=true -DautoImplicit=false -R . -o "$B/$m.olean" "$m.lean"
done
