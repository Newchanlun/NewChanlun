#!/bin/zsh
set -eu
cd ${0:A:h}
if [[ -z ${MATHLIB_SEARCH_PATH:-} ]]; then
  roots=(/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0/*/.lake/build/lib/lean(N))
  (( ${#roots} > 0 )) || { echo '请设置 MATHLIB_SEARCH_PATH 为 mathlib v4.36.0 和依赖的已编译搜索路径。' >&2; exit 1; }
  export MATHLIB_SEARCH_PATH=${(j.:.)roots}
fi
export LEAN_PATH="$PWD/build:$MATHLIB_SEARCH_PATH"
lean=${LEAN_BIN:-lean}
"$lean" --version
if [[ ${1:-} == --run ]]; then shift; exec "$lean" -j1 -DwarningAsError=true -R . --run Runner.lean "$@"; fi
if (( $# == 0 )); then set -- ChanLab/Proved/Fin/FundFills ChanLab/Proved/Fin/StockVoices/Allocation G11/Execution G11/Bounds G11/Controls Consumer Runner; fi
for f in "$@"; do
  mkdir -p "build/${f:h}"
  echo "编译 $f"
  "$lean" -j1 -DwarningAsError=true -R . -o "build/$f.olean" "$f.lean"
done
