#!/bin/zsh
set -eu
cd ${0:A:h}
mkdir -p build
roots=(/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0/*/.lake/build/lib/lean(N))
export LEAN_PATH="$PWD/build:${MATHLIB_SEARCH_PATH:-${(j.:.)roots}}"
lean=${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}
"$lean" --version
if (( $# == 0 )); then set -- FundFills Voices Targets Reader Priority Crossing Examples Consumer; fi
for m in "$@"; do
 echo "编译 $m"
 "$lean" -j1 -DwarningAsError=true -R . "$m.lean" -o "build/$m.olean"
done
