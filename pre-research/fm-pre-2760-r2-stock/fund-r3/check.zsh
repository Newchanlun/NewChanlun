#!/bin/zsh
set -euo pipefail
cd "${0:A:h}"
mkdir -p build
tar -xOf evidence/正股逐腿证明包.tar.gz FundFills.lean > build/FundFills.lean
roots=(/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0/*/.lake/build/lib/lean(N))
export LEAN_PATH="$PWD/build:${MATHLIB_SEARCH_PATH:-${(j.:.)roots}}"
lean=${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}
"$lean" --version
(cd build && "$lean" -j1 -DwarningAsError=true -R . FundFills.lean -o FundFills.olean)
"$lean" -j1 -DwarningAsError=true -R . FundR3.lean
