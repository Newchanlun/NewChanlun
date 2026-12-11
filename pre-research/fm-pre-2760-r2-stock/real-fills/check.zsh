#!/bin/zsh
set -euo pipefail
cd "${0:A:h}"
roots=(/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0/*/.lake/build/lib/lean(N))
export LEAN_PATH="$PWD/build:${MATHLIB_SEARCH_PATH:-${(j.:.)roots}}"
lean=${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}
mkdir -p build
"$lean" --version
"$lean" -j1 -DwarningAsError=true -R . FundFills.lean -o build/FundFills.olean
"$lean" -j1 -DwarningAsError=true Examples.lean
"$lean" -j1 -DwarningAsError=true Axioms.lean
