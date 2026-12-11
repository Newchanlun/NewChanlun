#!/bin/zsh
set -eu
cd ${0:A:h}
: ${JOINT:=/Volumes/AgentStorage/fm-2753-r2/joint-recursion-policy/build}
: ${CLOCK_LIB:=/Volumes/AgentStorage/review-2754-bounded-gpt.elDuory3/build}
: ${PKGS:=/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0}
: ${LEAN_BIN:=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}
libs=("$PKGS"/*/.lake/build/lib/lean(N))
export LEAN_PATH="$JOINT:$CLOCK_LIB/new:$CLOCK_LIB/original/new:$CLOCK_LIB/original/base:${(j.:.)libs}"
"$LEAN_BIN" --version
"$LEAN_BIN" -M2300 -j1 -DwarningAsError=true Regroup.lean
