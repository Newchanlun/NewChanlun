#!/bin/zsh
set -eu
cd "${0:A:h}"
: ${PACKAGES:=/Volumes/AgentStorage/fm-2753-r2/review-fin-call-replication-port.MFgFAS/src/formal_math/.lake/packages}
: ${LEAN_BIN:=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}
[[ "$("$LEAN_BIN" --version)" == *'version 4.36.0,'* ]]
[[ "$(git -C "$PACKAGES/mathlib" rev-parse HEAD)" == fc4f59e577feb1a4956671bc04ac18aaaf8cd842 ]]
ps=("$PACKAGES"/*/.lake/build/lib/lean(N))
export LEAN_PATH="${(j.:.)ps}"
"$LEAN_BIN" -j1 -DwarningAsError=true Quotient.lean
python3 -B examples.py
