#!/bin/zsh
set -eu
cd ${0:A:h}
python3 overlay.py
R=/Volumes/AgentStorage/fm-2753-r2
P=("$PWD/imports" "$R/sector-context-quotient/build" "$R/sector-multicut-descent/build" "$R/sector-tree-descent/build" "$R/query-segment-center/verified/local" "$R/query-segment-center/verified/native" "$R/fund-g11-price-exit/build" "$R"/review-fin-call-replication-port.MFgFAS/src/formal_math/.lake/packages/*/.lake/build/lib/lean(N))
export LEAN_PATH="${(j.:.)P}"
"$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" -j1 -DwarningAsError=true Joint.lean
