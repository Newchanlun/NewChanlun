#!/bin/zsh
set -euo pipefail
D=${0:A:h}
: ${MULTI:="/Volumes/AgentStorage/fm-2753-r2/sector-multicut-descent"}
: ${TREE:="/Volumes/AgentStorage/fm-2753-r2/sector-tree-descent"}
: ${QSC:="/Volumes/AgentStorage/fm-2753-r2/query-segment-center"}
: ${PACKAGES:="/Volumes/AgentStorage/fm-2753-r2/review-fin-call-replication-port.MFgFAS/src/formal_math/.lake/packages"}
: ${LEAN_BIN:="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"}
P=("$D/build" "${MULTI:A}/build" "${TREE:A}/build" "${QSC:A}/verified/local" "${QSC:A}/verified/native" "${PACKAGES:A}"/*/.lake/build/lib/lean(N))
export LEAN_PATH="${(j.:.)P}"
cd "$D"
exec "$LEAN_BIN" -j1 -DwarningAsError=true "$@"
