#!/bin/zsh
set -euo pipefail
D=${0:A:h}
: ${QSC:="/Volumes/AgentStorage/fm-2753-r2/query-segment-center"}
: ${PACKAGES:="/Volumes/AgentStorage/fm-2753-r2/review-fin-call-replication-port.MFgFAS/src/formal_math/.lake/packages"}
: ${LEAN_BIN:="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"}
QSC=${QSC:A}; PACKAGES=${PACKAGES:A}
[[ -f "$QSC/verified/local/Cross.olean" && -f "$QSC/verified/local/Book.olean" ]] || { print -u2 "需要已构建的冻结 query-segment-center（QSC）；见 README"; exit 2; }
P=("$D/build" "$QSC/verified/local" "$QSC/verified/native" "$PACKAGES"/*/.lake/build/lib/lean(N))
export LEAN_PATH="${(j.:.)P}"
cd "$D"
exec "$LEAN_BIN" -j1 -DwarningAsError=true "$@"
