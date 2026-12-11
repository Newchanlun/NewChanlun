set -euo pipefail
D=${0:A:h}
: ${PACKAGES:="/Volumes/AgentStorage/fm-2753-r2/review-fin-call-replication-port.MFgFAS/src/formal_math/.lake/packages"}
: ${LEAN_BIN:="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"}
export PACKAGES=${PACKAGES:A} LEAN_BIN=${LEAN_BIN:A}
P=("$D/verified/local" "$D/verified/native" "$PACKAGES"/*/.lake/build/lib/lean(N))
export LEAN_PATH="${(j.:.)P}"
cd "$D"
