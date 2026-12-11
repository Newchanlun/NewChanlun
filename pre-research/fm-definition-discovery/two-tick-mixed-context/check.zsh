#!/bin/zsh
set -eu
cd ${0:A:h}
: ${PACKAGES:=/Volumes/AgentStorage/fm-2753-r2/review-fin-call-replication-port.MFgFAS/src/formal_math/.lake/packages}
: ${LEAN:=${HOME}/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}
P=("$PACKAGES"/*/.lake/build/lib/lean(N))
export LEAN_PATH="${(j.:.)P}"
"$LEAN" --version
"$LEAN" -j1 -DwarningAsError=true TwoTick.lean
