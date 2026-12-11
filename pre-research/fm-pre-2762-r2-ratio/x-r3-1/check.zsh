#!/bin/zsh
set -euo pipefail
cd "${0:A:h}"
if [[ -z "${LEAN_PATH:-}" ]]; then
  src=${X3_FORMAL_REPO:-/Volumes/AgentStorage/fm-2753-r2/review-fin-call-replication-port.MFgFAS/src}
  lib="$src/formal_math/.lake"
  deps=("$lib"/packages/*/.lake/build/lib/lean(N))
  export LEAN_PATH="$src/formal_lab/.lake/build/lib/lean:$lib/build/lib/lean:${(j.:.)deps}"
fi
lean=${LEAN_BIN:-$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean}
"$lean" --version
"$lean" -j1 -M3300 -DwarningAsError=true Checks.lean
