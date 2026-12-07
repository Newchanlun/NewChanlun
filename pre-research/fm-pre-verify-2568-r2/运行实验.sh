#!/bin/bash
set -u
cd "$(dirname "$0")"
p=/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages
export LEAN_PATH=/tmp/fm-pre-verify-2568-r2-bound/audited/.lake/build/lib/lean
for f in "$p"/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$f"; done
lean="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
for q in "${@:-复核实验}"; do "$lean" -j2 "$q.lean" > "$q.log" 2>&1; echo "$q $?" ; done
