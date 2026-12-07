#!/bin/bash
set -eu
D=/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2563-r2
H="$D/build/原名"
export LEAN_PATH=/tmp/fm-pre-verify-2563-r2-kernel/audited/.lake/build/lib/lean
p=/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages
for f in "$p"/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$f"; done
lean="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
cd "$H"
rc=0
for f in "$D"/{现行引用,投影与简写,双窗核验}.lean; do "$lean" -j2 "$f" || rc=1; done
export LEAN_PATH="$H:$LEAN_PATH"
for f in Reachability ReachableTrend Sublist R9Tracking Lemmas Scope CloseoutWitnesses Regression Internal; do
 if [[ $f == Regression ]]; then opt=(-o Regression.olean); else opt=(); fi
 echo "$f"
 "$lean" -j2 "${opt[@]}" "$f.lean" || rc=1
done
exit "$rc"
