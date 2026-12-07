#!/usr/bin/env bash
set -u
cd "$(dirname "$0")"
BASE="beca2bbd4b39f744ce1a535136cd449c97fa8a3f"
HEAD="$(git -C "$PWD/checkout" rev-parse HEAD)"
WORKDIR="/tmp/fm-pre-2558-audit-gate-r3"
orb bash -c "if [ -d '$WORKDIR' ]; then chmod -R u+w '$WORKDIR' && rm -rf '$WORKDIR'; fi"
orb python3 -I "$PWD/checkout/formal_math/verification/runner/run.py" \
  --repo "$PWD/checkout" \
  --base "$BASE" \
  --head "$HEAD" \
  --branch audit/2558-b7-refutations \
  --workdir "$WORKDIR" \
  --packages /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages \
  > gates.log 2>&1
rc=$?
echo "$rc" > gates_exit.txt
exit "$rc"
