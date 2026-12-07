#!/usr/bin/env bash
set -u
cd "$(dirname "$0")"
BASE="ffa1f20a528b31c8e71a733b2d13e6b1436b5ecb"
HEAD="$(git -C "$PWD/checkout" rev-parse HEAD)"
orb rm -rf /tmp/fm-pre-2560-land-gate
orb python3 -I "$PWD/checkout/formal_math/verification/runner/run.py" \
  --repo "$PWD/checkout" \
  --base "$BASE" \
  --head "$HEAD" \
  --branch proof/2560-pen-invariants \
  --workdir /tmp/fm-pre-2560-land-gate \
  --packages /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages \
  > gates.log 2>&1
rc=$?
echo "$rc" > gates_exit.txt
exit "$rc"
