#!/usr/bin/env bash
set -u
cd "$(dirname "$0")"
BASE="acd29594bf85431ada5fe198b5e261c01bff5556"
HEAD="$(git -C "$PWD/checkout" rev-parse HEAD)"
echo "BASE=$BASE" > gates_meta.txt
echo "HEAD=$HEAD" >> gates_meta.txt
echo "PATCH_ID=$(git -C "$PWD/checkout" diff "$BASE" "$HEAD" | git patch-id --stable | awk '{print $1}')" >> gates_meta.txt
orb sh -c 'chmod -R u+w /tmp/fm-pre-2570-land-gate* 2>/dev/null || true; rm -rf /tmp/fm-pre-2570-land-gate*'
orb python3 -I "$PWD/checkout/formal_math/verification/runner/run.py" \
  --repo "$PWD/checkout" \
  --base "$BASE" \
  --head "$HEAD" \
  --branch proof/2570-direction-readers \
  --workdir /tmp/fm-pre-2570-land-gate-r6 \
  --packages /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages \
  > gates.log 2>&1
rc=$?
echo "$rc" > gates_exit.txt
orb sh -c 'chmod -R u+w /tmp/fm-pre-2570-land-gate-r6 2>/dev/null || true; rm -rf /tmp/fm-pre-2570-land-gate-r6'
exit "$rc"
