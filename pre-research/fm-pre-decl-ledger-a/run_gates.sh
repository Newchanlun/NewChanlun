#!/usr/bin/env bash
set -u
cd "$(dirname "$0")"
BASE="$(git -C "$PWD/checkout" merge-base origin/main HEAD)"
HEAD="$(git -C "$PWD/checkout" rev-parse HEAD)"
echo "BASE=$BASE" > logs/gates_meta.txt
echo "HEAD=$HEAD" >> logs/gates_meta.txt
echo "PATCH_ID=$(git -C "$PWD/checkout" diff "$BASE" "$HEAD" | git patch-id --stable | awk '{print $1}')" >> logs/gates_meta.txt
orb sh -c 'chmod -R u+w /tmp/fm-pre-decl-ledger-a-gate 2>/dev/null || true; rm -rf /tmp/fm-pre-decl-ledger-a-gate'
orb python3 -I "$PWD/checkout/formal_math/verification/runner/run.py" \
  --repo "$PWD/checkout" \
  --base "$BASE" \
  --head "$HEAD" \
  --branch decl/ledger-closeout-a \
  --workdir /tmp/fm-pre-decl-ledger-a-gate \
  --packages /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages \
  > logs/gates.log 2>&1
rc=$?
echo "$rc" > logs/gates_exit.txt
orb sh -c 'chmod -R u+w /tmp/fm-pre-decl-ledger-a-gate 2>/dev/null || true; rm -rf /tmp/fm-pre-decl-ledger-a-gate'
exit "$rc"
