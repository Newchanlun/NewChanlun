#!/usr/bin/env bash
set -u
WORK="/Volumes/AgentStorage/fm/work/fm-pre-decl-ledger-b"
REPO="$WORK/repo"
BASE="$(git -C "$REPO" merge-base origin/main HEAD)"
HEAD="$(git -C "$REPO" rev-parse HEAD)"
echo "BASE=$BASE" > "$WORK/logs/gates_meta.txt"
echo "HEAD=$HEAD" >> "$WORK/logs/gates_meta.txt"
echo "PATCH_ID=$(git -C "$REPO" diff "$BASE" "$HEAD" | git patch-id --stable | awk '{print $1}')" >> "$WORK/logs/gates_meta.txt"
orb sh -c 'chmod -R u+w /tmp/fm-pre-decl-ledger-b-gate 2>/dev/null || true; rm -rf /tmp/fm-pre-decl-ledger-b-gate'
orb python3 -I "$REPO/formal_math/verification/runner/run.py" \
  --repo "$REPO" \
  --base "$BASE" \
  --head "$HEAD" \
  --branch decl/ledger-closeout-b \
  --workdir /tmp/fm-pre-decl-ledger-b-gate \
  --packages "$WORK/packages-cow" \
  > "$WORK/logs/gates.log" 2>&1
rc=$?
echo "$rc" > "$WORK/logs/gates_exit.txt"
orb sh -c 'chmod -R u+w /tmp/fm-pre-decl-ledger-b-gate 2>/dev/null || true; rm -rf /tmp/fm-pre-decl-ledger-b-gate'
exit "$rc"
