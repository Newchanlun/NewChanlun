#!/usr/bin/env bash
set -u
WORK="/Volumes/AgentStorage/fm/work/fm-pre-2296-second-scope"
REPO="$WORK/repo"
V="/var/tmp/fm-pre-2296-second-scope-volume"
BASE="$(git -C "$REPO" merge-base origin/main HEAD)"
HEAD="$(git -C "$REPO" rev-parse HEAD)"
PATCH_ID="$(git -C "$REPO" diff "$BASE" "$HEAD" | git patch-id --stable | awk '{print $1}')"

{
  echo "BASE=$BASE"
  echo "HEAD=$HEAD"
  echo "PATCH_ID=$PATCH_ID"
  echo "BRANCH=decl/2296-second-point-scope"
  echo "ROLE=decl"
  echo "PACKAGES_RUNTIME=$V/packages"
  date -u +"STARTED_UTC=%Y-%m-%dT%H:%M:%SZ"
} > "$WORK/logs/gates_meta.txt"

orb sh -c "chmod -R u+w '$V/gate' 2>/dev/null || true; rm -rf '$V/gate'"
orb python3 -I "$REPO/formal_math/verification/runner/run.py" \
  --repo "$REPO" \
  --base "$BASE" \
  --head "$HEAD" \
  --branch decl/2296-second-point-scope \
  --workdir "$V/gate" \
  --packages "$V/packages" \
  > "$WORK/logs/gates.log" 2>&1
rc=$?
echo "$rc" > "$WORK/logs/gates_exit.txt"
date -u +"FINISHED_UTC=%Y-%m-%dT%H:%M:%SZ" >> "$WORK/logs/gates_meta.txt"
cat "$WORK/logs/gates_meta.txt"
echo "GATES_EXIT=$rc"
exit "$rc"
