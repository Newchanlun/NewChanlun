#!/usr/bin/env bash
set -u
WORK="/Volumes/AgentStorage/fm/work/fm-pre-decl-ledger-b-rework"
REPO="$WORK/checkout"
BASE="$(git -C "$REPO" merge-base origin/main HEAD)"
HEAD="$(git -C "$REPO" rev-parse HEAD)"
PATCH_ID="$(git -C "$REPO" diff "$BASE" "$HEAD" | git patch-id --stable | awk '{print $1}')"
ORB_PKGS="/var/tmp/fm-pre-decl-ledger-b-rework-pkgs"
ORB_WORK="/tmp/fm-pre-decl-ledger-b-rework-gate"

{
  echo "BASE=$BASE"
  echo "HEAD=$HEAD"
  echo "PATCH_ID=$PATCH_ID"
  echo "BRANCH=decl/ledger-closeout-b"
  echo "ROLE=decl"
  echo "PACKAGES_SOURCE=$WORK/packages-cow"
  echo "PACKAGES_RUNTIME=$ORB_PKGS"
  date -u +"STARTED_UTC=%Y-%m-%dT%H:%M:%SZ"
} > "$WORK/logs/gates_meta.txt"

cleanup() {
  orb sh -c "chmod -R u+w '$ORB_WORK' '$ORB_PKGS' 2>/dev/null || true; rm -rf '$ORB_WORK' '$ORB_PKGS'"
}
trap cleanup EXIT

cleanup
orb sh -c "cp -a '$WORK/packages-cow' '$ORB_PKGS'"
cp_rc=$?
if [ "$cp_rc" -ne 0 ]; then
  echo "cp -a to $ORB_PKGS failed with $cp_rc" > "$WORK/logs/gates.log"
  echo "$cp_rc" > "$WORK/logs/gates_exit.txt"
  exit "$cp_rc"
fi

orb python3 -I "$REPO/formal_math/verification/runner/run.py" \
  --repo "$REPO" \
  --base "$BASE" \
  --head "$HEAD" \
  --branch decl/ledger-closeout-b \
  --workdir "$ORB_WORK" \
  --packages "$ORB_PKGS" \
  > "$WORK/logs/gates.log" 2>&1
rc=$?
echo "$rc" > "$WORK/logs/gates_exit.txt"
date -u +"FINISHED_UTC=%Y-%m-%dT%H:%M:%SZ" >> "$WORK/logs/gates_meta.txt"
exit "$rc"
