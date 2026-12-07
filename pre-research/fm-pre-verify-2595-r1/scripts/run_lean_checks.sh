#!/usr/bin/env bash
set -euo pipefail
WORK="/Volumes/AgentStorage/fm/work/fm-pre-verify-2595-r1"
REPO="$WORK/checkout"
V="/var/tmp/fm-pre-verify-2595-r1-volume"
HEAD="$(git -C "$REPO" rev-parse HEAD)"

{
  echo "HEAD=$HEAD"
  date -u +"STARTED_UTC=%Y-%m-%dT%H:%M:%SZ"
} > "$WORK/logs/lean_checks_meta.txt"

orb bash -c '
  set -euo pipefail
  V="/var/tmp/fm-pre-verify-2595-r1-volume"
  WORK="$1"
  LEAN="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean"
  p="$V/gate/audited/.lake/build/lib/lean"
  for i in "$V"/packages/*/.lake/build/lib/lean; do
    if [ -d "$i" ]; then
      p="$p:$i"
    fi
  done
  export LEAN_PATH="$p"
  "$LEAN" "$WORK/scripts/check_refs.lean" > "$WORK/logs/check_refs.log" 2>&1
  echo "check_refs EXIT=$?"
  "$LEAN" "$WORK/scripts/counterexamples.lean" > "$WORK/logs/counterexamples.log" 2>&1
  echo "counterexamples EXIT=$?"
' _ "$WORK"

date -u +"FINISHED_UTC=%Y-%m-%dT%H:%M:%SZ" >> "$WORK/logs/lean_checks_meta.txt"
cat "$WORK/logs/lean_checks_meta.txt"
