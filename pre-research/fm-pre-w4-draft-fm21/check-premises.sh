#!/usr/bin/env bash
set -euo pipefail
d=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm21
cd /var/tmp/fm-pre-w4-draft-fm21
f="$PWD/Premises.lean"
{
  grep -h '^import ' "$d/Fm21Stmts.lean" "$d/Fm21Witnesses.lean" | sort -u
  sed '/^import /d' "$d/Fm21Stmts.lean" "$d/Fm21Witnesses.lean"
  cat "$d/premises-body.txt"
} > "$f"
exec bash "$d/run-lean.sh" "$f"
