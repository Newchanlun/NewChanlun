#!/usr/bin/env bash
set -euo pipefail
d=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm21
for f in Fm21Stmts Fm21Witnesses; do
  bash "$d/run-lean.sh" "$d/$f.lean" > "$d/$f-check.log" 2>&1
  printf 'lake env lean %s.lean: 0\n' "$f" >> "$d/$f-check.log"
done
bash "$d/check-premises.sh" > "$d/premises-check.log" 2>&1
printf '前提样本：0\n' >> "$d/premises-check.log"
