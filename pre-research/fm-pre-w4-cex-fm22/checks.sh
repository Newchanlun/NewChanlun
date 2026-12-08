#!/bin/bash
set -u
d=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm22
cd "$d"
: > codes.log
for f in "$@"; do
  start=$(date +%s)
  timeout 900 bash run.sh "$d/$f.lean" > "$f.log" 2>&1
  rc=$?
  echo "$f rc=$rc secs=$(( $(date +%s) - start ))" >> codes.log
done
cat codes.log
