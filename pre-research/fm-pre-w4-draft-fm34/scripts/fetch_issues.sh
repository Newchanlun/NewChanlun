#!/usr/bin/env bash
set -euo pipefail

OUT_DIR="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm34/logs"
mkdir -p "$OUT_DIR"

fetch_issue() {
  local num="$1"
  local out="$OUT_DIR/issue-${num}.json"
  local cout="$OUT_DIR/issue-${num}-comments.json"
  for i in 1 2 3 4 5; do
    if gh api "repos/Newchanlun/NewChanlun/issues/${num}" > "$out" 2>/dev/null; then
      break
    fi
    sleep 2
  done
  for i in 1 2 3 4 5; do
    if gh api "repos/Newchanlun/NewChanlun/issues/${num}/comments?per_page=100" > "$cout" 2>/dev/null; then
      break
    fi
    sleep 2
  done
  echo "Fetched issue #${num}: body=$(wc -c < "$out")B, comments=$(wc -c < "$cout")B"
}

for n in 2709 2626 2630 2624; do
  fetch_issue "$n"
done
