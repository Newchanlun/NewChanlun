#!/usr/bin/env bash
set -euo pipefail

OUT="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm25/inputs"
mkdir -p "$OUT"

fetch_raw() {
  local path="$1"
  local ref="$2"
  local dest="$3"
  local attempt=1
  while [ $attempt -le 5 ]; do
    if gh api "repos/Newchanlun/NewChanlun/contents/${path}?ref=${ref}" \
      -H "Accept: application/vnd.github.raw" > "${OUT}/${dest}.tmp" 2>/dev/null; then
      mv "${OUT}/${dest}.tmp" "${OUT}/${dest}"
      return 0
    fi
    attempt=$((attempt + 1))
    sleep 1
  done
  echo "Failed to fetch ${path}" >&2
  return 1
}

fetch_raw "pack/w4-stmts/draft/Fm25Stmts.revised.lean" "2730543d281060f9e4cc16141b7da667499b8670" "Fm25Stmts.revised.lean"
fetch_raw "pack/w4-stmts/draft/Fm25Witnesses.revised.lean" "2730543d281060f9e4cc16141b7da667499b8670" "Fm25Witnesses.revised.lean"
fetch_raw "pack/w4-stmts/draft/Fm25Stmts.lean" "640664c5af670eb257729f395e2e3a662a045a8e" "Fm25Stmts.orig.lean"
fetch_raw "pack/w4-stmts/draft/Fm25Witnesses.lean" "640664c5af670eb257729f395e2e3a662a045a8e" "Fm25Witnesses.orig.lean"
fetch_raw "pack/w4-stmts/cex-local/fm25/REPORT.md" "2730543d281060f9e4cc16141b7da667499b8670" "cex_REPORT.md"
fetch_raw "pre-research/fm-pre-w4-draft-fm25/REPORT.md" "92faea2562312d61798a23fc038602974b8a0d86" "draft_REPORT.md"

attempt=1
while [ $attempt -le 5 ]; do
  if gh issue view 2708 --repo Newchanlun/NewChanlun --comments > "${OUT}/issue-2708.md.tmp" 2>/dev/null; then
    mv "${OUT}/issue-2708.md.tmp" "${OUT}/issue-2708.md"
    break
  fi
  attempt=$((attempt + 1))
  sleep 1
done

shasum -a 256 "${OUT}/Fm25Stmts.revised.lean" "${OUT}/Fm25Witnesses.revised.lean" "${OUT}/Fm25Stmts.orig.lean" "${OUT}/Fm25Witnesses.orig.lean"
