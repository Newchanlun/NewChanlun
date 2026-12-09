#!/usr/bin/env bash
set -euo pipefail
IN="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm51/inputs"
mkdir -p "$IN"

fetch() {
  local path="$1"
  local ref="$2"
  local out="$3"
  gh api "repos/Newchanlun/NewChanlun/contents/${path}?ref=${ref}" -H "Accept: application/vnd.github.raw" > "${IN}/${out}"
}

fetch "pack/w4-stmts/draft/Fm51Stmts.revised.lean" "60ef700e31ab17f3a4d35cbab7a09c63ddd01024" "Fm51Stmts.revised.lean"
fetch "pack/w4-stmts/draft/Fm51Witnesses.revised.lean" "60ef700e31ab17f3a4d35cbab7a09c63ddd01024" "Fm51Witnesses.revised.lean"
fetch "pack/w4-stmts/draft/Fm51Stmts.lean" "94d49aba16e4d220ff30449b92ba3f2487204465" "Fm51Stmts.draft.lean"
fetch "pack/w4-stmts/draft/Fm51Witnesses.lean" "94d49aba16e4d220ff30449b92ba3f2487204465" "Fm51Witnesses.draft.lean"
fetch "pack/w4-stmts/cex-local/fm51/REPORT.md" "60ef700e31ab17f3a4d35cbab7a09c63ddd01024" "cex_REPORT.md"
fetch "pack/w4-stmts/cex-local/fm51/inertia_macd_bounds.py" "60ef700e31ab17f3a4d35cbab7a09c63ddd01024" "inertia_macd_bounds.py"
fetch "pre-research/fm-pre-w4-draft-fm51/REPORT.md" "cb09b3cd739b37ca45857d89a4f0cc393d7fe306" "draft_REPORT.md"

gh issue view 2730 --repo Newchanlun/NewChanlun --comments > "${IN}/issue_2730.txt"

shasum -a 256 "${IN}/Fm51Stmts.revised.lean" "${IN}/Fm51Witnesses.revised.lean" "${IN}/Fm51Stmts.draft.lean" "${IN}/Fm51Witnesses.draft.lean"
