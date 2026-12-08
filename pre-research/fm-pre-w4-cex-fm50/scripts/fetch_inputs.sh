#!/usr/bin/env bash
set -euo pipefail
BASE="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm50/inputs"
mkdir -p "$BASE"

gh issue view 2669 --repo Newchanlun/NewChanlun --comments > "$BASE/issue-2669.md"

gh api "repos/Newchanlun/NewChanlun/contents/pack/w4-stmts/draft/Fm50Stmts.lean?ref=71d887fd413ec160980edbc898dc7cf59bb67b6a" \
  -H "Accept: application/vnd.github.raw" > "$BASE/Fm50Stmts.lean"

gh api "repos/Newchanlun/NewChanlun/contents/pack/w4-stmts/draft/Fm50Witnesses.lean?ref=71d887fd413ec160980edbc898dc7cf59bb67b6a" \
  -H "Accept: application/vnd.github.raw" > "$BASE/Fm50Witnesses.lean"

gh api "repos/Newchanlun/NewChanlun/contents/pre-research/fm-pre-w4-draft-fm50/REPORT.md?ref=eb557ae63a4532358c6127526d826593745b541e" \
  -H "Accept: application/vnd.github.raw" > "$BASE/DRAFT_REPORT.md"

shasum -a 256 "$BASE/Fm50Stmts.lean" "$BASE/Fm50Witnesses.lean" "$BASE/DRAFT_REPORT.md"
