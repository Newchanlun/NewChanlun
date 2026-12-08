#!/usr/bin/env bash
set -euo pipefail

OUT="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm31/inputs"
mkdir -p "$OUT"

fetch_github() {
  local api_path="$1"
  local accept="$2"
  local dest="$3"
  printf 'header = "Authorization: Bearer %s"\n' "$(gh auth token)" \
    | orb -m ubuntu curl -fsSL --retry 5 --retry-all-errors --retry-delay 1 -K - -H "Accept: $accept" "https://api.github.com/$api_path" > "$dest"
}

fetch_github "repos/Newchanlun/NewChanlun/issues/2650" "application/vnd.github+json" "$OUT/issue_2650.json"
fetch_github "repos/Newchanlun/NewChanlun/issues/2650/comments?per_page=100" "application/vnd.github+json" "$OUT/issue_2650_comments.json"
fetch_github "repos/Newchanlun/NewChanlun/contents/pack/w4-stmts/draft/Fm31Stmts.lean?ref=321449b5d75e8ef9f8ff8d3aa1b494371d6b0e8f" "application/vnd.github.raw" "$OUT/Fm31Stmts.lean"
fetch_github "repos/Newchanlun/NewChanlun/contents/pack/w4-stmts/draft/Fm31Witnesses.lean?ref=321449b5d75e8ef9f8ff8d3aa1b494371d6b0e8f" "application/vnd.github.raw" "$OUT/Fm31Witnesses.lean"
fetch_github "repos/Newchanlun/NewChanlun/contents/pre-research/fm-pre-w4-draft-fm31/REPORT.md?ref=eda66454eb932fe6ed9e2b5459d24a81dff2e096" "application/vnd.github.raw" "$OUT/draft_REPORT.md"

shasum -a 256 "$OUT/Fm31Stmts.lean" "$OUT/Fm31Witnesses.lean" "$OUT/draft_REPORT.md"
