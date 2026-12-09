#!/usr/bin/env bash
set -euo pipefail

OUT="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm41/inputs"
mkdir -p "$OUT"

fetch_file() {
  local path="$1"
  local ref="$2"
  local dst="$3"
  gh api "repos/Newchanlun/NewChanlun/contents/${path}?ref=${ref}" \
    -H "Accept: application/vnd.github.raw" > "$OUT/$dst"
}

fetch_file "pack/w4-stmts/briefs/REV-FM-41.md" "c9ab2075857d962ae9e1a0c6264b48ce2a27cb98" "REV-FM-41.md"
fetch_file "pack/w4-stmts/draft/Fm41Stmts.revised.lean" "878c233afba00a468168c55fc67f87cc0a0ea14a" "Fm41Stmts.revised.lean"
fetch_file "pack/w4-stmts/draft/Fm41Witnesses.revised.lean" "878c233afba00a468168c55fc67f87cc0a0ea14a" "Fm41Witnesses.revised.lean"
fetch_file "pack/w4-stmts/cex-local/fm41/REPORT.md" "878c233afba00a468168c55fc67f87cc0a0ea14a" "CEX_REPORT.md"
fetch_file "pack/w4-stmts/draft/Fm41Stmts.lean" "15ff392c3dac3036f92b37d83570fd2a0bc6c8f8" "Fm41Stmts.draft.lean"
fetch_file "pack/w4-stmts/draft/Fm41Witnesses.lean" "15ff392c3dac3036f92b37d83570fd2a0bc6c8f8" "Fm41Witnesses.draft.lean"
fetch_file "pre-research/fm-pre-w4-draft-fm41/REPORT.md" "5d51a49594db113d0f5224314a0fdf11f1269789" "DRAFT_REPORT.md"

gh issue view 2718 --repo Newchanlun/NewChanlun > "$OUT/issue_2718.txt"

shasum -a 256 \
  "$OUT/REV-FM-41.md" \
  "$OUT/Fm41Stmts.revised.lean" \
  "$OUT/Fm41Witnesses.revised.lean" \
  "$OUT/CEX_REPORT.md" \
  "$OUT/Fm41Stmts.draft.lean" \
  "$OUT/Fm41Witnesses.draft.lean" \
  "$OUT/DRAFT_REPORT.md"
