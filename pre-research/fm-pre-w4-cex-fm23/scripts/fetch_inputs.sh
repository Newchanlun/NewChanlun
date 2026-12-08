#!/usr/bin/env bash
set -euo pipefail

OUT=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm23
mkdir -p "$OUT/inputs"

gh api "repos/Newchanlun/NewChanlun/contents/pack/w4-stmts/briefs/CEX-FM-23.md?ref=b8291e00041b9046d6a7c9da360f40afb1f83f92" \
  -H "Accept: application/vnd.github.raw" > "$OUT/inputs/CEX-FM-23.md"

gh api "repos/Newchanlun/NewChanlun/contents/pack/w4-stmts/draft/Fm23Stmts.lean?ref=69f16c539018ef27675d27e45916ea967ff6f81a" \
  -H "Accept: application/vnd.github.raw" > "$OUT/inputs/Fm23Stmts.lean"

gh api "repos/Newchanlun/NewChanlun/contents/pack/w4-stmts/draft/Fm23Witnesses.lean?ref=69f16c539018ef27675d27e45916ea967ff6f81a" \
  -H "Accept: application/vnd.github.raw" > "$OUT/inputs/Fm23Witnesses.lean"

gh api "repos/Newchanlun/NewChanlun/contents/pre-research/fm-pre-w4-draft-fm23/REPORT.md?ref=3c64a937c96fee5e147e5f09234fde6837d6f20f" \
  -H "Accept: application/vnd.github.raw" > "$OUT/inputs/DRAFT_REPORT.md"

gh issue view 2668 --repo Newchanlun/NewChanlun --json number,title,state,labels,body,comments > "$OUT/inputs/issue_2668.json"

shasum -a 256 "$OUT/inputs/CEX-FM-23.md" "$OUT/inputs/Fm23Stmts.lean" "$OUT/inputs/Fm23Witnesses.lean" "$OUT/inputs/DRAFT_REPORT.md"
