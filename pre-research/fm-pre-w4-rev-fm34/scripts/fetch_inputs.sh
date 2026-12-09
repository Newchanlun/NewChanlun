#!/usr/bin/env bash
set -euo pipefail

OUT="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm34/inputs"
mkdir -p "$OUT"

gh issue view 2709 --repo Newchanlun/NewChanlun --json number,title,state,labels,body,comments > "$OUT/issue-2709.json"

gh api "repos/Newchanlun/NewChanlun/contents/pack/w4-stmts/draft/Fm34Stmts.revised.lean?ref=ef17bcbe894310b87b03dd0c3724e291d8938f9a" -H "Accept: application/vnd.github.raw" > "$OUT/Fm34Stmts.revised.lean"
gh api "repos/Newchanlun/NewChanlun/contents/pack/w4-stmts/draft/Fm34Stmts.lean?ref=e400f91cabebafbc9be948b8d3ab3648a1becdf5" -H "Accept: application/vnd.github.raw" > "$OUT/Fm34Stmts.draft.lean"
gh api "repos/Newchanlun/NewChanlun/contents/pack/w4-stmts/draft/Fm34Witnesses.lean?ref=e400f91cabebafbc9be948b8d3ab3648a1becdf5" -H "Accept: application/vnd.github.raw" > "$OUT/Fm34Witnesses.draft.lean"
gh api "repos/Newchanlun/NewChanlun/contents/pack/w4-stmts/cex-local/fm34/REPORT.md?ref=ef17bcbe894310b87b03dd0c3724e291d8938f9a" -H "Accept: application/vnd.github.raw" > "$OUT/cex-REPORT.md"
gh api "repos/Newchanlun/NewChanlun/contents/pre-research/fm-pre-w4-draft-fm34/REPORT.md?ref=c6681b2dd902a72b4924b4575e012939df541eb9" -H "Accept: application/vnd.github.raw" > "$OUT/draft-REPORT.md"

shasum -a 256 "$OUT/Fm34Stmts.revised.lean" "$OUT/Fm34Stmts.draft.lean" "$OUT/Fm34Witnesses.draft.lean" "$OUT/cex-REPORT.md" "$OUT/draft-REPORT.md"
