#!/usr/bin/env bash
set -euo pipefail
BASE="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm22"
REF="19a8e0ebc4cf50d0b35d5f28e90d15f86a6b9a4d"

gh api "repos/Newchanlun/NewChanlun/contents/pack/w4-stmts/Fm22Frozen.lean?ref=${REF}" -H "Accept: application/vnd.github.raw" > "${BASE}/frozen/Fm22Frozen.lean"
gh api "repos/Newchanlun/NewChanlun/contents/pack/w4-stmts/Fm22Witnesses.lean?ref=${REF}" -H "Accept: application/vnd.github.raw" > "${BASE}/frozen/Fm22Witnesses.lean"
gh api "repos/Newchanlun/NewChanlun/contents/pack/w4-stmts/Fm22BoundaryWitnesses.lean?ref=${REF}" -H "Accept: application/vnd.github.raw" > "${BASE}/frozen/Fm22BoundaryWitnesses.lean"

gh api "repos/Newchanlun/NewChanlun/contents/pre-research/fm-pre-w4-draft-fm22/REPORT.md?ref=7ee55a3ab8c01b76d719e68b02cbcc5c408e3d3d" -H "Accept: application/vnd.github.raw" > "${BASE}/reports/draft-REPORT.md"
gh api "repos/Newchanlun/NewChanlun/contents/pre-research/fm-pre-w4-cex-fm22/REPORT.md?ref=68ceb7093130dc8be9e29c40fa4f68e9d3d3e264" -H "Accept: application/vnd.github.raw" > "${BASE}/reports/cex-REPORT.md"

shasum -a 256 "${BASE}/frozen/Fm22Frozen.lean" "${BASE}/frozen/Fm22Witnesses.lean" "${BASE}/frozen/Fm22BoundaryWitnesses.lean"
