#!/bin/bash
set -euo pipefail
cd /Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-draft-fm85/logs
raw() { gh api "repos/Newchanlun/NewChanlun/contents/$1?ref=$2" -H "Accept: application/vnd.github.raw"; }
raw AUDIT-FM-85.md 5c836c5216b66148f60366e3143c8b34f6290512 > brief.log
printf '%s\n' '9f3b2c7acbd5180bb93518afdfba2aab499e7d059ccdea38349949658ffaf4ff  brief.log' | shasum -a 256 -c
raw pre-research/fm-pre-w4-audit-survey-b/REPORT.md 04718c105752f5c1c4a6fab16215454d3f2d66d3 > survey.log
raw pre-research/fm-pre-w4-audit-draft-fm82/draft/formal_math/Chan/Audit/Cases/Fm82Lesson54.lean f166def29868cd2c2c5ff03d04868f6b3bfb1ec8 > fm82.log
raw pre-research/fm-pre-w4-audit-draft-fm80/REPORT.md d9fc2f635cec070c26258716b18c7093a7df091f > fm80.log
raw pack/w4-stmts/Fm20Witnesses.lean pack/w4-stmts > fm20.log
for issue in 2631 2598 2557; do
 gh issue view "$issue" --repo Newchanlun/NewChanlun --json body,comments --jq '.body, (.comments[] | .body)' > "$issue.log"
done
