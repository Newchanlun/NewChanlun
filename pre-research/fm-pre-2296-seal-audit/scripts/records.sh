#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
mdfind 'kMDItemFSName == "FM-MASTER-PLAN-v2.md"' | while IFS= read -r f; do
 if cmp -s "$f" logs/master-plan.md; then echo "相同 $f"; else echo "不同 $f"; diff -u logs/master-plan.md "$f" | diffstat 2>/dev/null || true; fi
done >logs/plan-copies.txt
for n in 2451 2455 2457; do
 gh pr view "$n" -R Newchanlun/NewChanlun --json headRefOid,baseRefName,mergeCommit,comments,reviews > "logs/pr-$n.json"
done
gh api 'repos/Newchanlun/NewChanlun/actions/workflows/formal-math.yml/runs?head_sha=2a84466a7c39fa2648c9824e885c6e912e8103cd' --jq '.workflow_runs[] | [.id,.event,.conclusion,.head_sha]|@tsv' >logs/target-ci.txt
run=$(awk '$2=="push"{print $1;exit}' logs/target-ci.txt)
if [ -n "$run" ];then gh run view "$run" -R Newchanlun/NewChanlun --json jobs --jq '.jobs[]|{name,conclusion,steps:[.steps[]|[.name,.conclusion]]}' >logs/target-ci-jobs.json;fi
