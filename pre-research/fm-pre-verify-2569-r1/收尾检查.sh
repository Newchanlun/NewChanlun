#!/bin/bash
set -eu
cd "$(dirname "$0")"
repo=repos/Newchanlun/NewChanlun
h=1734b707339e363b973e74fefc54b77cd6653772
date -u +%FT%TZ > 检查时间.txt
gh api --paginate "$repo/commits/$h/check-runs?per_page=100" --jq '.check_runs[]|{name,id,head_sha,status,conclusion,app:.app.id,link:.html_url}' | jq -s . > 全部检查.json
jq '[.[]|select(.name=="ci-ok" or .name=="DevSkim" or .name=="formal-math-pr" or (.name|test("environment|approval|release";"i")))]' 全部检查.json > 指定检查.json
for run in 47742735434 47742735493 47742733251; do gh api "$repo/actions/runs/$run/pending_deployments" --jq 'map({environment:.environment.name})' > "待放行$run.json"; done
