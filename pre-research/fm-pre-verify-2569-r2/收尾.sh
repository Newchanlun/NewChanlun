#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
repo=repos/Newchanlun/NewChanlun
h=8fb88cddd721970df563cc3c200414d2ebe35174
date -u +%FT%TZ > 检查时间.txt
gh api "$repo/pulls/2569" --jq '{head:.head.sha,base:.base.sha,branch:.base.ref,body:.body}' > 收尾PR.json
git ls-remote https://github.com/Newchanlun/NewChanlun.git refs/heads/main > 收尾主干.txt
gh api --paginate "$repo/commits/$h/check-runs?per_page=100" --jq '.check_runs[]|{name,id,head:.head_sha,status,conclusion,app:.app.id,url:.html_url}' | jq -s . > 检查.json
jq -r '.[]|select(.name=="ci-ok" or .name=="DevSkim" or (.name|startswith("formal-math")))|[.name,.id,.status,.conclusion,.app]|@tsv' 检查.json
for run in $(jq -r '.[].url|capture("/actions/runs/(?<r>[0-9]+)/").r' 检查.json|sort -u); do
 gh api "$repo/actions/runs/$run/pending_deployments" --jq 'map(.environment.name)' > "待放行${run}.json"
done
