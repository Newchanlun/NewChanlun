#!/bin/bash
set -eu
cd "$(dirname "$0")"
repo=repos/Newchanlun/NewChanlun
h=f192d08f45fc00d69d4cbb04eac1d1c298883cb1
date -u +%FT%TZ > 检查时间.txt
gh api "$repo/pulls/2573" --jq '{head:.head.sha,base:.base.sha,branch:.base.ref,body:.body,review:.requested_reviewers|map(.login)}' > 收尾PR.json
git ls-remote https://github.com/Newchanlun/NewChanlun.git refs/heads/main > 收尾主干.txt
gh api --paginate "$repo/commits/$h/check-runs?per_page=100" --jq '.check_runs[]|{name,id,head:.head_sha,status,conclusion,app:.app.id}' | jq -s . > 检查.json
jq -r '.[]|select(.name=="ci-ok" or .name=="DevSkim" or .name=="formal-math-pr")|[.name,.id,.app,.status,.conclusion]|@tsv' 检查.json
