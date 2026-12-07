#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
repo=repos/Newchanlun/NewChanlun
h=e1016052a220d6011b0ba1be329f5f51d5e20f79
date -u +%FT%TZ > 检查时间.txt
gh api "$repo/pulls/2571" --jq '{head:.head.sha,base:.base.sha,base_branch:.base.ref,updated_at,body}' > 收尾PR.json
git -C checkout ls-remote origin refs/heads/main > 远端主干.txt
gh api --paginate "$repo/commits/$h/check-runs?per_page=100" --jq '.check_runs[]|{name,id,status,conclusion,head:.head_sha,app:.app.id,url:.html_url}' | jq -s . > 检查.json
jq -r '.[]|select(.name=="ci-ok" or .name=="DevSkim" or .name=="formal-math-pr")|[.name,.id,.app,.status,.conclusion,.head]|@tsv' 检查.json
