#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
r=Newchanlun/NewChanlun
h=e456bf6dbaeb4e95e6dfeaccd9ac5b151faf9bb2
b=acd29594bf85431ada5fe198b5e261c01bff5556
date -u +%FT%TZ > logs/check_time.txt
gh api --paginate "repos/$r/commits/$h/check-runs?per_page=100&filter=all" --jq '.check_runs[] | select(.name=="ci-ok" or .name=="DevSkim" or .name=="formal-math-pr") | {id,name,head_sha,app_id:.app.id,status,conclusion}' | jq -s . > logs/checks.json
gh api repos/$r/pulls/2576 --jq '{head:.head.sha,branch:.head.ref,base:.base.sha,base_branch:.base.ref,state,merged}' > logs/closing_ref.json
git ls-remote https://github.com/Newchanlun/NewChanlun.git refs/heads/main > logs/closing_main.txt
m=$(awk '{print $1}' logs/closing_main.txt)
if test "$m" != "$b"; then git -C checkout fetch -q origin "$m"; git -C checkout diff --name-status "$b" "$m" > logs/main新增路径.txt; fi
