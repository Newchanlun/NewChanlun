#!/bin/bash
set -eu
cd "$(dirname "$0")/.."
r=Newchanlun/NewChanlun
h=027f207bdb0f78ee78cba0904287a7d8a34bcb46
b=92813154b5a82427a9604cb2ee24a1e4dbe33925
date -u +%FT%TZ > logs/收尾时间.txt
gh api --paginate "repos/$r/commits/$h/check-runs?filter=all&per_page=100" --jq '.check_runs[] | select(.name=="ci-ok" or .name=="DevSkim" or .name=="formal-math-pr") | {name,id,head_sha,app_id:.app.id,status,conclusion}' | jq -s . > logs/checks.json
gh api "repos/$r/pulls/2576" --jq '{head:.head.sha,base:.base.sha,branch:.base.ref,body}' > logs/收尾正文.json
jq -r .body logs/收尾正文.json | tr -d '\r' | cmp - PR.md
git -C checkout ls-remote origin refs/heads/main refs/pull/2576/head > logs/收尾远端.txt
m=$(awk '$2=="refs/heads/main"{print $1}' logs/收尾远端.txt)
if [ "$m" != "$b" ]; then git -C checkout fetch -q origin "$m"; git -C checkout diff --name-status "$b" "$m" > logs/收尾新增路径.txt; fi
cat logs/checks.json
