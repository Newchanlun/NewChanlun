#!/bin/bash
set -eu
cd "$(dirname "$0")"
repo=Newchanlun/NewChanlun
h=ad715a3d36c0d04a5899b658a9c1537e0d40da26
gh api --paginate "repos/$repo/commits/$h/check-runs?per_page=100" --jq '.check_runs[]|select(.name=="ci-ok" or .name=="DevSkim" or .name=="formal-math-pr")|{id,name,head_sha,app_id:.app.id,status,conclusion}' | jq -s . > logs/checks.json
gh pr view 2574 --repo "$repo" --json baseRefName,baseRefOid,headRefOid,body > logs/closing.json
git ls-remote "https://github.com/$repo.git" refs/heads/main refs/pull/2574/head > logs/收尾引用.txt
date -u +%FT%TZ > logs/收尾时间.txt
