#!/bin/bash
set -eu
cd "$(dirname "$0")"
h=779188dc97fc8d7eea600641b3f48b853c660622
date -u +%FT%TZ > 时间.txt
gh api --paginate "repos/Newchanlun/NewChanlun/commits/$h/check-runs?per_page=100" --jq '.check_runs[]|select(.name=="ci-ok" or .name=="DevSkim" or .name=="formal-math-pr")|[.name,.id,.app.id,.status,.conclusion,.head_sha]|@tsv' > 检查.log
git -C checkout ls-remote origin refs/heads/main refs/pull/2569/head > 远端.log
gh pr view 2569 -R Newchanlun/NewChanlun --json body,headRefOid,baseRefName > 收尾PR.json
