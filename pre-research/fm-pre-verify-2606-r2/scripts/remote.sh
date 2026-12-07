#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
H=560ae8a6b5d34972c20583c8ee6acbe5b12e5119
B=703d9e2c18c6b604016e41f6fcc149f0f4abe38e
git -C src ls-remote origin refs/heads/main refs/pull/2606/head >logs/remote-final.txt
newbase=$(awk '$2=="refs/heads/main"{print $1}' logs/remote-final.txt)
if [[ "$newbase" != "$B" ]]; then
    git -C src fetch -q --no-tags origin "$newbase"
    git -C src log --format='%H %s' --name-only "$B..$newbase" >logs/main-advance.txt
fi
gh api "repos/Newchanlun/NewChanlun/commits/$H/check-runs?per_page=100" --paginate --jq '.check_runs[] | select(.name=="ci-ok" or .name=="DevSkim" or .name=="formal-math-pr") | {name,id,head_sha,app_id:.app.id,status,conclusion,completed_at}' | jq -s . >logs/checks-final.json
gh pr view 2606 -R Newchanlun/NewChanlun --json body | python3 -c 'import json,sys; from pathlib import Path; assert json.load(sys.stdin)["body"].encode()==Path("records/PR.md").read_bytes()'
