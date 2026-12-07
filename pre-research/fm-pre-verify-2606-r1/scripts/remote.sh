#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
H=c53ec011704d22115c90d7bd335afb774d189eae
B=cbad303db76b8496c8764e51ff1494ce2008c9f9
git -C src ls-remote origin refs/heads/main refs/pull/2606/head >logs/remote-final.txt
newbase=$(awk '$2=="refs/heads/main"{print $1}' logs/remote-final.txt)
if [[ "$newbase" != "$B" ]]; then
    git -C src fetch -q --no-tags origin "$newbase"
    git -C src log --format='%H %s' --name-only "$B..$newbase" >logs/main-advance.txt
fi
gh api "repos/Newchanlun/NewChanlun/commits/$H/check-runs?per_page=100" --paginate --jq '.check_runs[] | select(.name=="ci-ok" or .name=="DevSkim" or .name=="formal-math-pr") | {name,id,head_sha,app_id:.app.id,status,conclusion,completed_at}' | jq -s . >logs/checks-final.json
gh pr view 2606 -R Newchanlun/NewChanlun --json body | python3 -c 'import json,sys; from pathlib import Path; assert json.load(sys.stdin)["body"].encode()==Path("records/PR.md").read_bytes()'
