set -eu
repo=Newchanlun/NewChanlun
h=a63ec84e2f90bb7628bf4bc31574f461cf1c9feb
gh api --paginate "repos/$repo/commits/$h/check-runs?per_page=100" --jq '.check_runs[]|select(.name=="ci-ok" or .name=="DevSkim" or .name=="formal-math-pr")|{id,name,head_sha,app_id:.app.id,status,conclusion}' | jq -s . > logs/checks.json
gh pr view 2574 --repo "$repo" --json baseRefName,baseRefOid,headRefOid > logs/closing-ref.json
git ls-remote https://github.com/Newchanlun/NewChanlun.git refs/heads/main > logs/closing-main.txt
