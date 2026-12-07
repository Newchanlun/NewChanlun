#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
h=fb3120ff13bf4cef49e8eca9ff371fcecb9d5c19
b=e83bb2d4b2a9ea36cf0fecad9e558d964f0f6123
remote=https://github.com/Newchanlun/NewChanlun.git
git ls-remote "$remote" refs/heads/main refs/pull/2578/head >logs/final-refs.txt
m=$(awk '$2=="refs/heads/main"{print $1}' logs/final-refs.txt)
if [ "$m" != "$b" ]; then
 git -C checkout fetch --depth=15 --filter=blob:none origin "$m"
 git -C checkout diff --name-only "$b" "$m" >logs/main-delta.txt
fi
gh api "repos/Newchanlun/NewChanlun/commits/$h/check-runs?per_page=100" --jq '[.check_runs[]|select(.name=="ci-ok" or .name=="DevSkim" or .name=="formal-math-pr")|{name,id,head_sha,status,conclusion,app_id:.app.id}]' >logs/checks.json
gh api repos/Newchanlun/NewChanlun/pulls/2578 --jq '.body' >sources/收尾正文.md
python3 - <<'PY'
from pathlib import Path
assert Path('PR.md').read_text().rstrip('\n')==Path('sources/收尾正文.md').read_text().rstrip('\n')
PY
date -u '+%FT%TZ' >logs/close-time.txt
