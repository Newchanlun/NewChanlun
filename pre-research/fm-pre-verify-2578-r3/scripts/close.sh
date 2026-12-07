#!/bin/bash
set -euo pipefail
h=643d65307da642edea17d4fb29d635f9876b98fa
b=516dffdba7730b720781d47d93cebe271424a9f7
gh api "repos/Newchanlun/NewChanlun/commits/$h/check-runs?per_page=100" --jq '[.check_runs[]|select(.name=="ci-ok" or .name=="DevSkim" or .name=="formal-math-pr")|{name,id,status,conclusion,head_sha,app_id:.app.id}]' >logs/checks-final.json
gh api repos/Newchanlun/NewChanlun/pulls/2578 --jq '.body | @base64' |base64 -D |cmp - PR.md
git -C checkout ls-remote origin refs/heads/main refs/pull/2578/head >logs/final-refs.txt
m=$(awk '$2=="refs/heads/main" {print $1}' logs/final-refs.txt)
if [ "$m" != "$b" ]; then
 git -C checkout fetch origin "$m"
 git -C checkout log --name-status "$b..$m" >logs/closing-main-delta.txt
fi
date -u '+%FT%TZ' >logs/final-time.txt
