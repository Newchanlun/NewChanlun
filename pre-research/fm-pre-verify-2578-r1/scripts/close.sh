#!/bin/bash
set -eu
h=405150ee0945d1abb09605c6a32bf6f02a71e9d1
b=9e658f8ed2a578e534bd7bb80ae3526a41069411
date -u
gh api repos/Newchanlun/NewChanlun/git/ref/heads/main --jq '.object.sha+" refs/heads/main"' >logs/final-refs.txt
gh api repos/Newchanlun/NewChanlun/pulls/2578 --jq '.head.sha+" refs/pull/2578/head"' >>logs/final-refs.txt
cat logs/final-refs.txt
new=$(awk '/refs\/heads\/main/{print $1}' logs/final-refs.txt)
if test "$new" != "$b"; then
 git -C checkout fetch --filter=blob:none --depth=100 origin "$new"
 git -C checkout log --format='%H %s' --name-only "$b..$new" >logs/main-added.txt
 cat logs/main-added.txt
fi
gh api "repos/Newchanlun/NewChanlun/commits/$h/check-runs?per_page=100" --jq '[.check_runs[]|select(.name=="ci-ok" or .name=="DevSkim" or .name=="formal-math-pr")|{id,name,head_sha,status,conclusion,app:.app.id}]' >logs/check-runs.json
cat logs/check-runs.json
gh pr view 2578 -R Newchanlun/NewChanlun --json state,body,headRefOid >sources/pr-final.json
jq -jr .body sources/pr-final.json | cmp - PR.md
