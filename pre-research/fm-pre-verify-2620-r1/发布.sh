#!/usr/bin/env bash
set -euo pipefail
repo=Newchanlun/NewChanlun
h=4e848488cffcc345963be9565e85a2dec3378778
gh pr view 2620 --repo "$repo" --json headRefOid,body > 发评前.json
jq -e --arg h "$h" '.headRefOid==$h' 发评前.json >/dev/null || { jq .headRefOid 发评前.json; exit 1; }
jq -r .body 发评前.json > 发评前正文.md
cmp body.md 发评前正文.md
printf '%s  %s\n' 82b57db2ddf7413c52c3765d25ab6af08f5cbe12977cf00a1da19dee014d1eee 发评前正文.md | shasum -a 256 -c -
main=$(gh api "repos/$repo/git/ref/heads/main" --jq .object.sha)
[[ $main =~ ^[[:xdigit:]]{40}$ ]]
printf 'main=%s\n' "$main"
sed "s/{{MAIN}}/$main/g" 待发布评论.md > 已发布评论.md
if grep -q '{{[A-Z]' 已发布评论.md; then exit 1; fi
gh pr comment 2620 --repo "$repo" --body-file 已发布评论.md
