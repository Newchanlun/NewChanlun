#!/usr/bin/env bash
# 仅在收到第二段指令、完成日志核验后执行。
set -euo pipefail
cd "$(dirname "$0")"
repo=Newchanlun/NewChanlun
h=e602606c9c71f515f38a207bf1e2af0117421e03
b=a6d35343b5f2b951467e40bd0edb765ee8e93712
test -s 待发布评论.md
test -s 托管身份.json
if grep -Fq '{{GATE}}' 待发布评论.md; then exit 1; fi
if test -s 已发评论地址.txt; then echo '已有发评凭据，停止重复发送。'; exit 1; fi
main=$(gh api "repos/$repo/git/ref/heads/main" --jq .object.sha)
[[ $main =~ ^[0-9a-f]{40}$ ]]
cp 待发布评论.md 发评定稿.md
if [[ $main != "$b" ]]; then
  printf '\n发评前 main 已到 `%s`；本次核验仍绑定文首的基线。\n' "$main" >> 发评定稿.md
fi
gh pr view 2621 --repo "$repo" --json headRefOid,baseRefName,body > 发评前.json
jq -er --arg h "$h" '.headRefOid==$h and .baseRefName=="main"' 发评前.json >/dev/null
jq -r .body 发评前.json > 发评前正文.md
cmp body.md 发评前正文.md
printf '%s  %s\n' 335990b1ddba74c36071e2943161efd8baf6e6a4b9f2a04c6b5fbc1e19b1fe0a 发评前正文.md | shasum -a 256 -c -
gh pr comment 2621 --repo "$repo" --body-file 发评定稿.md | tee 已发评论地址.txt
