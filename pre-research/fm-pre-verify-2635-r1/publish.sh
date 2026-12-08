#!/bin/bash
set -euo pipefail
repo=Newchanlun/NewChanlun
want=25f7bebb53895d491a4618eede89bb391db47676
body_sum=b3ec50f8814af790294e6e7854fbfea3a386cc743d78eab226bec314dbafbb37
sha=$(sed -nE 's/.*(sha=|HEAD=)([0-9a-f]{40})$/\2/p' mirror.log)
test "${#sha}" = 40
snapshot=$(gh pr view 2635 --repo "$repo" --json headRefOid,body)
actual=$(printf '%s' "$snapshot" | jq -r .headRefOid)
test "$actual" = "$want" || { echo "头已变化：$actual"; exit 3; }
printf '%s' "$snapshot" | jq -r .body > final-body.log
actual_sum=$(shasum -a 256 final-body.log | cut -d' ' -f1)
test "$actual_sum" = "$body_sum" || { echo "正文已变化：$actual_sum"; exit 4; }
cmp body.log final-body.log
main=$(gh api "repos/$repo/git/ref/heads/main" --jq .object.sha)
time=$(date -u +'%FT%TZ')
cp COMMENT.md posted.md
printf '\n发评前远端 main（%s）：`%s`。证据：[独立核验镜像 %s](https://github.com/%s/tree/%s/pre-research/fm-pre-verify-2635-r1)。\n' "$time" "$main" "$sha" "$repo" "$sha" >> posted.md
printf '%s main=%s mirror=%s\n' "$time" "$main" "$sha"
gh pr comment 2635 --repo "$repo" --body-file posted.md
