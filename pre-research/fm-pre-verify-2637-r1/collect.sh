#!/bin/bash
set -eu
repo=Newchanlun/NewChanlun
tip=e0b11622d5113a07ed7ac698a15b4511e9d2dd8d
gh api "repos/$repo/contents/REVIEW-2637.md?ref=e3d2da98b82d4ccc19e632c734b8e49c232cd479" -H "Accept: application/vnd.github.raw" > brief.log
shasum -a 256 brief.log
gh pr view 2637 --repo "$repo" --json body -q .body > body.log
wc -c body.log
shasum -a 256 body.log
gh api "repos/$repo/commits/$tip/check-runs" --paginate --jq '.check_runs[] | select(.name=="formal-math-pr") | {id,head_sha,app:.app.id,status,conclusion,details_url}' > check.log
gh run view 47976032479 --repo "$repo" --json event,headSha,url,status,conclusion > run.log
gh run view 47976032479 --repo "$repo" --job 147173495360 --log > job.log
for i in 2629 2630 2631; do
 gh api "repos/$repo/issues/$i/comments" --paginate --jq '.[] | .html_url+"\n"+.body' > "$i.log"
done
