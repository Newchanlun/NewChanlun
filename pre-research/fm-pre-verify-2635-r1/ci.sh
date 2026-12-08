#!/bin/bash
set -eu
repo=Newchanlun/NewChanlun
sha=25f7bebb53895d491a4618eede89bb391db47676
gh api "repos/$repo/commits/$sha/check-runs" --paginate --jq '.check_runs[] | select(.name=="formal-math-pr") | [.id,.app.id,.head_sha,.status,.conclusion,.details_url] | @tsv' > ci-check.log
gh run view 47972894422 --repo "$repo" --json event,headSha,conclusion,url > ci-event.log
gh run view 47972894422 --repo "$repo" --job 147163120977 --log | grep -E 'FM_CI (PREFLIGHT_OK|GREEN)|FM (MODE|RUNNER|STEP [1-7]|RESULT)' > ci-steps.log
for n in 2622 2623 2624 2625; do
  gh api "repos/$repo/issues/$n/comments" --paginate --jq '.[] | "评论 \(.id)\n\(.body)\n"' > "issue-$n.log"
done
