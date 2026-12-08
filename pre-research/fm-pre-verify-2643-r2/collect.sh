#!/bin/bash
set -eu
repo=Newchanlun/NewChanlun
get() {
  local file=$1
  shift
  for n in 1 2 3 4; do
    if gh "$@" > "$file.tmp"; then mv "$file.tmp" "$file"; return; fi
    sleep "$n"
  done
  return 1
}
get body.md pr view 2643 --repo "$repo" --json body -q .body
get first.md api repos/$repo/issues/comments/7508701453 --jq .body
get checks.json api repos/$repo/commits/782315a98fd0f90b1c6ae56d833aaf51a6d9dc4b/check-runs --paginate --jq '.check_runs[]|select(.name=="formal-math-pr")|{head_sha,status,conclusion,app_id:.app.id,html_url}'
get run.json api repos/$repo/actions/runs/48005651802 --jq '{id,event,status,conclusion}'
get job.log run view 48005651802 --repo "$repo" --job 147271107144 --log
grep -E 'Z[[:space:]]+FM(_CI (PREFLIGHT_OK|GREEN)| (MODE|RUNNER|STEP [1-7]|RESULT))' job.log | sed -E 's/^.*Z[[:space:]]+(FM.*)/\1/' > steps.log
