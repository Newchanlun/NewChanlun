#!/bin/bash
set -eu
r=Newchanlun/NewChanlun
h=9a120fdc3f69ea4256afaa41f14f261ca90f85dc
pids=()
get(){ bash get.sh "$@" & pids+=($!); }
get brief.md api "repos/$r/contents/pack/w4-stmts/briefs/REVIEW-2643.md?ref=8ea5ba3f2edd01accbbd66fe02956b6d74df0ef4" -H 'Accept: application/vnd.github.raw'
get body.md pr view 2643 --repo "$r" --json body -q .body
get check.json api "repos/$r/commits/$h/check-runs" --paginate --jq '.check_runs[]|select(.name=="formal-math-pr")|{id,app:.app.id,status,conclusion,head_sha}'
get run.json api "repos/$r/actions/runs/47998196063" --jq '{event,status,conclusion,head_sha}'
get gate.log run view 47998196063 --repo "$r" --job 147246620947 --log
for pid in "${pids[@]}"; do wait "$pid"; done
