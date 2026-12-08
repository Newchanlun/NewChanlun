#!/bin/bash
set -eu
repo=Newchanlun/NewChanlun
tip=e0b11622d5113a07ed7ac698a15b4511e9d2dd8d
get() {
 local out=$1; shift
 for n in 1 2 3 4 5; do
   if gh "$@" > "$out.tmp"; then mv "$out.tmp" "$out"; return; fi
   sleep "$n"
 done
 return 1
}
case "$1" in
 ci)
 get check.log api "repos/$repo/commits/$tip/check-runs" --paginate --jq '.check_runs[] | select(.name=="formal-math-pr") | {id,head_sha,app:.app.id,status,conclusion,details_url}'
 get run.log api "repos/$repo/actions/runs/47976032479" --jq '{event,head_sha,html_url,status,conclusion}'
 get job.log run view 47976032479 --repo "$repo" --job 147173495360 --log
 ;;
 ticket)
 get "$2.log" api "repos/$repo/issues/$2/comments" --paginate --jq '.[] | .html_url+"\n"+.body'
 ;;
esac
