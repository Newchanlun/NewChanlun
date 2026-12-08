#!/bin/bash
set -euo pipefail
R=Newchanlun/NewChanlun
for n in 1 2 3 4; do
 if gh api "repos/$R/pulls/2637" --jq '{head:.head.sha,base:.base.ref,remote_main:.base.sha,body:.body,state:.state}' > final-read.tmp; then break; fi
 sleep "$n"
done
test "$(jq -r .head final-read.tmp)" = e0b11622d5113a07ed7ac698a15b4511e9d2dd8d
test "$(jq -r .base final-read.tmp)" = main
jq -r .body final-read.tmp > body-final.log
test "$(wc -c < body-final.log | xargs)" = 8881
test "$(shasum -a 256 body-final.log | awk '{print $1}')" = 9be2295e9f361412da59430026283eec8d330853bbf29612196a30eb6fdb1910
cmp body.log body-final.log
jq -c 'del(.body)' final-read.tmp > final-binding.log
for n in 1 2 3 4; do
 if gh api "repos/$R/git/ref/heads/main" --jq .object.sha > main.log; then break; fi
 sleep "$n"
done
test "$(wc -c < main.log | xargs)" = 41
cat final-binding.log main.log

