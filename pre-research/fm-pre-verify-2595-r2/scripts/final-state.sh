#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
H=f12173c5a9f0aa27ffb5ec7b0b103cffc6950402
B=ee083f94e12b6bcba2e8b906810f1495d1c0f33d
slug=repos/Newchanlun/NewChanlun
gh api "$slug/pulls/2595" --jq '{head:.head.sha,base:.base.sha,branch:.base.ref,body:.body}' >logs/pr-final.json
jq -er '.body' logs/pr-final.json | tr -d '\r' | cmp - logs/PR正文.md
git -C checkout ls-remote origin refs/pull/2595/head refs/heads/main > logs/远端.txt
main=$(awk '$2=="refs/heads/main"{print $1}' logs/远端.txt)
if test "$main" != "$B"; then git -C checkout fetch -q origin "$main"; git -C checkout log --format=%H --name-only "$B..$main" >logs/主干前进.txt; fi
gh api "$slug/branches/main/protection/required_status_checks" --jq '.checks' >logs/必需检查.json
gh api --paginate "$slug/commits/$H/check-runs?per_page=100" --jq '.check_runs[]|select(.name=="ci-ok" or .name=="DevSkim" or .name=="formal-math-pr")|[.name,.id,.app.id,.status,.conclusion,.head_sha]|@tsv' >logs/托管检查.txt
date -u +%FT%TZ; cat logs/远端.txt logs/必需检查.json logs/托管检查.txt
