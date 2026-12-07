#!/bin/bash
set -eu
cd "$(dirname "$0")"
H=e1016052a220d6011b0ba1be329f5f51d5e20f79
B=7e2a35d9e7dbc5571fd6dfb12827b022a866c95a
A=ba4eb31cf324640f69203aeb2aaec7a25c53b31f
F=3406b53c20af1bba9cd6b4ff9047a6ebe6a3cf48
O=ffa1f20a528b31c8e71a733b2d13e6b1436b5ecb
gh pr view 2571 -R Newchanlun/NewChanlun --json headRefOid,headRefName,baseRefOid,baseRefName,body >PR.json
jq -r .body PR.json > PR.md
git init -q checkout
cd checkout
git remote add origin https://github.com/Newchanlun/NewChanlun.git
git fetch -q --filter=blob:none --depth=10 origin refs/pull/2571/head refs/heads/main
git sparse-checkout init --no-cone
git sparse-checkout set --no-cone /formal_math/
git checkout --detach -q "$H"
git show -s --format='%H %P %T' HEAD
git ls-remote origin refs/heads/main refs/pull/2571/head
git diff "$B" "$H" | git patch-id --stable
git merge-tree --write-tree "$F" "$B"
git diff --name-only "$B" "$H" > ../候选路径.txt
git diff --name-only "$O" "$B" > ../追平路径.txt
git diff -U1 "$A" "$F" > ../返修.txt
git diff --name-status "$F" "$H"
