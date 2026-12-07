#!/bin/bash
set -eu
repo=Newchanlun/NewChanlun
gh pr view 2574 -R "$repo" --json baseRefName,baseRefOid,headRefOid,headRefName,body > pr.json
jq -r .body pr.json > PR正文.md
git init -q checkout
git -C checkout remote add origin "https://github.com/$repo.git"
git -C checkout sparse-checkout set formal_math
git -C checkout fetch --depth=10 --filter=blob:none origin refs/pull/2574/head:refs/remotes/origin/pr refs/heads/main:refs/remotes/origin/main
git -C checkout checkout -q --detach ad715a3d36c0d04a5899b658a9c1537e0d40da26
