#!/bin/bash
set -eu
repo=repos/Newchanlun/NewChanlun
ref=39632e5bae5ee962d951d7dff5b8f42ff52f5b77
for f in Fm2596TimelineFrozen.lean Fm2596TimelineWitnesses.lean; do
  gh api "$repo/contents/pack/w3-stmts/$f?ref=$ref" -H 'Accept: application/vnd.github.raw' > "$f"
done
for c in 7497526433 7497917756 7497364732; do
  gh api "$repo/issues/comments/$c" > "来源-$c.json"
  jq -r .body "来源-$c.json" > "来源-$c.md"
done
gh issue view 2596 --repo Newchanlun/NewChanlun --json title,body > 2596.json
gh issue view 2293 --repo Newchanlun/NewChanlun --json title,body > 2293.json
gh pr view 2620 --repo Newchanlun/NewChanlun --json mergeCommit,files > 2620.json
gh pr view 2621 --repo Newchanlun/NewChanlun --json state,headRefOid,headRefName,baseRefName,baseRefOid,commits > 2621.json
shasum -a 256 body.md Fm2596Timeline*.lean
wc -c body.md
