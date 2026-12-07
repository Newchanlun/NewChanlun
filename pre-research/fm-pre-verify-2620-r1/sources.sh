#!/usr/bin/env bash
set -eu
repo=Newchanlun/NewChanlun
for id in 7495748100 7496505294 7497364732 7497526433 7497536511; do
  gh api "repos/$repo/issues/comments/$id" --jq '.html_url, .body' > "来源-$id.md"
done
gh pr view 2617 --repo "$repo" --json state,mergeCommit,files > pr2617.json
gh api "repos/$repo/git/ref/heads/proof/fm-w3-rhythm-timeline" --jq .object.sha > proof-head.txt
gh api "repos/$repo/commits/64cfbd838e656b3df01886c9613bad6c35794cb5" --jq '.sha,.commit.message,(.files[]|[.status,.filename]|@tsv)' > proof-files.txt
gh api "repos/$repo/issues/2596" --jq '.title,.body' > issue2596.md
gh api "repos/$repo/issues/2293" --jq '.title,.body' > issue2293.md
