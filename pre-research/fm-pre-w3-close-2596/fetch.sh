set -eu
for n in 2596 2590 2591 2592 2593; do
  gh issue view "$n" --repo Newchanlun/NewChanlun --json body,comments,state,title > "i$n.json"
  jq -r '.body' "i$n.json" > "i$n.md"
  jq -r '.comments[] | "\n\(.url)\n\(.body)"' "i$n.json" > "c$n-comments.md"
done
for n in 2600 2607 2617 2620 2621; do
  gh pr view "$n" --repo Newchanlun/NewChanlun --json headRefOid,mergeCommit,state,files,title > "pr$n.json"
done
