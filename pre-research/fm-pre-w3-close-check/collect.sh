set -eu
repo=Newchanlun/NewChanlun
ref=a0c91b541e8a7ecb6db8bc0158ada4f42d4c1bf8
for n in 2590 2591 2592 2593
do
  url="repos/$repo/contents/pack/w3-stmts/draft/close/c$n.md?ref=$ref"
  gh api "$url" -H "Accept: application/vnd.github.raw" > "c$n.md"
  gh issue view "$n" --repo "$repo" --json body -q .body > "i$n.md"
  gh issue view "$n" --repo "$repo" --json comments -q '.comments[] | (.url + "\n" + .body + "\n")' > "comments$n.md"
done
shasum -a 256 c259?.md
for n in 2600 2617
do
  gh pr view "$n" --repo "$repo" --json url,mergedAt,baseRefName,mergeCommit,headRefOid,files > "pr$n.json"
done
