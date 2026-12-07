set -eu
repo=Newchanlun/NewChanlun
gh pr view 2574 --repo "$repo" --json body,headRefOid,baseRefOid,baseRefName,commits,files > sources/pr2574.json
jq -r .body sources/pr2574.json > sources/pr2574.md
gh pr view 2563 --repo "$repo" --json body -q .body > sources/pr2563.md
gh issue view 2565 --repo "$repo" --json body -q .body > sources/2565.md
for pair in 2560:7471621889 2556:7469708900 2557:7471033680 2320:7471139765 2321:7471164849 2322:7471106708 2555:7470586337; do
 gh api "repos/$repo/issues/comments/${pair#*:}" --jq .body > "sources/${pair%:*}.md"
done
