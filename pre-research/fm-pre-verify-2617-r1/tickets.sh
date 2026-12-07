set -eu
for n in 2592 2593 2596; do
 gh api repos/Newchanlun/NewChanlun/issues/"$n" --jq .body > "ticket-$n.md"
done

