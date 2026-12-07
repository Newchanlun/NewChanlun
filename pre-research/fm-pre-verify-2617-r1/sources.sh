set -eu
R=Newchanlun/NewChanlun
H=7171ee197302ab0a101903ffd29b2ff4ec73a53e
gh pr view 2617 --repo "$R" --json body -q .body > body.md
gh api repos/"$R"/commits/"$H"/check-runs --paginate --jq '.check_runs[] | select(.name=="formal-math-pr") | {id,head_sha,status,conclusion,app:.app.id,details_url}' > check.json
for n in 2592 2593 2596; do
 gh api repos/"$R"/issues/"$n"/comments --paginate --jq '.[] | "评论 " + (.id|tostring) + "\n" + .body' > "issue-$n.md"
done

