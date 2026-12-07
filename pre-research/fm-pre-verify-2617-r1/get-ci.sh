set -eu
R=Newchanlun/NewChanlun
H=7171ee197302ab0a101903ffd29b2ff4ec73a53e
gh api repos/"$R"/commits/"$H"/check-runs --paginate --jq '.check_runs[]|select(.name=="formal-math-pr")|{id,head_sha,status,conclusion,app:.app.id,details_url}' > check.json
cat check.json
if ! jq -e '.status=="completed"' check.json >/dev/null; then exit 3; fi
gh run view 47904927085 --repo "$R" --json event,headSha,databaseId > run.json
export GH_CACHE_DIR="$PWD/tmp/gh-cache"
gh run view 47904927085 --repo "$R" --job 146926916092 --log > "$PWD/ci.raw"
python3 ci-lines.py
