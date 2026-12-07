#!/usr/bin/env bash
set -euo pipefail
repo=Newchanlun/NewChanlun
head=4e848488cffcc345963be9565e85a2dec3378778
gh api "repos/$repo/commits/$head/check-runs" --paginate --jq '.check_runs[]|select(.name=="formal-math-pr" or .name=="DevSkim")|{id,name,status,conclusion,app:.app.id,head_sha,details_url}' > checks.final.jsonl
gh run view 47933729532 --repo "$repo" --job 147028692112 --log > "$HOME/OrbStack/ubuntu/var/tmp/verify-2620-r1/托管原始日志.txt"
