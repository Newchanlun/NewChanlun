#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
M=/Volumes/AgentStorage/fm/tmp/pre-research-mirror-git
REPO=Newchanlun/NewChanlun
p=pre-research/fm-pre-2296-second-scope
a=5d274d40b943c2501c10c07b4f50635853881593
git -C "$M" show 3643c743770d1a4179824ebad5ba48d45c6efd75:pre-research/fm-pre-concl-2597/FINAL.md >records/FINAL.md
git -C "$M" show 221bac0dc6ce93514daeecfd2c369ab62665fdee:pre-research/fm-pre-2597-audit/AUDIT.md >records/AUDIT.md
git -C "$M" ls-tree -r --name-only "$a" "$p" >records/author-inventory.txt
while IFS= read -r f; do dest="records/author/${f#$p/}"; mkdir -p "$(dirname "$dest")"; git -C "$M" show "$a:$f" >"$dest"; done <records/author-inventory.txt
gh pr view 2606 -R "$REPO" --json body,headRefName,headRefOid,baseRefName,baseRefOid,files >records/pr.json
python3 -c 'import json,pathlib as p; p.Path("records/PR.md").write_bytes(json.load(open("records/pr.json"))["body"].encode())'
for id in 7486101150 7486127916; do
  gh api "repos/$REPO/issues/comments/$id" | python3 -c 'import json,sys;sys.stdout.write(json.load(sys.stdin)["body"])' >"records/$id.md"
done
cmp records/FINAL.md records/7486101150.md
