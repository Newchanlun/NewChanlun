#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
H=3a06aad51d54aea8056cec71028733f52b336a7a
B=dc21f39b075fdc0d91ebd3a45318b6e5c2104220
repo=repos/Newchanlun/NewChanlun
gh api --paginate "$repo/commits/$H/check-runs?per_page=100" --jq '.check_runs[] | select(.name=="DevSkim" or .name=="ci-ok" or .name=="formal-math-pr") | {name,id,app_id:.app.id,status,conclusion,head_sha}' | jq -s . >logs/检查.json
gh api "$repo/pulls/2610" --jq '{head_sha:.head.sha,base_sha:.base.sha,base_branch:.base.ref,body}' >logs/收尾PR.json
python3 - <<'PY'
from pathlib import Path
import json
p=json.loads(Path('logs/收尾PR.json').read_text())
print('收尾正文与快照字节相同:',p['body'].encode()==Path('PR正文.md').read_bytes())
PY
git -C checkout ls-remote origin refs/pull/2610/head refs/heads/main >logs/收尾引用.txt
end=$(awk '$2=="refs/heads/main"{print $1}' logs/收尾引用.txt)
if [[ $end != "$B" ]]; then
  git -C checkout fetch -q --filter=blob:none origin "$end"
  git -C checkout log --format='%H %s' --name-status "$B..$end" >logs/主干新增.txt
else
  echo 主干未前进 >logs/主干新增.txt
fi
cat logs/收尾引用.txt logs/主干新增.txt logs/检查.json
