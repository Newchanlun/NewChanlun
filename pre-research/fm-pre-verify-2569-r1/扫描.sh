#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p 扫描输入 绑定原件
git -C checkout diff --name-only ffa1f20 HEAD > 扫描路径.txt
while IFS= read -r f; do mkdir -p "扫描输入/$(dirname "$f")"; cp "checkout/$f" "扫描输入/$f"; done < 扫描路径.txt
python3 - <<'PY'
import json,subprocess
from pathlib import Path
for e in json.load(open('checkout/.github/devskim-reviewed-1488.json'))['files']:
 p=e['path']; assert not p.startswith('formal/')
 f=Path('绑定原件')/p;f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(subprocess.check_output(['git','-C','checkout','show','HEAD:'+p]))
PY
ign=$(sed -n 's/^[[:space:]]*"\(\*\*\/.git\/.*\)"$/\1/p' checkout/.github/workflows/devskim.yml)
test -n "$ign"
docker run --rm --network none -v "$PWD/扫描输入:/workspace" -w /workspace devskim-scanner:1.0.90 /workspace /workspace/devskim-results.sarif "$ign"
s="$PWD/扫描输入/devskim-results.sarif"
jq '[.runs[].results[]|{path:.locations[0].physicalLocation.artifactLocation.uri,rule:.ruleId}]|group_by(.)|map({path:.[0].path,rule:.[0].rule,n:length})' "$s"
python3 checkout/scripts/devskim_reviewed_false_positives.py --sarif "$s" --false-positives checkout/.github/devskim-reviewed-1488.json --source-root 绑定原件
bash checkout/scripts/devskim_sarif_gate.sh --sarif "$s" --scanner-outcome success --artifact-name local-sarif --artifact-outcome success --retention-days 14 --expected-tool-name devskim --expected-tool-version 1.0.90+fb2d676ce4 --baseline checkout/.github/devskim-baseline.json --false-positives checkout/.github/devskim-reviewed-1488.json --source-root 绑定原件
