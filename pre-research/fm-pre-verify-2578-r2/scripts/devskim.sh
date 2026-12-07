#!/bin/bash
set -eu
d="$PWD"
git -C checkout show HEAD:.github/devskim-baseline.json >checkout/.github/devskim-baseline.json
python3 - <<'PY2'
from pathlib import Path
import json,subprocess
root=Path("checkout")
paths=[x["path"] for x in json.loads((root/".github/devskim-reviewed-1488.json").read_text())["files"]]
assert all(not x.startswith("formal/") for x in paths)
for x in paths:
 p=root/x
 if not p.is_file():
  p.parent.mkdir(parents=True,exist_ok=True)
  p.write_bytes(subprocess.check_output(["git","-C","checkout","show","HEAD:"+x]))
PY2
for ref in HEAD^2 HEAD; do
 if [ "$ref" = HEAD ]; then v=head; else v=base; fi
 dir="$d/scan-$v"
 mkdir -p "$dir"
 git -C checkout diff --name-only HEAD^2 HEAD | while read -r f; do
  mkdir -p "$dir/$(dirname "$f")"
  git -C checkout show "$ref:$f" >"$dir/$f"
 done
 [ -s "logs/$v.sarif.json" ] || docker run --pull=never --rm -v "$dir:/workspace" -w /workspace devskim-scanner:1.0.90 /workspace /workspace/result.sarif "**/.git/**"
 cp "$dir/result.sarif" "logs/$v.sarif.json"
 python3 checkout/scripts/devskim_reviewed_false_positives.py --sarif "$dir/result.sarif" --false-positives checkout/.github/devskim-reviewed-1488.json --source-root "$d/checkout"
 bash checkout/scripts/devskim_sarif_gate.sh --sarif "$dir/result.sarif" --scanner-outcome success --artifact-name devskim-sarif --artifact-outcome success --retention-days 14 --expected-tool-name devskim --expected-tool-version 1.0.90+fb2d676ce4 --baseline checkout/.github/devskim-baseline.json --false-positives checkout/.github/devskim-reviewed-1488.json --source-root "$d/checkout"
done
