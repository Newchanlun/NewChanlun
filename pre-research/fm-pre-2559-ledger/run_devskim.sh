#!/usr/bin/env bash
set -euo pipefail
D=/Volumes/AgentStorage/fm/tmp/fm-pre-2559-ledger
REPO="$D/repo"
TMP="$(mktemp -d /tmp/fm2559-devskim.XXXXXX)"
cleanup() {
  rm -rf "$TMP"
}
trap cleanup EXIT

# 复制本分支相对 main 改动的全部文件（保持相对路径，与 devskim.yml 增量扫描同口径）
while IFS= read -r -d '' rel; do
  mkdir -p "$TMP/$(dirname "$rel")"
  cp "$REPO/$rel" "$TMP/$rel"
done < <(git -C "$REPO" diff --name-only -z main HEAD)

docker run --rm --volume "$TMP:/workspace" --workdir /workspace \
  devskim-scanner:1.0.90 /workspace /workspace/out.sarif "" \
  > "$D/devskim_docker.log" 2>&1

cp "$TMP/out.sarif" "$D/devskim_out.sarif"

python3 "$REPO/scripts/devskim_reviewed_false_positives.py" \
  --sarif "$TMP/out.sarif" \
  --false-positives "$REPO/.github/devskim-reviewed-1488.json" \
  --source-root "$REPO" \
  > "$D/devskim_classify.json"

python3 - "$D/devskim_classify.json" "$REPO/.github/devskim-baseline.json" <<'PY' | tee "$D/devskim_summary.txt"
import json, sys
from pathlib import Path

cls = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
base = json.loads(Path(sys.argv[2]).read_text(encoding="utf-8"))
base_keys = set(base["keys"] if isinstance(base, dict) and "keys" in base else base)
new_keys = [k for k in cls["keys"] if k not in base_keys]
print(f"excluded_results={cls['excluded_results']} remaining_results={cls['remaining_results']} total_keys={len(cls['keys'])} new_keys={len(new_keys)}")
for k in new_keys:
    print("NEW:", k)
if new_keys:
    sys.exit(1)
PY
