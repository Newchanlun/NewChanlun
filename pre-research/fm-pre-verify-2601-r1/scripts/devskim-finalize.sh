#!/usr/bin/env bash
set -euo pipefail
WORK="/Volumes/AgentStorage/fm/work/fm-pre-verify-2601-r1"
REPO="$WORK/src"
BASE="$(git -C "$REPO" merge-base origin/main HEAD)"
HEAD="$(git -C "$REPO" rev-parse HEAD)"
python3 "$REPO/scripts/devskim_reviewed_false_positives.py" \
  --sarif "$WORK/logs/devskim-results.sarif" \
  --false-positives "$REPO/.github/devskim-reviewed-1488.json" \
  --source-root "$REPO" \
  > "$WORK/logs/devskim_fp.log"

bash "$REPO/scripts/devskim_sarif_gate.sh" \
  --sarif "$WORK/logs/devskim-results.sarif" \
  --scanner-outcome success \
  --artifact-name devskim-sarif \
  --artifact-outcome success \
  --retention-days 14 \
  --expected-tool-name devskim \
  --expected-tool-version "1.0.90+fb2d676ce4" \
  --baseline "$REPO/.github/devskim-baseline.json" \
  --false-positives "$REPO/.github/devskim-reviewed-1488.json" \
  --source-root "$REPO" \
  > "$WORK/logs/devskim_gate.log"

date -u +"FINISHED_UTC=%Y-%m-%dT%H:%M:%SZ" >> "$WORK/logs/devskim_meta.txt"
cat "$WORK/logs/devskim_meta.txt"
cat "$WORK/logs/devskim_fp.log"
cat "$WORK/logs/devskim_gate.log"
