#!/usr/bin/env bash
set -euo pipefail
WORK="/Volumes/AgentStorage/fm/work/fm-pre-2296-second-scope"
REPO="$WORK/repo"
BASE="$(git -C "$REPO" merge-base origin/main HEAD)"
HEAD="$(git -C "$REPO" rev-parse HEAD)"
STAGE="$WORK/devskim-stage"
rm -rf "$STAGE"
mkdir -p "$STAGE"

{
  echo "BASE=$BASE"
  echo "HEAD=$HEAD"
  echo "IMAGE=devskim-scanner:1.0.90"
  date -u +"STARTED_UTC=%Y-%m-%dT%H:%M:%SZ"
} > "$WORK/logs/devskim_meta.txt"

git -C "$REPO" diff --name-only "$BASE" "$HEAD" | while read -r rel; do
  mkdir -p "$STAGE/$(dirname "$rel")"
  git -C "$REPO" show "$HEAD:$rel" > "$STAGE/$rel"
done

docker run --pull=never --rm \
  --volume "$STAGE:/workspace" \
  --workdir /workspace \
  devskim-scanner:1.0.90 \
  /workspace \
  /workspace/devskim-results.sarif \
  "**/.git/**,**/bin/**,**/.chanlun/block-topology/concept_registry.json,**/.chanlun/block-topology/morse_landscape.json,**/.chanlun/block-topology/meta.json,**/.chanlun/concept_registry.json,**/skills-lock.json,**/chanlun/review-results/treasury-reverify-t1-armR-trades-golden-20260727.json,**/tmp/**,**/.claude/skills/brainstorming/**,**/.agents/skills/diagnosing-bugs/**,**/.claude/skills/diagnosing-bugs/**" \
  > "$WORK/logs/devskim_scan.log" 2>&1

cp "$STAGE/devskim-results.sarif" "$WORK/logs/devskim-results.sarif"
rm -rf "$STAGE"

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
