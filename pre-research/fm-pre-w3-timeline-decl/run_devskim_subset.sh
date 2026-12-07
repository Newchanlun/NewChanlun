#!/usr/bin/env bash
set -euo pipefail

REPO="$1"
OUT_SARIF="$2"
MODE="${3:-scan}" # "scan" or "gate"

SCAN_DIR="/tmp/w3-timeline-decl-devskim-$$"
cleanup() { rm -rf "$SCAN_DIR"; }
trap cleanup EXIT

mkdir -p "$SCAN_DIR"

FILES=(
  "formal_math/Chan/Defs/Signal/RhythmTimeline.lean"
  "formal_math/statement-lock.json"
  "formal_math/HISTORY.md"
  "formal_math/formalization.yaml"
  ".github/devskim-reviewed-1488.json"
)

for f in "${FILES[@]}"; do
  mkdir -p "$SCAN_DIR/$(dirname "$f")"
  cp "$REPO/$f" "$SCAN_DIR/$f"
done

IGNORE_GLOBS="**/.git/**,**/bin/**,**/.chanlun/block-topology/concept_registry.json,**/.chanlun/block-topology/morse_landscape.json,**/.chanlun/block-topology/meta.json,**/.chanlun/concept_registry.json,**/skills-lock.json,**/chanlun/review-results/treasury-reverify-t1-armR-trades-golden-20260727.json,**/tmp/**,**/.claude/skills/brainstorming/**,**/.agents/skills/diagnosing-bugs/**,**/.claude/skills/diagnosing-bugs/**"

docker run --rm \
  --volume "$SCAN_DIR:/workspace" \
  --workdir /workspace \
  devskim-scanner:1.0.90 \
  /workspace \
  /workspace/devskim-results.sarif \
  "$IGNORE_GLOBS"

cp "$SCAN_DIR/devskim-results.sarif" "$OUT_SARIF"

if [ "$MODE" = "gate" ]; then
  "$REPO/scripts/devskim_sarif_gate.sh" \
    --sarif "$OUT_SARIF" \
    --scanner-outcome success \
    --artifact-name devskim-sarif \
    --artifact-outcome success \
    --retention-days 14 \
    --expected-tool-name 'devskim' \
    --expected-tool-version '1.0.90+fb2d676ce4' \
    --baseline "$REPO/.github/devskim-baseline.json" \
    --false-positives "$REPO/.github/devskim-reviewed-1488.json" \
    --source-root "$REPO"
fi
