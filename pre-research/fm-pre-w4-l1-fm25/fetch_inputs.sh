#!/usr/bin/env bash
set -euo pipefail

OUT="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm25"
mkdir -p "$OUT/inputs"

fetch() {
  local api_path="$1"
  local dest="$2"
  local attempt=1
  while [ $attempt -le 5 ]; do
    if gh api "$api_path" -H "Accept: application/vnd.github.raw" > "$dest.tmp" 2>"$dest.err"; then
      mv "$dest.tmp" "$dest"
      rm -f "$dest.err"
      return 0
    fi
    echo "Retry $attempt for $api_path: $(cat "$dest.err")" >&2
    attempt=$((attempt + 1))
    sleep 1
  done
  echo "FAILED to fetch $api_path" >&2
  return 1
}

fetch "repos/Newchanlun/NewChanlun/contents/pack/w4-stmts/Fm25Frozen.lean?ref=0f71f9f678c5a89200f857cd9e2c42fbad082373" "$OUT/inputs/Fm25Frozen.lean"
fetch "repos/Newchanlun/NewChanlun/contents/pack/w4-stmts/Fm25Witnesses.lean?ref=0f71f9f678c5a89200f857cd9e2c42fbad082373" "$OUT/inputs/Fm25Witnesses.lean"
fetch "repos/Newchanlun/NewChanlun/contents/formal_math/verification/runner/README.md?ref=8852fec33e6a2750b45f803e6a93bb354efb75fe" "$OUT/inputs/runner-README.md"
fetch "repos/Newchanlun/NewChanlun/contents/pre-research/fm-pre-w4-draft-fm25/REPORT.md?ref=92faea2562312d61798a23fc038602974b8a0d86" "$OUT/inputs/draft-REPORT.md"
fetch "repos/Newchanlun/NewChanlun/contents/pre-research/fm-pre-w4-rev-fm25/REPORT.md?ref=1e62cb88af70d403d9d37ae79729bc6185f682ee" "$OUT/inputs/rev-REPORT.md"
fetch "repos/Newchanlun/NewChanlun/contents/pack/w4-stmts/cex-local/fm25/REPORT.md?ref=2730543d281060f9e4cc16141b7da667499b8670" "$OUT/inputs/cex-REPORT.md"

echo "=== SHA256 CHECK ==="
shasum -a 256 "$OUT/inputs/Fm25Frozen.lean" "$OUT/inputs/Fm25Witnesses.lean"
