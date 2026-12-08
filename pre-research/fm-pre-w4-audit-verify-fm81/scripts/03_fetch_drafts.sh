#!/usr/bin/env bash
set -euo pipefail

REF="779ee5c3261570cc1d1286224e1334973bbbb214"
BASE_API="repos/Newchanlun/NewChanlun/contents"
DRAFT_ROOT="pre-research/fm-pre-w4-audit-draft-fm81/draft/formal_math"
ORB_TARGET="/var/tmp/fm-pre-w4-audit-verify-fm81/repo/formal_math"
ORB_REF="/var/tmp/fm-pre-w4-audit-verify-fm81/ref"

FILES=(
  "Chan/Audit/Cases/SegmentStandardizationCase.lean"
  "Chan/Audit/Math/PrecisionRefutation.lean"
  "Chan/Audit/Math/SegmentBoundaryRefutation.lean"
  "Chan/Audit/Separation/PenRuleSeparation.lean"
  "Chan/Audit/Separation/SegmentRuleSeparation.lean"
)

orb -m ubuntu -w /var/tmp mkdir -p "$ORB_REF"

for rel in "${FILES[@]}"; do
  dir="$(dirname "$rel")"
  orb -m ubuntu -w /var/tmp mkdir -p "$ORB_TARGET/$dir"
  gh api "$BASE_API/$DRAFT_ROOT/$rel?ref=$REF" -H "Accept: application/vnd.github.raw" \
    | orb -m ubuntu -w /var/tmp tee "$ORB_TARGET/$rel" >/dev/null
  echo "Fetched $rel"
done

# 同时拉取附录和裁定 r2 到 ref 目录供只读核对
gh api "$BASE_API/pre-research/fm-pre-w4-audit-draft-fm81/logs/w2-2296-plan-appendix.md?ref=$REF" -H "Accept: application/vnd.github.raw" \
  | orb -m ubuntu -w /var/tmp tee "$ORB_REF/w2-2296-plan-appendix.md" >/dev/null

gh api "$BASE_API/evidence/2296-ruling-r2/w2-2296-ruling-r2.md?ref=1aa7546fe5489fb50a19d6c3c13cfc520207ed15" -H "Accept: application/vnd.github.raw" \
  | orb -m ubuntu -w /var/tmp tee "$ORB_REF/w2-2296-ruling-r2.md" >/dev/null

echo "Verifying SHA-256 of fetched drafts inside OrbStack:"
orb -m ubuntu -w "$ORB_TARGET" sha256sum "${FILES[@]}"
echo "Verifying SHA-256 of w2-2296-plan-appendix.md:"
orb -m ubuntu -w "$ORB_REF" sha256sum w2-2296-plan-appendix.md w2-2296-ruling-r2.md
