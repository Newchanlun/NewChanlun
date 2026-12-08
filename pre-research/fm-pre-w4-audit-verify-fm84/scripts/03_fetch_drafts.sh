#!/usr/bin/env bash
set -euo pipefail

REF="c16c5d9a2cd661aeec3c69fe44473f65f0206f37"
PREFIX="pre-research/fm-pre-w4-audit-draft-fm84/draft/formal_math"
DEST="/var/tmp/fm-pre-w4-audit-verify-fm84/draft_src/formal_math"

FILES=(
  "Chan/Audit/Math/Fm84B31.lean"
  "Chan/Audit/Math/Fm84B37.lean"
  "Chan/Audit/Math/Fm84EmptyTower.lean"
  "Chan/Audit/Math/Fm84M14.lean"
  "Chan/Audit/Separation/Fm84BasesAndRules.lean"
  "Chan/Audit/Separation/Fm84Pending.lean"
  "Chan/Audit/Separation/Fm84TiedCuts.lean"
)

for f in "${FILES[@]}"; do
  dir="$(dirname "$DEST/$f")"
  orb -m ubuntu mkdir -p "$dir"
  gh api "repos/Newchanlun/NewChanlun/contents/${PREFIX}/${f}?ref=${REF}" -H "Accept: application/vnd.github.raw" \
    | orb -m ubuntu tee "$DEST/$f" > /dev/null
done

orb -m ubuntu bash -c "cd '$DEST' && sha256sum ${FILES[*]}"
