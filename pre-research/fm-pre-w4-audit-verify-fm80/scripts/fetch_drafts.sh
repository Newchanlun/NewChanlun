#!/usr/bin/env bash
set -euo pipefail

REF="d9fc2f635cec070c26258716b18c7093a7df091f"
PREFIX="pre-research/fm-pre-w4-audit-draft-fm80/draft/formal_math"
DEST="/var/tmp/fm-pre-w4-audit-verify-fm80/draft_formal_math"

FILES=(
  "Chan/Audit/Math/Fm80FixedExpansion.lean"
  "Chan/Audit/Math/Fm80LevelLiteral.lean"
  "Chan/Audit/Separation/Fm80Base.lean"
  "Chan/Audit/Separation/Fm80Centers.lean"
  "Chan/Audit/Separation/Fm80Decomp.lean"
  "Chan/Audit/Separation/Fm80LevelRules.lean"
  "Chan/Audit/Separation/Fm80UpperScan.lean"
)

for f in "${FILES[@]}"; do
  dir=$(dirname "$f")
  orb run bash -lc "mkdir -p '$DEST/$dir'"
  gh api "repos/Newchanlun/NewChanlun/contents/$PREFIX/$f?ref=$REF" -H "Accept: application/vnd.github.raw" | orb run bash -lc "cat > '$DEST/$f'"
done

orb run bash -lc "cd '$DEST' && sha256sum ${FILES[*]}"
