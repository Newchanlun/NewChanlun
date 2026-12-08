#!/usr/bin/env bash
set -euo pipefail

DRAFT_SHA="ca37593bd1d3633a744fb38c7d7f611dbc8131b8"
PREFIX="pre-research/fm-pre-w4-audit-draft-fm83/draft/formal_math"
WORKDIR="/var/tmp/fm-pre-w4-audit-verify-fm83"

FILES=(
  "Chan/Audit/Math/Fm83NestLiteral.lean"
  "Chan/Audit/Math/Fm83Return.lean"
  "Chan/Audit/Separation/Fm83Consol.lean"
  "Chan/Audit/Separation/Fm83Nest.lean"
  "Chan/Audit/Separation/Fm83TrendKind.lean"
  "Chan/Audit/Separation/Fm83Turn.lean"
  "Chan/Audit/Separation/Fm83Windows.lean"
)

for rel in "${FILES[@]}"; do
  dir=$(dirname "${rel}")
  orb -m ubuntu mkdir -p "${WORKDIR}/drafts/${dir}" "${WORKDIR}/repo/formal_math/${dir}"
  gh api "repos/Newchanlun/NewChanlun/contents/${PREFIX}/${rel}?ref=${DRAFT_SHA}" -H "Accept: application/vnd.github.raw" \
    | orb -m ubuntu tee "${WORKDIR}/drafts/${rel}" > /dev/null
  orb -m ubuntu cp "${WORKDIR}/drafts/${rel}" "${WORKDIR}/repo/formal_math/${rel}"
done

orb -m ubuntu bash -lc "cd ${WORKDIR}/drafts && sha256sum ${FILES[*]}"
