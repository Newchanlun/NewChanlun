#!/usr/bin/env bash
set -euo pipefail

OUT="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm41"
REPO="/var/tmp/fm-pre-w4-rev-fm41/repo/formal_math"

cp "$OUT/inputs/Fm41Stmts.revised.lean" "$OUT/Fm41Stmts.lean"
cp "$OUT/inputs/Fm41Witnesses.revised.lean" "$OUT/Fm41Witnesses.lean"

echo "=== Count theorems ==="
echo -n "Fm41Stmts.lean theorems: "
grep -c '^theorem ' "$OUT/Fm41Stmts.lean"
echo -n "Fm41Stmts.lean sorry lines: "
grep -c '^  sorry$' "$OUT/Fm41Stmts.lean"
echo -n "Fm41Witnesses.lean theorems: "
grep -c '^theorem ' "$OUT/Fm41Witnesses.lean"

echo "=== Check forbidden constructs ==="
if grep -En '\b(native_decide|axiom|unsafe|implemented_by|set_option)\b|#eval' "$OUT/Fm41Stmts.lean" "$OUT/Fm41Witnesses.lean"; then
  echo "FORBIDDEN_FOUND"
  exit 1
else
  echo "FORBIDDEN_CLEAN"
fi

echo "=== Check sorry in Fm41Witnesses.lean ==="
if grep -En '\bsorry\b' "$OUT/Fm41Witnesses.lean"; then
  echo "SORRY_IN_WITNESSES"
  exit 1
else
  echo "WITNESSES_NO_SORRY"
fi

echo "=== Check namespaces ==="
grep -n '^namespace ' "$OUT/Fm41Stmts.lean" "$OUT/Fm41Witnesses.lean"

echo "=== SHA-256 ==="
shasum -a 256 "$OUT/Fm41Stmts.lean" "$OUT/Fm41Witnesses.lean"

echo "=== Typecheck final deliverables on baseline ==="
cd "$REPO"
source ../scripts/fm_env.sh
lake env lean \
  -DautoImplicit=false \
  -DrelaxedAutoImplicit=false \
  -Dlinter.unusedVariables=true \
  "$OUT/Fm41Stmts.lean" \
  > "$OUT/logs/final_stmts_typecheck.log" 2>&1
echo "final_stmts_typecheck EXIT=$? warnings=$(wc -l < "$OUT/logs/final_stmts_typecheck.log")"

lake env lean \
  -DautoImplicit=false \
  -DrelaxedAutoImplicit=false \
  -Dlinter.unusedVariables=true \
  "$OUT/Fm41Witnesses.lean" \
  > "$OUT/logs/final_witnesses_typecheck.log" 2>&1
echo "final_witnesses_typecheck EXIT=$? lines=$(wc -l < "$OUT/logs/final_witnesses_typecheck.log")"
