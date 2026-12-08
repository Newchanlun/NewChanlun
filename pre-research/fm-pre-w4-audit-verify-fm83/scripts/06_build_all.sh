#!/usr/bin/env bash
set -euo pipefail

WORKDIR="/var/tmp/fm-pre-w4-audit-verify-fm83"
source "${WORKDIR}/repo/scripts/fm_env.sh"
cd "${WORKDIR}/repo/formal_math"

MODULES=(
  "Chan.Audit.Separation.Fm83TrendKind"
  "Chan.Audit.Separation.Fm83Consol"
  "Chan.Audit.Separation.Fm83Nest"
  "Chan.Audit.Separation.Fm83Turn"
  "Chan.Audit.Separation.Fm83Windows"
  "Chan.Audit.Math.Fm83Return"
  "Chan.Audit.Math.Fm83NestLiteral"
  "Chan.Audit.Math.LiteralRefutations"
)

for mod in "${MODULES[@]}"; do
  echo "=== Building ${mod} ==="
  lake build --wfail "${mod}"
done
echo "=== ALL MODULES BUILT SUCCESSFULLY ==="
