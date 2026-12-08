#!/usr/bin/env bash
set -euo pipefail

WORKDIR="/var/tmp/fm-pre-w4-audit-verify-fm83"
source "${WORKDIR}/repo/scripts/fm_env.sh"
cd "${WORKDIR}/repo/formal_math"

# Verify .lake/packages points exclusively to our copy
test "$(realpath .lake/packages)" = "${WORKDIR}/packages"
test "$(realpath .lake/packages/mathlib)" = "${WORKDIR}/packages/mathlib"

# Dry run / check one lightweight module first
lake build --no-build --wfail Chan.Audit.Separation.Fm83TrendKind 2>&1 || true
