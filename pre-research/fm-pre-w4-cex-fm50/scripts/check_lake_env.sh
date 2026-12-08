#!/usr/bin/env bash
set -euo pipefail
REPO="/var/tmp/fm-pre-w4-cex-fm50/repo"
source "$REPO/scripts/fm_env.sh"
cd "$REPO/formal_math"
echo "LEAN=$(which lean)"
lean --version
lake --version
ls -la .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean 2>&1 || true
lake build --no-build Chan.Defs.Limits.Liveness Chan.Proofs.DivergenceLimitsBoundedTerm Chan.Proofs.CanonicalTowerBase Chan.Proofs.CanonicalTowerExistence Chan.Proofs.CutChainBasics Chan.Proofs.LevelTowerBasics Chan.Proofs.HistoryBasics Chan.Proofs.DivergenceCloseout Chan.Audit.Math.Fm84B37 Chan.Audit.Math.Fm84EmptyTower 2>&1 || true
