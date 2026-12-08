#!/usr/bin/env bash
set -euo pipefail
REPO="/var/tmp/fm-pre-w4-cex-fm50/repo"
source "$REPO/scripts/fm_env.sh"
cd "$REPO/formal_math"
lake build \
  Chan.Defs.Limits.Liveness \
  Chan.Defs.Alt.Zigzag \
  Chan.Proofs.DivergenceLimitsBoundedTerm \
  Chan.Proofs.CanonicalTowerBase \
  Chan.Proofs.CanonicalTowerExistence \
  Chan.Proofs.CutChainBasics \
  Chan.Proofs.LevelTowerBasics \
  Chan.Proofs.HistoryBasics \
  Chan.Proofs.DivergenceCloseout \
  Chan.Audit.Math.Fm84B37 \
  Chan.Audit.Math.Fm84EmptyTower
