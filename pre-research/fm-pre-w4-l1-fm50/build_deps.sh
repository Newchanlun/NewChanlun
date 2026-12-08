#!/usr/bin/env bash
set -euo pipefail

cd /var/tmp/fm-pre-w4-l1-fm50
source scripts/fm_env.sh
cd formal_math
export LEAN_NUM_THREADS=4
lake build --wfail \
  Chan.Proofs.DivergenceLimitsBoundedTerm \
  Chan.Proofs.CanonicalTowerBase \
  Chan.Proofs.CanonicalTowerExistence \
  Chan.Proofs.CutChainBasics \
  Chan.Proofs.LevelTowerBasics \
  Chan.Proofs.HistoryBasics
