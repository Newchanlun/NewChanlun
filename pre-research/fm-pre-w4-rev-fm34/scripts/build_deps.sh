#!/usr/bin/env bash
set -euo pipefail

cd /var/tmp/fm-pre-w4-rev-fm34/repo
source scripts/fm_env.sh
cd formal_math
lake --offline build \
  Chan.Defs.Base.Instance \
  Chan.Defs.Alt.Zigzag \
  Chan.Defs.Level.CarryNine \
  Chan.Proofs.AltBasics \
  Chan.Proofs.CanonicalTowerExistence \
  Chan.Proofs.CanonicalTowerHistory \
  Chan.Proofs.LivenessBasics \
  Chan.Proxy.Macd
