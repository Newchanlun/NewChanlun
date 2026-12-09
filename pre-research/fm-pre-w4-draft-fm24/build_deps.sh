#!/usr/bin/env bash
set -euo pipefail

source /var/tmp/fm-pre-w4-draft-fm24/repo/scripts/fm_env.sh
cd /var/tmp/fm-pre-w4-draft-fm24/repo/formal_math
lake build --offline \
  Chan.Defs.Level.TrendType \
  Chan.Defs.Level.CarryNine \
  Chan.Defs.Alt.Zigzag \
  Chan.Audit.Math.LiteralRefutations
