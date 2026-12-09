#!/usr/bin/env bash
set -euo pipefail
source /var/tmp/fm-pre-w4-draft-fm25/scripts/fm_env.sh
cd /var/tmp/fm-pre-w4-draft-fm25/formal_math
lake build Chan.Defs.Dynamics.Divergence Chan.Proofs.DirectionReadersStructure Chan.Audit.Cases.Fm82BottomThirdSell
