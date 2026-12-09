#!/usr/bin/env bash
set -euo pipefail
source /var/tmp/fm-pre-w4-rev-fm33/repo/scripts/fm_env.sh
cd /var/tmp/fm-pre-w4-rev-fm33/repo/formal_math
lake build \
  Chan.Defs.Base.Instance \
  Chan.Defs.Path.History \
  Chan.Proofs.PenBasics \
  Chan.Proofs.PenBridge \
  Chan.Proofs.SegLandMain \
  Chan.Proofs.SegLandPipeline
