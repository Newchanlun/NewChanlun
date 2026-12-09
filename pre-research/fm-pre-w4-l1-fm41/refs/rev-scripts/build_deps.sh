#!/usr/bin/env bash
set -euo pipefail

cd /var/tmp/fm-pre-w4-rev-fm41/repo/formal_math
source ../scripts/fm_env.sh
lake --offline build \
  Chan.Defs.Dynamics.Divergence \
  Chan.Defs.Path.History \
  Chan.Defs.Limits.Liveness \
  Chan.Defs.Dynamics.StructImpulse \
  Chan.Defs.Level.NoCap \
  Chan.Proofs.DivergenceLimitsExtremeRef \
  Chan.Proofs.ForceSpecBasics \
  Chan.Proofs.SecondPointCandidatesCausality \
  Chan.Proofs.DivergenceLimitsNestedRightEnd \
  Chan.Audit.Separation.Fm82ThirdPoints \
  Chan.Audit.Separation.Fm83Turn \
  ChanTest.SignalWitnesses
