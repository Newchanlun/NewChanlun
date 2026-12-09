#!/usr/bin/env bash
set -euo pipefail
orb -m ubuntu bash -lc '
set -euo pipefail
cd /var/tmp/fm-pre-w4-rev-fm51/repo
source scripts/fm_env.sh
cd formal_math
findmnt /var/tmp/fm-pre-w4-rev-fm51/repo/formal_math/.lake/packages
lake --offline build \
  Chan.Hypotheses.Dynamics \
  Chan.Proxy.Macd \
  Chan.Proofs.DynamicsCrossing \
  Chan.Proofs.DivergenceLimitsBoundedTerm \
  ChanTest.DynamicsCrossingWitnesses \
  ChanTest.Fm2556NestedAndLimitsWitnesses
'
