#!/usr/bin/env bash
set -euo pipefail

TC="/home/silencehan/.elan/toolchains/leanprover--lean4---v4.36.0/bin"
unset LEAN_SYSROOT
export PATH="${TC}:${PATH}"

cd /var/tmp/fm-pre-w4-rev-fm25/formal_math

lean --version
lake --version

lake build \
  Chan.Defs.Signal.RhythmTimeline \
  Chan.Defs.Dynamics.Divergence \
  Chan.Defs.Level.NoCap \
  Chan.Proofs.DirectionReadersStructure \
  Chan.Audit.Cases.Fm82BottomThirdSell
