#!/bin/bash
set -euo pipefail
d=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm31
cp "$d/Fm31Witnesses.lean" Fm31Witnesses.lean
lean -o .lake/build/lib/lean/Fm31Witnesses.olean Fm31Witnesses.lean
{
  echo 'import Fm31Witnesses'
  sed -n 's/^theorem \([a-zA-Z0-9_]*\).*/#print axioms ChanTest.FractalBasicsWitnesses.\1/p' Fm31Witnesses.lean
} > WitnessAxiomsFM31.lean
lean WitnessAxiomsFM31.lean
