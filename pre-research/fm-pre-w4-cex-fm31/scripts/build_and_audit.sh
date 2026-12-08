#!/usr/bin/env bash
set -euo pipefail

LOGDIR="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm31/logs"
INDIR="/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm31/inputs"
mkdir -p "$LOGDIR"

orb -m ubuntu bash -lc '
set -euo pipefail
cd /var/tmp/fm-pre-w4-cex-fm31/repo
source scripts/fm_env.sh
cd formal_math

echo "=== Building base Defs modules ==="
lake build Chan.Defs.Base.Fractal Chan.Defs.Path.History 2>&1 | tee /mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm31/logs/build-base.log

AUDIT=/var/tmp/fm-pre-w4-cex-fm31/audit
mkdir -p "$AUDIT"
cp /mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm31/inputs/Fm31Stmts.lean "$AUDIT/Fm31Stmts.lean"
cp /mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm31/inputs/Fm31Witnesses.lean "$AUDIT/Fm31Witnesses.lean"

echo "=== Typechecking Fm31Stmts.lean ==="
lake env lean -R "$AUDIT" -o "$AUDIT/Fm31Stmts.olean" "$AUDIT/Fm31Stmts.lean" 2>&1 | tee /mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm31/logs/typecheck-stmts.log

echo "=== Typechecking Fm31Witnesses.lean ==="
LEAN_PATH="$AUDIT:$(lake env printenv LEAN_PATH)" lake env lean -R "$AUDIT" -o "$AUDIT/Fm31Witnesses.olean" "$AUDIT/Fm31Witnesses.lean" 2>&1 | tee /mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm31/logs/typecheck-witnesses.log

cat > "$AUDIT/AxiomsCheck.lean" << "EOF"
module
public import Fm31Witnesses

#print axioms ChanTest.FractalBasicsWitnesses.fm31_four_shapes_pairwise_examples
#print axioms ChanTest.FractalBasicsWitnesses.fm31_adjacent_not_pairwise
#print axioms ChanTest.FractalBasicsWitnesses.fm31_loose_fractal_extreme_examples
#print axioms ChanTest.FractalBasicsWitnesses.fm31_merged_center_zero_counterexample
#print axioms ChanTest.FractalBasicsWitnesses.fm31_merged_output_count_counterexamples
#print axioms ChanTest.FractalBasicsWitnesses.fm31_raw_counterexamples
#print axioms ChanTest.FractalBasicsWitnesses.fm31_raw_output_rewrites_while_projections_stay
EOF

echo "=== Checking axioms on Fm31Witnesses.lean ==="
LEAN_PATH="$AUDIT:$(lake env printenv LEAN_PATH)" lake env lean -R "$AUDIT" "$AUDIT/AxiomsCheck.lean" 2>&1 | tee /mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm31/logs/witness-axioms.log
'
