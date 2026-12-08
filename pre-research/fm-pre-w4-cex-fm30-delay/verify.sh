#!/bin/bash
set -euo pipefail
task=/var/tmp/fm-pre-w4-cex-fm30-delay
art=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm30-delay
cd "$task/repo/formal_math"
cp "$task/Fm30DelayStmts.lean" "$task/Fm30DelayWitnesses.lean" .
bash "$art/run.sh" -o .lake/build/lib/lean/Fm30DelayStmts.olean Fm30DelayStmts.lean
bash "$art/run.sh" -o .lake/build/lib/lean/Fm30DelayWitnesses.olean Fm30DelayWitnesses.lean
cat > CheckAxioms.lean <<'LEAN'
import Fm30DelayWitnesses
open ChanTest.KlineBasicsWitnesses
#print axioms fm30Delay_owner_zero_witness
#print axioms fm30Delay_range_rewrite_witness
#print axioms fm30Delay_span_rewrite_witness
#print axioms fm30Delay_count_growth_witness
#synth LinearOrder (Fin 0)
#synth LinearOrder (Fin 1)
#synth Nonempty (Fin 1)
#synth Nontrivial (Fin 2)
LEAN
bash "$art/run.sh" CheckAxioms.lean
