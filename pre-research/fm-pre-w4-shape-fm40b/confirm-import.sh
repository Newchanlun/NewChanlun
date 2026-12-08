#!/bin/bash
set -eu
root=/var/tmp/fm-pre-w4-shape-fm40b
cd "$root"
cat > ImportSymbolic.lean <<'LEAN'
module
import Symbolic
#check ChanTest.StructImpulseWitnesses.readings_dip_formula
#check ChanTest.StructImpulseWitnesses.readings_uniform_gap_across_merge
LEAN
bash vmlean.sh lean "$root/ImportSymbolic.lean"
