#!/usr/bin/env bash
set -euo pipefail
root=/var/tmp/fm-pre-w4-draft-fm30-delay
artifacts=/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm30-delay
cd "$root/repo/formal_math"
test "$(git rev-parse HEAD)" = 25f7bebb53895d491a4618eede89bb391db47676
export FM_TMPDIR="$root/tmp"
source ../scripts/fm_env.sh
cp "$artifacts/Fm30DelayStmts.lean" "$artifacts/Fm30DelayWitnesses.lean" .
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -o .lake/build/lib/lean/Fm30DelayStmts.olean Fm30DelayStmts.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
  -o .lake/build/lib/lean/Fm30DelayWitnesses.olean Fm30DelayWitnesses.lean
cat > "$root/Audit.lean" <<'LEAN'
import Fm30DelayWitnesses

#synth LinearOrder (Fin 2)
#synth LinearOrder (Fin 1)
#synth Nontrivial (Fin 2)
#synth Nonempty (Fin 1)
#print axioms ChanTest.KlineBasicsWitnesses.fm30Delay_range_rewrite_witness
#print axioms ChanTest.KlineBasicsWitnesses.fm30Delay_span_rewrite_witness
#print axioms ChanTest.KlineBasicsWitnesses.fm30Delay_count_growth_witness
#print axioms ChanTest.KlineBasicsWitnesses.fm30Delay_owner_zero_witness
LEAN
lake env lean -DwarningAsError=true "$root/Audit.lean"
printf '四条草案精化成功，四条内核见证通过。\n'
