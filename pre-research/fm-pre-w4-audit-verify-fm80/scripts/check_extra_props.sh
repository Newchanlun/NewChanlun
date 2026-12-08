#!/usr/bin/env bash
set -euo pipefail

REPO="/var/tmp/fm-pre-w4-audit-verify-fm80/repo"
cd "$REPO"
source scripts/fm_env.sh
cd "$REPO/formal_math"

lake env lean --stdin <<'EOF'
import Chan.Audit.Separation.Fm80Decomp
import Chan.Audit.Separation.Fm80Centers
import Chan.Audit.Separation.Fm80UpperScan
import Chan.Audit.Math.Fm80FixedExpansion

open Chan.Defs.Level

#eval IO.println s!"Fm80Centers.gapTower IsLocalCanonical: {IsLocalCanonical Chan.Audit.Separation.Fm80Centers.gapTower}"
#eval IO.println s!"Fm80UpperScan.tower IsLocalCanonical: {IsLocalCanonical Chan.Audit.Separation.Fm80UpperScan.tower}"
#eval IO.println s!"Fm80FixedExpansion.nineTower IsLocalCanonical: {IsLocalCanonical Chan.Audit.Math.Fm80FixedExpansion.nineTower}"
#eval IO.println s!"Fm80FixedExpansion.sevenTower IsLocalCanonical: {IsLocalCanonical Chan.Audit.Math.Fm80FixedExpansion.sevenTower}"
#eval IO.println s!"Fm80FixedExpansion.nineTower cuts.length: {Chan.Audit.Math.Fm80FixedExpansion.nineTower.cuts.length}"
#eval IO.println s!"Fm80FixedExpansion.sevenTower cuts.length: {Chan.Audit.Math.Fm80FixedExpansion.sevenTower.cuts.length}"
#eval IO.println s!"Fm80Centers.upperGapCenter? zZone vs parity hull:"
#eval match Chan.Audit.Separation.Fm80Centers.upperGapCenter? with
  | none => IO.println "none"
  | some z =>
    let paritySegs := z.cover.zipIdx.filterMap fun (s, i) => if i % 2 == 0 then some s else none
    IO.println s!"zZone=[{z.zZone.hull.lo},{z.zZone.hull.hi}], parity ranges={paritySegs.map fun s => (s.range.lo, s.range.hi)}"
EOF
