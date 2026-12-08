#!/bin/bash
set -eu
cd '/var/tmp/fm-pre-verify-2636-r1/repo/formal_math'
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
cat > '/var/tmp/fm-pre-verify-2636-r1/Extra.lean' <<'LEAN'
import Chan.Audit.Separation.Fm82Oscillation
import Chan.Audit.Separation.SegmentRuleSeparation
import Chan.Audit.Math.Fm80FixedExpansion
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Signal Chan.Defs.Level
open Chan.Audit.Separation
#eval (Fm82Oscillation.z.core.lo,Fm82Oscillation.z.core.hi,Fm82Oscillation.stage.prices? 3,Fm82Oscillation.stage.prices? 4)
open Chan.Audit.Math.SegmentBoundaryRefutation
def testBars := (risingChainBars (-3) [-1,-2,0,-1,0]).map fun b => point (-b.lo)
#eval (parsePens oldPenRule (klineNormalize ⟨.down⟩ testBars)).map fun p => (p.dir == .down,p.start.pivot.extreme,p.stop.pivot.extreme)
#eval (SegmentRuleSeparation.w9Pens.length,SegmentRuleSeparation.w9Pens.map (fun p => p.stop.pivot.extreme))
#eval (Chan.Audit.Math.Fm80FixedExpansion.sevenTower.stages?).map fun (_,s) => s.items.length
LEAN
lake env lean '/var/tmp/fm-pre-verify-2636-r1/Extra.lean'
