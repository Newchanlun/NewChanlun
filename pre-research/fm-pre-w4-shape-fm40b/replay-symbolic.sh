#!/bin/bash
set -eu
root=/var/tmp/fm-pre-w4-shape-fm40b
cat > "$root/Symbolic.lean" <<'LEAN'
module
public import Fm40bWitnesses
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
@[expose] public section
namespace ChanTest.StructImpulseWitnesses
open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Dynamics
/-- 回吐幅度正且任意小时，三段读数确为这两条仿射式。 -/
theorem readings_dip_formula (eps : ℚ) (h : 0 < eps) :
    impulseFromRest .up (dip eps h) = ⟨1 + eps, 6 + 2 * eps⟩ := by
  have h₁ : -eps - (5 : ℚ) ≤ 0 := by linarith
  have h₂ : 0 ≤ 6 - ((5 : ℚ) - eps) + eps := by linarith
  simp [dip, leg, Seg.ofBounds, impulseFromRest, impulseZero, readSamples,
    ImpulseLeg.speedAlong, segSlope, orientValue, DirectedEndpoints.fromSeg]
  constructor
  · ring
  · rw [max_eq_right h₁, max_eq_left h₂]
    ring

/-- 三段路径任意逼近零回吐时，和合并成一段相比，两项读数都保持统一正间隔。 -/
theorem readings_uniform_gap_across_merge (eps : ℚ) (h : 0 < eps) (small : eps ≤ 1 / 10) :
    let smallDip := impulseFromRest .up (dip eps h)
    let merged := impulseFromRest .up (single (leg 0 3 (by decide) 0 6))
    9 / 10 ≤ merged.terminalSpeed - smallDip.terminalSpeed ∧
      4 ≤ smallDip.positiveVariation - merged.positiveVariation := by
  have hm : impulseFromRest .up (single (leg 0 3 (by decide) 0 6)) = ⟨2, 2⟩ := by decide +kernel
  dsimp only
  rw [readings_dip_formula eps h, hm]
  constructor <;> dsimp <;> linarith

end ChanTest.StructImpulseWitnesses
#print axioms ChanTest.StructImpulseWitnesses.readings_dip_formula
#print axioms ChanTest.StructImpulseWitnesses.readings_uniform_gap_across_merge
LEAN
cd "$root"
bash vmlean.sh bash -c 'cd "$1" && lean -o Symbolic.olean Symbolic.lean' _ "$root"
