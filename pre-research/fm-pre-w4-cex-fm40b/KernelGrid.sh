#!/bin/bash
set -eu
root=/var/tmp/fm-pre-w4-cex-fm40b
cat > "$root/KernelGrid.lean" <<'LEAN_2625'
module

import Chan.Defs.Dynamics.StructImpulse

namespace FM40bKernelGrid

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Dynamics

private def mk (d : Dir) (t : Nat) (p q : ℚ) : ImpulseLeg :=
  let s := Seg.ofBounds d ⟨min p q - 1, max p q + 1,
    le_trans (sub_le_self _ (by decide)) (le_trans min_le_max (le_add_of_nonneg_right (by decide)))⟩
    ⟨t, t + 1, Nat.le_succ t⟩ p q
    ⟨le_trans (sub_le_self _ (by decide)) (min_le_left ..),
      le_trans (le_max_left ..) (le_add_of_nonneg_right (by decide))⟩
    ⟨le_trans (sub_le_self _ (by decide)) (min_le_right ..),
      le_trans (le_max_right ..) (le_add_of_nonneg_right (by decide))⟩
  ⟨s, DirectedEndpoints.fromSeg s, Nat.lt_succ_self t⟩

private def grid : List ℚ := [-1, 0, 1 / 2]

/-- 两段方向固定而四个端价独立取值，跨度分别 [1,2]、[3,4]。 -/
private def auditOne (a b c d : ℚ) : Prop :=
  let l₁ := mk .up 1 a b
  let l₂ := mk .down 3 c d
  let w₁ : ImpulseWindow := ⟨l₁, [], List.IsChain.singleton _⟩
  let w₂ : ImpulseWindow := ⟨l₂, [], List.IsChain.singleton _⟩
  let adj : l₁.followedBy l₂ := by
    change Dir.up ≠ Dir.down ∧ ((2 : Nat) = 3 ∨ 2 + 1 = 3)
    decide +kernel
  let w : ImpulseWindow := ⟨l₁, [l₂], List.isChain_cons_cons.mpr ⟨adj, List.IsChain.singleton _⟩⟩
  let pre := mk .down 0 0 1
  let adjPre : pre.followedBy l₁ := by
    change Dir.down ≠ Dir.up ∧ ((1 : Nat) = 1 ∨ 1 + 1 = 1)
    decide +kernel
  let u := b-a
  let v := d-c
  l₁.speedAlong .up = u ∧ l₂.speedAlong .up = v ∧
  impulseIn .endpointDiff .up w = v-u ∧
  impulseIn .posVar .up w = max (v-u) 0 ∧
  impulseZero .endpointDiff .up 0 w = v ∧
  impulseZero .posVar .up 0 w = max u 0 + max (v-u) 0 ∧
  impulsePre .endpointDiff .up pre w adjPre = v-1 ∧
  impulsePre .posVar .up pre w adjPre = max (u-1) 0 + max (v-u) 0 ∧
  impulseIn .posVar .up w = impulseIn .posVar .up w₁ +
    impulsePre .posVar .up l₁ w₂ adj ∧
  impulseZero .posVar .up 0 w = impulseZero .posVar .up 0 w₁ +
    impulsePre .posVar .up l₁ w₂ adj

private instance (a b c d : ℚ) : Decidable (auditOne a b c d) := by
  unfold auditOne
  infer_instance

private def pass (a : ℚ) : Bool :=
  grid.all fun b => grid.all fun c => grid.all fun d => decide (auditOne a b c d)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
example : pass (-1) = true ∧ pass 0 = true ∧ pass (1 / 2) = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end FM40bKernelGrid
LEAN_2625
bash "$root/lean.sh" "$root/KernelGrid.lean"
