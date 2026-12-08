#!/bin/bash
set -eu
root=/var/tmp/fm-pre-w4-shape-fm40b
cd "$root"
cat > Fields.lean <<'LEAN'
module
import Fm40bStmts
namespace ShapeFields
open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Dynamics Chan.Proofs.StructImpulseBasics
private def mk (d : Dir) (t : Nat) (p q : ℚ) : ImpulseLeg :=
  let s := Seg.ofBounds d ⟨min p q - 1, max p q + 1,
    le_trans (sub_le_self _ (by decide)) (le_trans min_le_max (le_add_of_nonneg_right (by decide)))⟩
    ⟨t, t+1, Nat.le_succ t⟩ p q
    ⟨le_trans (sub_le_self _ (by decide)) (min_le_left ..),
      le_trans (le_max_left ..) (le_add_of_nonneg_right (by decide))⟩
    ⟨le_trans (sub_le_self _ (by decide)) (min_le_right ..),
      le_trans (le_max_right ..) (le_add_of_nonneg_right (by decide))⟩
  ⟨s,DirectedEndpoints.fromSeg s,Nat.lt_succ_self t⟩
private def win (p q r s : ℚ) : ImpulseWindow :=
  ⟨mk .up 1 p q, [mk .down 3 r s], by
    apply List.isChain_cons_cons.mpr
    refine ⟨?_,List.IsChain.singleton _⟩
    change Dir.up ≠ Dir.down ∧ ((2 : Nat) = 3 ∨ 2 + 1 = 3)
    decide +kernel⟩
private def one (x : ImpulseLeg) : ImpulseWindow := ⟨x,[],List.IsChain.singleton _⟩
private instance (a b : ℚ) (x y z : ImpulseLeg) : Decidable (LegPriceMix a b x y z) := by
  unfold LegPriceMix
  infer_instance
private instance (a b : ℚ) (x y z : ImpulseWindow) : Decidable (WindowPriceMix a b x y z) := by
  unfold WindowPriceMix
  infer_instance
private def test (p q r s : ℚ) : Prop :=
  let x := win p q r s
  let y := win 1 (-1) 0 2
  let z := win (2*p+1) (2*q-1) (2*r) (2*s+2)
  let u := q-p
  let v := s-r
  WindowPriceMix 2 1 z x y ∧ ¬ WindowPriceMix 2 1 (one z.first) x y ∧
    ¬ WindowPriceMix 2 1 (win (2*p+1) (2*q-1) (2*r) (2*s+3)) x y ∧
    ¬ LegPriceMix 2 1 (mk .down 1 (2*p+1) (2*q-1)) x.first y.first ∧
    ¬ LegPriceMix 2 1 (mk .up 2 (2*p+1) (2*q-1)) x.first y.first ∧
    speeds .up x = [u,v] ∧ speedIncrements 1 (speeds .up x) = [u-1,v-u] ∧
    impulseIn .endpointDiff .up z = 2*impulseIn .endpointDiff .up x + impulseIn .endpointDiff .up y ∧
    impulseZero .endpointDiff .up 1 z =
      2*impulseZero .endpointDiff .up 1 x + impulseZero .endpointDiff .up (-1) y
private instance (p q r s : ℚ) : Decidable (test p q r s) := by
  unfold test
  infer_instance
private def vals : List ℚ := [-1,1/2]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem grid :
    (vals.all fun p => vals.all fun q => vals.all fun r => vals.all fun s =>
      decide (test p q r s)) = true := by decide +kernel
#print axioms grid
end ShapeFields
LEAN
bash vmlean.sh lean "$root/Fields.lean"
