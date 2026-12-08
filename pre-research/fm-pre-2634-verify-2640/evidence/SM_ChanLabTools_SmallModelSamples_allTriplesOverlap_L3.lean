module

public import Chan.Defs.Alt.Zigzag
public import Chan.Proofs.CanonicalTowerExistence
public import Chan.Defs.Alt.Basic
public import Chan.Defs.Order.Bar
public import Chan.Defs.Order.IntervalAlg
public import Init.Data.List.Basic
public import Init.GetElem
public import Init.Prelude
public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Defs.Lattice
public import Mathlib.Order.Lattice

namespace ChanLab.Refuted.Probe

@[expose] public section

/-- 反驳 ChanLabTools.SmallModelSamples.allTriplesOverlap 在 3 段共端折线上的全称说法。 -/
def SM_ChanLabTools_SmallModelSamples_allTriplesOverlap_L3 : Prop :=
  let pred : List (Chan.Defs.Alt.Seg Nat) → Bool := (fun xs =>
  (List.range (xs.length - 2)).all fun i =>
    match xs[i]?, xs[i + 1]?, xs[i + 2]? with
    | Option.some a, Option.some b, Option.some c =>
      (fun a b c => Decidable.decide (Chan.Defs.Order.overlapsList a.range [b.range, c.range])) a b
        c
    | _unused, _unused_1, _unused_2 => Bool.false)
  ∀ z : Chan.Defs.Alt.Zigzag Nat, z.val.items.length = 3 → pred z.val.items = true

end

public section

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem SM_ChanLabTools_SmallModelSamples_allTriplesOverlap_L3_refuted : ¬ SM_ChanLabTools_SmallModelSamples_allTriplesOverlap_L3 := by
  intro h
  let xs := Chan.Proofs.CanonicalTower.prices [1, 0, 3, 2]
  let z : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  exact (by decide +kernel : (fun xs =>
  (List.range (xs.length - 2)).all fun i =>
    match xs[i]?, xs[i + 1]?, xs[i + 2]? with
    | Option.some a, Option.some b, Option.some c =>
      (fun a b c => Decidable.decide (Chan.Defs.Order.overlapsList a.range [b.range, c.range])) a b
        c
    | _unused, _unused_1, _unused_2 => Bool.false) z.val.items ≠ true) (h z (by decide +kernel))

end

end ChanLab.Refuted.Probe
