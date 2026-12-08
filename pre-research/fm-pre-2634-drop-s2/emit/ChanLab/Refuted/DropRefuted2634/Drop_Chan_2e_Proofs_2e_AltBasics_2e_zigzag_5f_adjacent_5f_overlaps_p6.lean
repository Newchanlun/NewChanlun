module

public import Chan.Defs.Alt.Zigzag
public import Chan.Proofs.CanonicalTowerExistence
public import Chan.Proofs.AltBasics
public import Mathlib.Order.Lattice

namespace ChanLab.Refuted.DropRefuted2634

universe u

@[expose] public section

/-- 加强 Chan.Proofs.AltBasics.zigzag_adjacent_overlaps：删去第 6 号绑定 `ha`（从 0 开始）。 -/
def Drop_Chan_2e_Proofs_2e_AltBasics_2e_zigzag_5f_adjacent_5f_overlaps_p6 : Prop :=
  ∀ {_P : Type u} [_inst : LinearOrder _P] (_z : Chan.Defs.Alt.Zigzag _P) {_i : Nat}
  {_a _b : Chan.Defs.Alt.Seg _P},
  Eq (List.instGetElem?NatLtLength.getElem? _z.val.items (instHAdd.hAdd _i 1)) (Option.some _b) →
    Chan.Defs.Order.overlaps _a.range _b.range

end

public section

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem Drop_Chan_2e_Proofs_2e_AltBasics_2e_zigzag_5f_adjacent_5f_overlaps_p6_refuted : ¬ Drop_Chan_2e_Proofs_2e_AltBasics_2e_zigzag_5f_adjacent_5f_overlaps_p6.{u} := by
  intro greater
  let xs := Chan.Proofs.CanonicalTower.prices [1, 0, 3, 2]
  let priceEmb : Chan.Defs.Path.OrderEmb Nat (ULift.{u} Nat) := ⟨ULift.up, fun _ _ => Iff.rfl⟩
  let ys := xs.map (Chan.Defs.Alt.Seg.mapEmb priceEmb)
  let smZ : Chan.Defs.Alt.Zigzag (ULift.{u} Nat) := ⟨⟨ys, by decide⟩, by decide⟩
  let smArg3 : Nat := 1
  let smArg4 := smZ.toAltSeq.items[0]'(by decide)
  let smArg5 := smZ.toAltSeq.items[2]'(by decide)
  have impossible := @greater (ULift.{u} Nat) (inferInstance) (smZ) (smArg3) (smArg4) (smArg5) (by decide +kernel)
  exact (of_decide_eq_false (by decide +kernel)) impossible

end

end ChanLab.Refuted.DropRefuted2634
