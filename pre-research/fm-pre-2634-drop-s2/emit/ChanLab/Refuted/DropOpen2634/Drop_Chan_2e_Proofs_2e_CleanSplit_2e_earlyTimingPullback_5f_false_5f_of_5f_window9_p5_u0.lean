module

public import Chan.Defs.Alt.Zigzag
public import Chan.Proofs.CanonicalTowerExistence
public import Chan.Proofs.CleanSplitRelations

namespace ChanLab.Refuted.DropOpen2634



@[expose] public section

/-- 加强 Chan.Proofs.CleanSplit.earlyTimingPullback_false_of_window9：删去第 5 号绑定 `hw9`（从 0 开始）。 宇宙取 0；该实例已足以否证原命题族。 -/
def Drop_Chan_2e_Proofs_2e_CleanSplit_2e_earlyTimingPullback_5f_false_5f_of_5f_window9_p5_u0 : Prop :=
  ∀ {_P : Type} [_inst : LinearOrder _P] {_xs : List (Chan.Defs.Alt.Seg _P)} {_seed _t : Nat},
  instLTNat.lt _t (instHAdd.hAdd _seed 9) →
    Eq (Chan.Defs.Level.earlyTimingPullback _xs _seed _t) Bool.false

end

public section

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem Drop_Chan_2e_Proofs_2e_CleanSplit_2e_earlyTimingPullback_5f_false_5f_of_5f_window9_p5_u0_refuted : ¬ Drop_Chan_2e_Proofs_2e_CleanSplit_2e_earlyTimingPullback_5f_false_5f_of_5f_window9_p5_u0 := by
  intro greater
  let xs := Chan.Proofs.CanonicalTower.prices [0, 3, 2, 3, 0, 1, 0, 1]
  let smZ : Chan.Defs.Alt.Zigzag Nat := ⟨⟨xs, by decide⟩, by decide⟩
  let smArg3 : Nat := 0
  let smArg4 : Nat := 7
  have impossible := @greater (Nat) (inferInstance) (smZ.toAltSeq.items) (smArg3) (smArg4) (by decide +kernel)
  exact (by decide +kernel : ¬ _) impossible

end

end ChanLab.Refuted.DropOpen2634
