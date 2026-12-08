module

public import Chan.Defs.Alt.Zigzag
public import Chan.Proofs.CanonicalTowerExistence
public import Chan.Proofs.CleanSplitRelations

namespace ChanLab.Open.DropOpen2634

universe u

@[expose] public section

/-- 加强 Chan.Proofs.CleanSplit.earlyTimingPullback_false_of_window9：删去第 6 号绑定 `hlt`（从 0 开始）。 -/
def Drop_Chan_2e_Proofs_2e_CleanSplit_2e_earlyTimingPullback_5f_false_5f_of_5f_window9_p6 : Prop :=
  ∀ {_P : Type u} [_inst : LinearOrder _P] {_xs : List (Chan.Defs.Alt.Seg _P)} {_seed _t : Nat},
  Eq (Chan.Defs.Center.window? _xs _seed (instHAdd.hAdd _seed 9)).isSome Bool.true →
    Eq (Chan.Defs.Level.earlyTimingPullback _xs _seed _t) Bool.false

end

end ChanLab.Open.DropOpen2634
