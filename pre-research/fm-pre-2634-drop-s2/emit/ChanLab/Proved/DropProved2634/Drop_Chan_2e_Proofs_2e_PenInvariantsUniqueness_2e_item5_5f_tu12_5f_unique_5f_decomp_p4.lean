module

public import Chan.Defs.Alt.Zigzag
public import Chan.Proofs.CanonicalTowerExistence
public import Chan.Proofs.PenInvariantsUniqueness

namespace ChanLab.Proved.DropProved2634

universe u

@[expose] public section

/-- 加强 Chan.Proofs.PenInvariantsUniqueness.item5_tu12_unique_decomp：删去第 4 号绑定 `_hdisj`（从 0 开始）。 -/
def Drop_Chan_2e_Proofs_2e_PenInvariantsUniqueness_2e_item5_5f_tu12_5f_unique_5f_decomp_p4 : Prop :=
  ∀ {_P : Type u} [_inst : LinearOrder _P] (_r : Chan.Defs.Base.PenRule)
  (_bars : List (Chan.Defs.Base.MergedBar _P)),
  Chan.Defs.Base.IsInclusionFree _bars →
    List.IsChain (Chan.Defs.Base.ValidPenPair _r _bars) (Chan.Defs.Base.scanLocalFractals _bars) →
      And
        (∀ (_xs : List (Chan.Defs.Base.LocalFractal _P)),
          Iff (Chan.Proofs.PenInvariantsOldDecomp.ValidPenDecompOld _r _bars _xs)
            (Eq _xs (Chan.Defs.Base.scanLocalFractals _bars)))
        (Chan.Defs.Base.ValidPenDecomp _r _bars (Chan.Defs.Base.scanLocalFractals _bars))

end

public section

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem Drop_Chan_2e_Proofs_2e_PenInvariantsUniqueness_2e_item5_5f_tu12_5f_unique_5f_decomp_p4_proved : Drop_Chan_2e_Proofs_2e_PenInvariantsUniqueness_2e_item5_5f_tu12_5f_unique_5f_decomp_p4 :=
  fun {_P} [LinearOrder _P] _r _bars _hfree _hch =>
  have _h :=
    Chan.Proofs.PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule _r _bars _hfree _hch;
  ⟨_h.left, _h.right.right.left⟩

end

end ChanLab.Proved.DropProved2634
