module

public import ChanLab.Proved.TrendType.FirstPointObstruction

/-!
# TT3 已否证：只归并贴尾原子块仍不能使主线 firstPoint 可达（#2634 走势类型层）
-/

namespace ChanLab.TrendType

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal ChanLab.Signal

@[expose] public section

def MergedFirstPointReachable : Prop :=
  ∃ (d : Decomposition Nat) (side : Dir) (cut : Nat),
    (∀ b ∈ d.ledger.completed,
      ∃ (g : List (AtomicBlock d.steps)) (hne : g ≠ [])
        (hch : g.IsChain (fun a b => a.stop = b.first)),
        b = chainToFinished g hne hch) ∧
    firstPoint d ampStrengthNat side cut = true

end

public section

theorem MergedFirstPointReachable_refuted : ¬ MergedFirstPointReachable := by
  rintro ⟨d, side, cut, hall, htrue⟩
  rw [firstPoint_false_of_completed_chainToFinished d ampStrengthNat side cut hall] at htrue
  cases htrue

end

end ChanLab.TrendType
