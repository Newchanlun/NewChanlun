module

public import ChanLab.Proved.Fin.Portfolio.DynamicNamedOption.Examples

/-! # 第一拍少一张可买的低腿，期权策略还能跟到账吗？
股单依然实成，只把供买 450 的两张减为一张。 -/

namespace ChanLab.Fin.DynamicNamedOption.Example
open ChanLab.Fin.FiniteCallMarket

@[expose] public section

def FollowsTightTape : Prop := Strategy opening X tight

theorem FollowsTightTape_refuted : ¬ FollowsTightTape := by
  intro h
  have cap1 := (((strategy_iff opening X tight initOK).mp h 1).2 .buyLow)
  have xn (i : Fin 2) : X (1:Pre).castSucc i = x0 i := by rw [normalize]; rfl
  have yn (i : Fin 2) : X (1:Pre).succ i = x1 i := by rw [normalize]; rfl
  simp only [orders,xn,yn] at cap1
  change (∑ i, need (units (x0 i)) (units (x1 i)) .buyLow) ≤ 1 at cap1
  revert cap1; decide +kernel

end
end ChanLab.Fin.DynamicNamedOption.Example
