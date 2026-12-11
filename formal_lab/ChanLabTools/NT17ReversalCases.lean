module

import ChanLab.Refuted.Signal.NT17Reversal

/-! # NT-17 消费例：用同一段历史的背驰力度比较三个切点。 -/

namespace ChanLabTools.NT17ReversalCases

open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Dynamics
open ChanLab.Tower ChanLab.Signal.NT17Reversal

/-- 把任意配方与比较模式代入同一条报价带；不能因为反转点漏报就认定全塔没有点。 -/
example (recipe : ForceRecipe) (mode : ForceCompareMode) :
    let J := divJudge recipe mode history
    ConfirmedDownUpAt 71 ∧ SignalAt J 52 ∧ SignalAt J 123 ∧ ¬ SignalAt J 71 := by
  obtain ⟨turn, miss, sell, buy⟩ := reversalCounterexample (divJudge recipe mode history)
  exact ⟨turn, sell, buy, miss⟩

set_option maxRecDepth 200000

/-- 非零观察起点仍沿用整层切点。实际取账后在同一账上试三个正式入口。 -/
example (J : StrengthJudge ℚ) (side : Dir) :
    ∃ d, decomposition? 1 5 = some d ∧ d.origin = 5 ∧
      firstPoint d J side 8 = false ∧ secondStrength? d J side 8 = none ∧ thirdPoint d side 8 = false := by
  have hb : (stageBook? 1 5).isSome := by decide +kernel
  let d := (stageBook? 1 5).get hb
  have hs : stageBook? 1 5 = some d := (Option.some_get hb).symm
  have ht : ChanLab.Signal.canonicalTower? rule coarseDir base = some tower := canonical_tower.1
  have readBook : decomposition? 1 5 = stageBook? 1 5 := by
    simp [ChanLab.Signal.decompAtDepth?, ht]
  have hd := readBook.trans hs
  have hk : rawCut? 1 8 = some 71 := by rw [stage_coordinates.1]; decide
  exact ⟨d, hd, (book_bounds hs).1.2, noSignal J side hd hk⟩

/-- 若声称某力度可覆盖全部有向端点，确认尾取在 71 之后就可直接导出矛盾。 -/
example (J : StrengthJudge ℚ) {endRaw : Nat} (h : 71 < endRaw) :
    ¬ TrendEndpointsCovered J endRaw :=
  fun hAll => TrendEndpointAlwaysSignals_refuted ⟨J, endRaw, h, hAll⟩

/-- 同一底层坐标在两个报价时刻的可读性不同；这只比较当前报价带的前缀。 -/
example : (atTime 71).2 ≠ (atTime 72).2 ∧ (atTime 72).2 ≠ (atTime 142).2 := by
  rw [clockRead.1,clockRead.2.1,clockRead.2.2.2]
  decide

end ChanLabTools.NT17ReversalCases
