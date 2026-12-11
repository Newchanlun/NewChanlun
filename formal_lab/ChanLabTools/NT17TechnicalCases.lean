module

import ChanLab.Refuted.Signal.NT17Technical

/-! # 单一公开入口的消费者：预期的段来源只从 13 个原报价计算。 -/
namespace ChanLabTools.NT17TechnicalCases
open Chan.Defs Chan.Defs.Alt Chan.Defs.Signal ChanLab.Signal.NT17Technical
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 4096

abbrev Fields := Nat × Nat × Dir × ℚ × ℚ × ℚ × ℚ
def fields (s : Seg ℚ) : Fields :=
  (s.source.first,s.source.last,s.dir,s.entry,s.exit,s.range.lo,s.range.hi)

def window (i : Nat) : Option Fields := do
  let start := 4 + 12*i
  let prices := (quotes.drop start).take 13
  guard (prices.length == 13)
  let a ← prices.head?
  let b ← prices.getLast?
  return (start,start+12,if a < b then .up else .down,a,b,← prices.min?,← prices.max?)

/-- 实际解析的全部 141 段：原 K 起讫、方向、进出价及窗内高低逐行相同。 -/
theorem allSources :
    some ((closed quotes).items.map fields) = (List.range 141).mapM window := by
  rw [rawToCert]; decide +kernel

/-- 段界 71 两边共用原 K 第 856 拍，不在图上以第 71 拍替代。 -/
theorem rawBoundary :
    (closed quotes).items[70]?.map fields = some (844,856,.down,6,2,2,6) ∧
    (closed quotes).items[71]?.map fields = some (856,868,.up,2,16,2,16) := by
  rw [rawToCert]; decide +kernel

example (J : StrengthJudge ℚ) :
    turnAt (closed quotes) 71 ∧ ¬ hasSignal (closed quotes) J 71 ∧
      hasSignal (closed quotes) J 52 ∧ hasSignal (closed quotes) J 123 := parsed J

example (J : StrengthJudge ℚ) :
    ∃ d, book (closed quotes) 1 0 = some d ∧ cutAt (closed quotes) 1 6 = some 52 ∧
      isThirdSell d 6 = true ∧ cutAt (closed quotes) 1 14 = some 123 ∧ isThirdBuy d 14 = true :=
  (parsedWithControls J).2.2

example : ¬ ConfirmedTurnAlwaysSignals := ConfirmedTurnAlwaysSignals_refuted
end ChanLabTools.NT17TechnicalCases
