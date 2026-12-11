module

import ChanLab.Refuted.Signal.NT16Price

/-! # 独审的逐笔干预：只导入公开否证，直接读账中左段的来源。 -/

open Chan.Defs Chan.Defs.Signal Chan.Defs.Limits
open ChanLab.Signal ChanLab.Signal.NT16Price
open ChanLab.Signal.NT17Reversal (rule coarseDir)
open ChanLab.Signal.NT16Forward (extract)

namespace ChanLabTools.NT16PriceCases
section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 4096

/-- 跳过候选的 raw / hits / visible：直接记录各正层各真切点的段来源；
    即使缺段也照录 none，不会静默丢掉命中。 -/
def viaLedger (ps : List ℚ) : List (Nat × Nat × Option Nat) :=
  match canonicalTower? rule coarseDir (extract ps) with
  | none => []
  | some w => (List.range w.cuts.length).flatMap fun k =>
      match book ps (k+1) with
      | none => []
      | some d => ((List.range (d.steps.length+1)).filter (isThirdBuy d)).map fun c =>
          (k+1,c,d.steps[c-1]?.map fun s => s.source.last)

/-- 在反例的同一份已见前 73 笔上，交换第 74 笔：向上则不会封住末上段。 -/
def liftLast := counter.take 73 ++ [13]

theorem singleTickIntervention :
    liftLast.take 73 = counter.take 73 ∧
    liftLast[72]? = some (58/5) ∧ liftLast[73]? = some 13 ∧
    viaLedger (counter.take 73) = [(1,8,some 69)] ∧
    viaLedger counter = [(1,8,some 72)] ∧
    viaLedger liftLast = [(1,8,some 69)] ∧
    viaLedger calibration = [(1,8,some 72)] ∧
    viaLedger shortBlock = [(1,8,some 72)] := by
  decide +kernel

/-- 否证的是「所有延拓必有更高价」：同一已发出买点的前缀也容许回升。 -/
def laterRise (i : Nat) : ℚ := if i = 74 then 13 else bad i

theorem oppositeFutures :
    prefixOf laterRise 74 = prefixOf bad 74 ∧
    laterRise 72 < laterRise 74 ∧
    (∀ e > 72, bad e < bad 72) := by
  refine ⟨?_,by decide +kernel,fun _ h => (strictlyBelowSamePoint h).2.1⟩
  apply List.ext_getElem
  · simp [prefixOf]
  · intro i h _
    have hi : i < 74 := by simpa [prefixOf] using h
    simp [prefixOf,laterRise]

example : ¬ FirstReadForcesHigher := FirstReadForcesHigher_refuted
end
end ChanLabTools.NT16PriceCases
