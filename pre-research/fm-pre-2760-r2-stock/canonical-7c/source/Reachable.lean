import GuardContract
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Order Chan.Defs.Center Chan.Defs.Signal
open Fund7a
namespace Fund7c
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 4096

inductive Scenario | below | touch | clear deriving DecidableEq, Repr
def low : Scenario → ℚ | .below => 54/5 | .touch => 11 | .clear => 58/5
def live (w : Scenario) : List ℚ := (Fund7a.prices.set 70 (low w)).take 74
theorem threePresent (w : Scenario) : (Fund7a.read 1 (live w)).isSome := by
  cases w <;> decide +kernel
def run (w : Scenario) := (Fund7a.read 1 (live w)).get (threePresent w)

theorem isLive (w : Scenario) :
    InScope (live w) (base (live w)) 1 (tower (live w)) (run w) := by
  constructor
  · cases w <;> decide +kernel
  · cases w <;> decide +kernel
  · decide
  · exact (Option.some_get (threePresent w)).symm
  · cases w <;> decide +kernel
  · cases w <;> decide +kernel
  · cases w <;> decide +kernel

def backRow (d : Decomposition ℚ) (c : Nat) := d.steps[c-1]? |>.map fun s =>
  (s.dir, s.source.first,s.source.last,s.entry,s.exit,s.range.lo,s.range.hi)

/-- 三条路径第 71 笔（下标 70）以外逐点完全相同，第 74 笔是同一个 13。 -/
theorem singleObservation (w : Scenario) :
    (live w).length = 74 ∧ (live w).take 70 = (live .clear).take 70 ∧
    (live w)[70]? = some (low w) ∧ (live w).drop 71 = (live .clear).drop 71 ∧
    (live w)[27]? = some 11 ∧ (live w)[72]? = some (58/5) ∧
    (live w).getLast? = some 13 ∧ live .clear = pre 74 := by cases w <;> decide +kernel

/-- 同一个初始三段种子、同一离开/回试来源、同一对可观察原端价；
    触沿或跌入时 maxExt 如实延长覆盖，不能假装最终 Center 全值相等。 -/
theorem seedAndRanges (w : Scenario) :
    (centerAt (run w) 8).map seedID = (centerAt (run .clear) 8).map seedID ∧
    (centerAt (run w) 8).map zinfo =
      some (0,(if w = .clear then 7 else 8),10,11) ∧
    (((tower (live w)).val.cuts)[0]?) = some [0,9,18,27,36,45,54,63,72] ∧
    backRow (run w) 7 = some (.up,54,63,21/2,25/2,21/2,25/2) ∧
    backRow (run w) 8 = some (.down,63,72,25/2,58/5,low w,25/2) ∧
    (run w).prices? 7 = some (25/2,58/5) := by cases w <;> decide +kernel

theorem threeSignals (w : Scenario) :
    phaseAt (run w) 6 = some .oscillation ∧
    phaseAt (run w) 8 = some (if w = .clear then .departure else .oscillation) ∧
    ((centerAt (run w) 8).bind (fun z => z.firstShapeIndex? .up (run w).steps)) =
      (if w = .clear then some 6 else none) ∧
    isThirdBuy (run w) 8 = decide (w = .clear) := by cases w <;> decide +kernel

/-- 向已经形成三买的路径继续加段，使下一次向下回试仍严格在同核上。 -/
def moreQuotes := quotes ++ ([64/5,14] : List ℚ)
def later := (([9] : List ℚ) ++ (moreQuotes.zip moreQuotes.tail).flatMap segmentTicks ++ [12]).take 92
theorem laterPresent : (Fund7a.read 1 later).isSome := by decide +kernel
def lateD := (Fund7a.read 1 later).get laterPresent
theorem laterLive : InScope later (base later) 1 (tower later) lateD := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide
  · exact (Option.some_get laterPresent).symm
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem sameCenterLater :
    later.length = 92 ∧ later.take 74 = live .clear ∧ (run .clear).steps = lateD.steps.take 8 ∧
    centerAt lateD 8 = centerAt lateD 10 ∧ centerAt lateD 8 = centerAt (run .clear) 8 ∧
    (centerAt lateD 10).map zinfo = some (0,7,10,11) ∧
    isThirdBuy lateD 8 = true ∧
    backRow lateD 9 = some (.up,72,81,58/5,13,58/5,13) ∧
    backRow lateD 10 = some (.down,81,90,13,64/5,64/5,13) ∧
    phaseAt lateD 8 = some .departure ∧ phaseAt lateD 10 = some .departure ∧
    (centerAt lateD 10).bind (fun z => z.firstShapeIndex? .up lateD.steps) = some 6 ∧
    (centerAt lateD 10).map (fun z => z.thirdShapeAt .up lateD.steps 8) = some false ∧
    isThirdBuy lateD 10 = false := by decide +kernel

-- 连纯价格形状的高越/回试向下/全段严格在上方三项都核过，仍不等于正式信号。
theorem priceEventButNoSignal :
    (do let z ← centerAt lateD 10
        let l ← lateD.steps[8]?
        let b ← lateD.steps[9]?
        pure (decide (z.thirdBuyEvent l b))) = some true ∧
    isThirdBuy lateD 10 = false := by decide +kernel

theorem realizedNonConverse :
    ∃ ps b k t d c z back, InScope ps b k t d ∧ d.recent d.origin c = some z ∧
      d.steps[c-1]? = some back ∧ back.dir = .down ∧ z.core.hi < back.range.lo ∧
      isThirdBuy d c = false := by
  refine ⟨later,base later,1,tower later,lateD,10,
    ((centerAt lateD 10).get (by decide +kernel)),
    ((lateD.steps[9]?).get (by decide +kernel)), laterLive, ?_⟩
  decide +kernel

#print axioms guarded_converse
#print axioms fund_iff
#print axioms pullbackVsThirdBuy
#print axioms isLive
#print axioms singleObservation
#print axioms seedAndRanges
#print axioms threeSignals
#print axioms laterLive
#print axioms sameCenterLater
#print axioms priceEventButNoSignal
#print axioms realizedNonConverse
end Fund7c
