import Signals
namespace Reversal
open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order Chan.Defs.Level Chan.Defs.Signal
open Chan.Defs.Dynamics ChanLab.Tower ChanLab.Signal
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 4096

theorem bSome : (book 1 0).isSome := by decide +kernel
def d1 := (book 1 0).get bSome
theorem account : dec 1 0 = some d1 := (readBook 1 0).trans (Option.some_get bSome).symm
def a := d1.ledger.completed[0]'(by decide +kernel)
def b := d1.ledger.completed[1]'(by decide +kernel)
def centerData (z : Center ℚ) :=
  (z.start,z.stop,z.core.lo,z.core.hi,z.zZone.hull.lo,z.zZone.hull.hi)

theorem adjacent : d1.ledger.completed = [a,b] ∧
    (a.first,a.stop,b.first,b.stop) = (0,8,8,16) ∧
    (classifyTrend a,classifyTrend b) = (some .downtrend,some .uptrend) ∧
    a.centers.map centerData = [(0,4,28,38,26,40),(4,8,6,10,5,10)] ∧
    b.centers.map centerData = [(8,12,4,14,2,16),(12,16,32,36,32,37)] ∧
    d1.marks = [0,8,16] ∧ confirmedRow R 1 d1.steps = [8,16] ∧
    R.confirmed 1 d1.steps [] 0 8 = true ∧ R.confirmed 1 d1.steps [0] 8 16 = true ∧
    d1.closingDir? 7 = some .down ∧ d1.steps[8]?.map (·.dir) = some .up ∧
    coord 1 a.stop = some 71 ∧ coord 1 b.first = some 71 ∧ coord 1 b.stop = some 141 := by
  decide +kernel

def spanRead (s : Seg ℚ) : Nat × Nat × ℚ × ℚ × ℚ × ℚ :=
  (s.source.first,s.source.last,s.entry,s.exit,s.range.lo,s.range.hi)
theorem priceRead :
    (book 2 0).map (fun d => d.steps.map spanRead) =
      some [(0,71,40,2,2,40),(71,141,2,31,2,38)] ∧
    (∀ s ∈ d1.steps, DivGeometry.bounds? history s.source = some (s.range.lo,s.range.hi) ∧
      history[s.source.first]? = some s.entry ∧ history[s.source.last]? = some s.exit) := by
  decide +kernel

-- 同一层内，两个相邻完成块从同一确认界衔接，前为下跌，后为上涨。
def ConfirmedDownUpAt (p : Nat) : Prop :=
  ∃ (m o : Nat) (d : Decomposition ℚ), dec m o = some d ∧
    ∃ q ∈ d.ledger.completed.zip d.ledger.completed.tail,
      classifyTrend q.1 = some .downtrend ∧ classifyTrend q.2 = some .uptrend ∧
      q.1.stop = q.2.first ∧
      q.1.stop ∈ confirmedRow R m d.steps ∧ q.2.stop ∈ confirmedRow R m d.steps ∧
      coord m q.1.stop = some p ∧ coord m q.2.first = some p ∧
      ∃ e, coord m q.2.stop = some e ∧ 0 < p ∧ p < e

theorem realTurn : ConfirmedDownUpAt 71 := by
  refine ⟨1,0,d1,account, (a,b),?_,?_⟩
  · rw [adjacent.1]; simp
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,141,?_,by decide,by decide⟩ <;> decide +kernel

theorem positiveControl :
    thirdPoint d1 .down 6 = true ∧ isThirdSell d1 6 = true ∧ coord 1 6 = some 52 ∧
    thirdPoint d1 .up 14 = true ∧ isThirdBuy d1 14 = true ∧ coord 1 14 = some 123 ∧
    (book 0 0).map (fun d => (isPseudoThirdSell d 32,isPseudoThirdBuy d 103)) = some (true,true) ∧
    (book 2 0).isSome = true := by decide +kernel

/-- 正控同样是存在于本塔、同一观察起点上的 T 三分支命中。 -/
theorem visibleElsewhere (J : StrengthJudge ℚ) : SignalAt J 52 ∧ SignalAt J 123 := by
  constructor
  · exact ⟨1,0,6,d1,.down,account,positiveControl.2.2.1,Or.inr (Or.inr positiveControl.1)⟩
  · exact ⟨1,0,14,d1,.up,account,positiveControl.2.2.2.2.2.1,Or.inr (Or.inr positiveControl.2.2.2.1)⟩

/-- 反驳任一固定 J 的全称充分性，同时没有一个 J 可在同一反转点补出信号。 -/
theorem reversalCounterexample :
    canonicalTower? R dir base = some t ∧ ValidDecomp t = true ∧ IsCanonical t = true ∧
    confirmedCuts R dir base = rows ∧ ConfirmedDownUpAt 71 ∧
    (∀ J : StrengthJudge ℚ, ¬ SignalAt J 71) ∧
    (∀ (recipe : ForceRecipe) (mode : ForceCompareMode), ¬ SignalAt (divJudge recipe mode history) 71) :=
  ⟨actual,valid.1,valid.2,confirmations,realTurn,invisible,fun _ _ => invisible _⟩

theorem refutes (J : StrengthJudge ℚ) : ¬ (∀ p, ConfirmedDownUpAt p → SignalAt J p) :=
  fun purported => invisible J (purported 71 realTurn)

-- T 的旧表以全部有向完成块端点为前件；同一个左块已足以反驳它。
def TEndpoints (J : StrengthJudge ℚ) (endRaw : Nat) : Prop :=
  ∀ (m o : Nat) (d : Decomposition ℚ), dec m o = some d →
    ∀ c ∈ d.ledger.completed, (classifyTrend c = some .uptrend ∨ classifyTrend c = some .downtrend) →
    ∀ p, (coord m c.first = some p ∨ coord m c.stop = some p) →
      p ≠ 0 → p < endRaw → SignalAt J p

theorem refutesT (J : StrengthJudge ℚ) {endRaw : Nat} (h : 71 < endRaw) :
    ¬ TEndpoints J endRaw := by
  intro purported
  apply invisible J
  apply purported 1 0 d1 account a
  · rw [adjacent.1]; simp
  · apply Or.inr; decide +kernel
  · apply Or.inr; decide +kernel
  · decide
  · exact h

def trendText (x : Option TrendKind) : String :=
  match x with
  | some .uptrend => "up"
  | some .downtrend => "down"
  | some .consolidation => "range"
  | none => "unclassified"

-- 以下三组是实算读数；相应命题的内核证明在上方。
#eval (tape.length, base.items.length, history.extract 70 73, t.cuts)
#eval (book 1 0).map fun d => d.ledger.completed.map fun c =>
  (c.first,c.stop,trendText (classifyTrend c),c.centers.map centerData)
#eval (book 1 0).map fun d => ([6,8,14] : List Nat).map fun k =>
  (k,coord 1 k,thirdPoint d .down k,thirdPoint d .up k)

#print axioms tickRead
#print axioms strictTape
#print axioms computed
#print axioms actual
#print axioms confirmations
#print axioms certifiedBound
#print axioms locations
#print axioms higher
#print axioms adjacent
#print axioms priceRead
#print axioms positiveControl
#print axioms noSignal
#print axioms visibleElsewhere
#print axioms reversalCounterexample
#print axioms refutes
#print axioms refutesT
end Reversal
