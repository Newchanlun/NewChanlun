module
public import TechResult

@[expose] public section
namespace Technical.Realized
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Level Chan.Defs.Signal
open ChanLab.Signal ChanLab.Tower
/-- 只从给定底座重新取规范塔及认证账；调用方无传入切点表或塔的参数。 -/
def cutAt (b : AltSeq ℚ) (m k : Nat) : Option Nat :=
  (canonicalTower? rule coarseDir b).bind fun t => t.stages?.bind fun (ls,top) =>
    (if m == ls.length then some (top,[0]) else ls[m]?).bind (fun x => x.1.raw[k]?)
abbrev book (b : AltSeq ℚ) (m o : Nat) := decompAtDepth? centerPolicy rule coarseDir m o b
def hasSignal (b : AltSeq ℚ) (J : StrengthJudge ℚ) (p : Nat) : Prop :=
  ∃ (m o k : Nat) (d : Decomposition ℚ) (s : Dir), book b m o = some d ∧ cutAt b m k = some p ∧
    (firstPoint d J s k = true ∨ (secondStrength? d J s k).isSome = true ∨ thirdPoint d s k = true)
def turnAt (b : AltSeq ℚ) (p : Nat) : Prop :=
  ∃ (m o : Nat) (d : Decomposition ℚ), book b m o = some d ∧
    ∃ q ∈ d.ledger.completed.zip d.ledger.completed.tail,
      classifyTrend q.1 = some .downtrend ∧ classifyTrend q.2 = some .uptrend ∧
      q.1.stop = q.2.first ∧
      q.1.stop ∈ confirmedRow rule m d.steps ∧ q.2.stop ∈ confirmedRow rule m d.steps ∧
      cutAt b m q.1.stop = some p ∧ cutAt b m q.2.first = some p ∧
      ∃ e, cutAt b m q.2.stop = some e ∧ 0 < p ∧ p < e
theorem certCut (m k : Nat) : cutAt base m k = rawCut? m k := by
  have h : canonicalTower? rule coarseDir base = some tower := canonical_tower.1
  simp only [cutAt,h,Option.bind_some,rawCut?]
theorem ofOutput {b : AltSeq ℚ} (h : b = base) (J : StrengthJudge ℚ) :
    turnAt b 71 ∧ ¬ hasSignal b J 71 ∧ hasSignal b J 52 ∧ hasSignal b J 123 := by
  subst b
  simpa only [turnAt,hasSignal,certCut,ConfirmedDownUpAt,SignalAt,book,decomposition?] using reversalCounterexample J
/-- 段证书必须逐字段等于从原 K 实际解析的已终止前缀。 -/
theorem parsedIf (h : closed quotes = base) (J : StrengthJudge ℚ) :
    turnAt (closed quotes) 71 ∧ ¬ hasSignal (closed quotes) J 71 ∧
      hasSignal (closed quotes) J 52 ∧ hasSignal (closed quotes) J 123 := ofOutput h J
/-- 任一输入的真实已终止段与证书逐字段相等才返回证明对象；不接受手填段。 -/
def certificate (q : List ℚ) : Option (PLift (∀ J : StrengthJudge ℚ,
    turnAt (closed q) 71 ∧ ¬ hasSignal (closed q) J 71 ∧
      hasSignal (closed q) J 52 ∧ hasSignal (closed q) J 123)) :=
  if h : closed q = base then some ⟨fun J => ofOutput h J⟩ else none
end Technical.Realized
