import TO43.Experiment
namespace TO43
open Chan.Defs Chan.Defs.Order Chan.Defs.Level Chan.Defs.Signal

/-- 正式三点返回真时必有最近同级枢。抽取具名源不会令一个更早的真信号变成空。 -/
theorem recent_of_true (d : Decomposition Int) (up : Bool) (c : Nat)
    (h : (if up then isThirdBuy d c else isThirdSell d c) = true) :
    (d.recent d.origin c).isSome := by
  cases hz : d.recent d.origin c with
  | some z => rfl
  | none =>
    cases up <;> by_cases hc : c < 2 <;>
      simp [isThirdBuy,isThirdSell,thirdPoint,thirdGeometry,hz,hc] at h

theorem scans_all (d : Decomposition Int) (up : Bool) :
    (side? d up).isSome ↔ ∃ c ∈ List.range (d.steps.length+1),
      (if up then isThirdBuy d c else isThirdSell d c) = true := by
  let test := if up then isThirdBuy d else isThirdSell d
  have app (c : Nat) : test c = (if up then isThirdBuy d c else isThirdSell d c) := by cases up <;> rfl
  change (side? d up).isSome = true ↔ _
  unfold side?
  change ((List.range (d.steps.length+1)).find? test >>= _).isSome = true ↔ _
  cases hf : (List.range (d.steps.length+1)).find? test with
  | none =>
    constructor
    · simp
    · rintro ⟨c,hc,yes⟩
      have neg := List.find?_eq_none.mp hf c hc
      rw [app,yes] at neg
      contradiction
  | some c =>
    have ht := List.find?_some hf
    rw [app] at ht
    have hz := recent_of_true d up c ht
    cases h : d.recent d.origin c with
    | none => simp [h] at hz
    | some z =>
      constructor
      · intro _; exact ⟨c,List.mem_of_find?_eq_some hf,ht⟩
      · intro _; simp [h]

open ChanLab.Fin.FundPriceExit
/-- 原界对本固定执行器的全称版本；前件明列首触开价、全量可得、
原价单在该处实收，以及结构账确已卖清。 -/
def UniversalGG : Prop :=
  ∀ (xs : H) (v : Comparison) (loss : ℚ), compare xs (some structPermit) = some v →
    v.entry.sig.gg < v.entry.pos.purchase.quote.px →
    v.trigger.n < v.exit.n → v.trigger.bar.lo = v.entry.sig.gg →
    v.entry.pos.purchase.qty = 1 → v.trigger.quote.depth = 1 →
    v.price.sales.book.shares = 0 → v.price.sales.book.received = v.entry.sig.gg →
    structLoss v.entry v.exit = some loss →
    loss ≤ v.entry.pos.purchase.quote.px - (v.entry.sig.gg:ℚ)

/-- 单一反例足以否定该全称式；回放只负责给出这单输入的可观察事实。 -/
theorem refutes {xs : H} {v : Comparison} {loss : ℚ}
    (path : compare xs (some structPermit) = some v)
    (pg : (v.entry.sig.gg:ℚ) < v.entry.pos.purchase.quote.px)
    (early : v.trigger.n < v.exit.n) (openAt : v.trigger.bar.lo = v.entry.sig.gg)
    (qty : v.entry.pos.purchase.qty = 1) (depth : v.trigger.quote.depth = 1)
    (flat : v.price.sales.book.shares = 0) (cash : v.price.sales.book.received = v.entry.sig.gg)
    (closed : structLoss v.entry v.exit = some loss)
    (over : v.entry.pos.purchase.quote.px - (v.entry.sig.gg:ℚ) < loss) : ¬ UniversalGG :=
  fun h => (not_le_of_gt over) (h xs v loss path pg early openAt qty depth flat cash closed)

/-- 一个可判定的记录即足以实例化反例，不要求为每个市场逐一求反例。 -/
def breaksBound (xs : H) : Bool :=
  match compare xs (some structPermit) with
  | none => false
  | some v =>
    let p := v.entry.pos.purchase.quote.px
    let g : ℚ := v.entry.sig.gg
    match structLoss v.entry v.exit with
    | none => false
    | some loss => decide (g < p ∧ v.trigger.n < v.exit.n ∧ v.trigger.bar.lo = v.entry.sig.gg ∧
        v.entry.pos.purchase.qty = 1 ∧ v.trigger.quote.depth = 1 ∧
        v.price.sales.book.shares = 0 ∧ v.price.sales.book.received = g ∧ p-g < loss)

theorem breaksBound_refutes (xs : H) (h : breaksBound xs = true) : ¬ UniversalGG := by
  unfold breaksBound at h
  cases path : compare xs (some structPermit) with
  | none => simp [path] at h
  | some v =>
    cases closed : structLoss v.entry v.exit with
    | none => simp [path,closed] at h
    | some loss =>
      simp only [path,closed,decide_eq_true_eq] at h
      exact refutes path h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
        h.2.2.2.2.2.2.1 closed h.2.2.2.2.2.2.2

/-- 回放主断言成立，即可直接适用全称式否证；不用另跑行情或另选成交。 -/
theorem verified_refutes {xs : H} {v : Comparison}
    (path : compare xs (some structPermit) = some v) (pass : validCounter v = true) :
    ¬ UniversalGG := by
  simp only [validCounter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at pass
  apply refutes path (loss := v.entry.pos.purchase.quote.px - v.exit.trade.quote.px)
  all_goals first | rfl | grind only

end TO43
