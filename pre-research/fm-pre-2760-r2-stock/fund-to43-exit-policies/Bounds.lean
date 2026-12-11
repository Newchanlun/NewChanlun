import Policies
namespace Policies
open TO43 Chan.Exec Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal ChanLab.Signal
open ChanLab.Fin.FundPriceExit

/-- 第一类卖点必先有结束于该切点的已完成上涨趋势块；任意选力度函数都不能绕过。 -/
theorem first_requires_block {d : Decomposition Int} {j : StrengthJudge Int} {c : Nat}
    (h : isFirstSell d j c = true) :
    ∃ b ∈ d.ledger.completed, b.stop = c ∧ classifyTrend b = some .uptrend := by
  obtain ⟨_,ready⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨b,hb,yes⟩ := List.any_eq_true.mp ready
  exact ⟨b,hb,of_decide_eq_true (Bool.and_eq_true_iff.mp yes).1⟩

theorem second_requires_first {d : Decomposition Int} {j : StrengthJudge Int} {c : Nat}
    (h : isSecondSell d j c = true) : isFirstSell d j (c-2) = true := by
  by_contra hn
  have no : firstPoint d j .down (c-2) = false := by
    unfold isFirstSell at hn; simpa using hn
  simp [isSecondSell,secondStrength?,no] at h

theorem shift_up_blocks {d v : Decomposition Int} {o : Nat} (hv : shifted d o = some v) :
    v.ledger.completed.any (fun b => decide (classifyTrend b = some .uptrend)) =
    d.ledger.completed.any (fun b => decide (classifyTrend b = some .uptrend)) := by
  unfold shifted withOrigin? at hv
  split at hv
  · cases hv; rfl
  · contradiction

/-- 同一规范分解上，不只排除固定 origin=0，也不依赖 particular 力度配方。 -/
theorem no12_any_origin {d v : Decomposition Int} {o c : Nat} (hv : shifted d o = some v)
    (hn : d.ledger.completed.any (fun b => decide (classifyTrend b = some .uptrend)) = false)
    (j : StrengthJudge Int) : isFirstSell v j c = false ∧ isSecondSell v j c = false := by
  have hw := (shift_up_blocks hv).trans hn
  have not1 (k : Nat) : isFirstSell v j k = false := by
    cases h : isFirstSell v j k with
    | false => rfl
    | true =>
      obtain ⟨b,m,_,hi⟩ := first_requires_block h
      have yes : v.ledger.completed.any (fun b => decide (classifyTrend b = some .uptrend)) :=
        List.any_eq_true.mpr ⟨b,m,by simp [hi]⟩
      simp_all
  refine ⟨not1 c,?_⟩
  cases h : isSecondSell v j c with
  | false => rfl
  | true => have y := second_requires_first h; simp [not1] at y

theorem order_source {e : Entry} {a : Option Permit} {f : Row} {m : Match}
    (h : order e a f = some m) :
    ∃ q, a = some q ∧ q.owner = e.pos.name ∧ e.n < f.n ∧ allows q.rule f.bits ∧
      m = sale unitVenue e.pos.purchase.account 0 ⟨(f.bar.lo:ℚ),1⟩ := by
  cases a with
  | none => simp [order] at h
  | some p =>
    by_cases hg : p.owner = e.pos.name ∧ e.n < f.n ∧ allows p.rule f.bits
    · simp [order,hg,guard] at h
      exact ⟨p,rfl,hg.1,hg.2.1,hg.2.2,h.symm⟩
    · simp [order,hg,guard] at h

theorem single_share_match {e : Entry} {f : Row} {m : Match}
    (h : m = sale unitVenue e.pos.purchase.account 0 ⟨(f.bar.lo:ℚ),1⟩) (one : m.qty = 1) (holding : e.pos.purchase.account.shares = 1)
    (cost : e.pos.purchase.account.bought = e.pos.purchase.quote.px) :
    m.account.shares = 0 ∧
    (e.pos.purchase.account.bought - (m.account.received-e.pos.purchase.account.received)
      ≤ e.pos.purchase.quote.px - (e.sig.gg:ℚ) ↔ (e.sig.gg:ℚ) ≤ f.bar.lo) := by
  subst m
  constructor
  · change e.pos.purchase.account.shares - (sale _ _ _ _).qty = 0
    rw [one,holding]
  · change _ - (e.pos.purchase.account.received + ((sale _ _ _ _).qty:ℚ) * (f.bar.lo:ℚ) - _) ≤ _ ↔ _
    rw [one,cost]; simp only [Nat.cast_one, one_mul, add_sub_cancel_left]
    constructor <;> intro hineq <;> linarith

theorem refresh_base (e : Entry) (b : AltSeq Int) (memo : Option (C e)) :
    (refresh e b memo).base = b := by
  cases memo with
  | none => rfl
  | some k => by_cases eq : b.items = k.base.items <;> simp [refresh,eq]

theorem refresh_ok (e : Entry) (b : AltSeq Int) (memo : Option (C e)) :
    (refresh e b memo).bits = byBase e b :=
  (refresh e b memo).correct.trans (congrArg (byBase e) (refresh_base e b memo))

/-- 从任一块的真实起点继续在线推进等于读完整原始前缀。 -/
theorem chunk_step (e : Entry) (xs : H) (b : Bar Int) (memo : Option (C e)) :
    (refresh e (baseOf (Engine.step (Engine.run xs) b)) memo).bits =
      ((fromBars (xs ++ [b])).map (read e)).getD {} := by
  refine (refresh_ok e (baseOf (Engine.step (Engine.run xs) b)) memo).trans ?_
  have hs : Engine.run (xs++[b]) = Engine.step (Engine.run xs) b := by simp [Machine.run]
  exact (congrArg (fun s => byBase e (baseOf s)) hs.symm).trans (from_prefix e (xs++[b]))

end Policies
