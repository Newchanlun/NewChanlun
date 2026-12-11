module

public import ChanLab.Proved.Fin.Portfolio.NamedOption.Market

/-! 分重记账的一次建仓。外部供量和报价在批内固定；成交只动本账现金、现股和已买看涨，卖开回款可立即再用。 -/

namespace ChanLab.Fin.NamedOption
@[expose] public section

set_option maxRecDepth 10000
open ChanLab.Fin.FiniteCallMarket ChanLab.Fin.CallReplication

structure Account where
  cash : ℝ
  shares : Nat

/-- 三列的方向和单位固定：卖原股（股）、买 450 看涨（张）、卖开 900 看涨（张）。
    在 Fill 中为累计实成量，在 Within 的右侧为各列可用上限。 -/
structure Flow where
  sold : Nat
  low : Nat
  high : Nat
  deriving DecidableEq, Repr

def zero : Flow := ⟨0,0,0⟩
/-- 整百股的完整替代目标；非整百股时整除取整，故调用方须另验整百条件。 -/
def order (q : Nat) : Flow := ⟨q,2*(q/100),q/100⟩
def Within (f d : Flow) := f.sold ≤ d.sold ∧ f.low ≤ d.low ∧ f.high ≤ d.high

/-- covered 允许买低、担保卖高、再买低；prepay 要求在首次卖开前买齐。 -/
inductive Rule | covered | prepay deriving DecidableEq, Repr

noncomputable section
attribute [local irreducible] lowPx highPx spot
def balance (t : Pre) (a : Account) (f : Flow) : ℝ :=
  a.cash + f.sold*spot t - 100*f.low*lowPx t + 100*f.high*highPx t

/-- 报价不变的一次建仓；每个构造子是一笔已按报价完整成交的外腿。
    股来自该账，卖开以同账已买的低执行价看涨质押；卖开权利金即时入账。 -/
inductive Fill (r : Rule) (t : Pre) (a : Account) : Flow → Prop
  | start (cash : 0 ≤ a.cash) : Fill r t a zero
  | sell {s l h} (q : Nat) : Fill r t a ⟨s,l,h⟩ → s+q ≤ a.shares → Fill r t a ⟨s+q,l,h⟩
  | buy {s l h} (q : Nat) : Fill r t a ⟨s,l,h⟩ →
      (r = .prepay → q ≠ 0 → h=0) → 0 ≤ balance t a ⟨s,l+q,h⟩ → Fill r t a ⟨s,l+q,h⟩
  | write {s l h} (q : Nat) : Fill r t a ⟨s,l,h⟩ → h+q ≤ l → Fill r t a ⟨s,l,h+q⟩

theorem valid {r t a f} (h : Fill r t a f) :
    f.sold ≤ a.shares ∧ f.high ≤ f.low ∧ 0 ≤ balance t a f := by
  obtain ⟨hh,hl,_,_,_⟩ := prices t
  induction h with
  | start hc => simpa [balance,zero] using hc
  | sell q _ hs ih =>
    refine ⟨hs,ih.2.1,?_⟩
    have hm := mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (le_trans hh.le hl)
    simp only [balance,Nat.cast_add] at *; linarith only [hm,ih.2.2]
  | buy q _ _ hp ih => exact ⟨ih.1,by dsimp at *; omega,hp⟩
  | write q _ hc ih =>
    refine ⟨ih.1,hc,?_⟩
    have hm := mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) hh.le
    simp only [balance,Nat.cast_add] at *; linarith only [hm,ih.2.2]

/-- 任意“先买完再卖开”的实成史都没有用到卖开回款购买低执行价腿。 -/
theorem prepaid {t a f} (h : Fill .prepay t a f) :
    100*f.low*lowPx t ≤ a.cash + f.sold*spot t := by
  have hp := prices t
  induction h with
  | start hc => simpa [zero] using hc
  | sell q _ _ ih =>
    have hm := mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (le_trans hp.1.le hp.2.1)
    simp only [Nat.cast_add] at *; linarith only [ih,hm]
  | buy q _ hr hpay ih =>
    by_cases hq : q = 0
    · simpa [hq] using ih
    · have hh := hr rfl hq
      simp [balance,hh] at hpay
      simpa only [Nat.cast_add] using hpay
  | write _ _ _ ih => exact ih

/-- 条件中的 k 是整张数，不是名义分数；即使逐腿支付也造得出实成史。 -/
theorem makeFills (r : Rule) (t : Pre) (a : Account) (k : Nat)
    (hq : a.shares = 100*k) (hb : 0 ≤ a.cash)
    (hp : r = .prepay → 100*(k:ℝ)*highPx t ≤ a.cash) :
    Fill r t a ⟨a.shares,2*k,k⟩ := by
  have sold : Fill r t a ⟨a.shares,0,0⟩ := by
    simpa using (Fill.sell (r:=r) (t:=t) (s:=0) a.shares (.start hb) (by simp))
  have he := (prices t).2.2.2.2
  have hkl := mul_le_mul_of_nonneg_left (prices t).2.2.2.1 (show 0 ≤ 100*(k:ℝ) by positivity)
  have hx := congrArg ((100*(k:ℝ))*·) he
  cases r with
  | covered =>
    have first : Fill .covered t a ⟨a.shares,k,0⟩ := by
      simpa using (Fill.buy (l:=0) k sold (by simp) (by simp [balance,hq]; linarith only [hb,hkl]))
    have mid : Fill .covered t a ⟨a.shares,k,k⟩ := by
      simpa using (Fill.write (h:=0) k first (by simp))
    have last := Fill.buy k mid (by simp) (by simp [balance,hq]; linarith)
    simpa [two_mul] using last
  | prepay =>
    have hh := hp rfl
    have first : Fill .prepay t a ⟨a.shares,2*k,0⟩ := by
      simpa using (Fill.buy (l:=0) (2*k) sold (by simp) (by simp [balance,hq]; linarith only [hh,hx]))
    simpa using (Fill.write (h:=0) k first (by omega))

def endBook (t : Pre) (a : Account) (f : Flow) : Book :=
  {optionBook (balance t a f) f.low (-(f.high:ℝ)) with shares := (a.shares-f.sold:Nat)}

/-- 每一笔合法成交后的实账在成交节点保持同一本旧账资本。 -/
theorem sameCapital {r t a f} (h : Fill r t a f) :
    marked (endBook t a f) t.castSucc none = marked (shareBook a.cash a.shares) t.castSucc none := by
  simp only [endBook,marked,optionBook,shareBook,quote,qty,add_zero,Nat.cast_sub (valid h).1,
    balance,lowPx,highPx,spot]
  ring

/-- 完全替代还要求原股确已清空，不接受把剩余股票写进“期权”财富。 -/
def Replaces (t : Pre) (a : Account) (f : Flow) := f.sold = a.shares ∧
    Tracks t (endBook t a f) (shareBook a.cash a.shares)

theorem exactFlow (t : Pre) (a : Account) (f : Flow) :
    Replaces t a f ↔ f.sold = a.shares ∧ a.shares = 100*f.high ∧ f.low = 2*f.high := by
  have flat (hs : f.sold = a.shares) :
      endBook t a f = optionBook (balance t a f) f.low (-(f.high:ℝ)) := by
    simp [endBook,optionBook,hs]
  constructor
  · rintro ⟨hs,track⟩
    rw [flat hs,identify] at track
    obtain ⟨_,hl,hh⟩ := track
    have eqr : (a.shares:ℝ) = 100*(f.high:ℝ) := by linarith
    have eql : (f.low:ℝ) = 2*(f.high:ℝ) := by linarith
    exact ⟨hs,by exact_mod_cast eqr,by exact_mod_cast eql⟩
  · rintro ⟨hs,hq,hl⟩
    have he := congrArg ((100*(f.high:ℝ))*·) ((prices t).2.2.2.2)
    refine ⟨hs,?_⟩
    rw [flat hs,identify]
    simp only [balance,Nat.cast_mul,Nat.cast_ofNat,hs,hq,hl]
    exact ⟨by linarith,by ring,by ring⟩
end
end
end ChanLab.Fin.NamedOption
