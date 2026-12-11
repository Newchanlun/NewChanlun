module

public import ChanLab.Proved.Fin.Portfolio.NamedOption

/-! # 从旧期权仓逐腿调仓
每张合约对应 100 股。批内报价固定、无息无费；同账多一张 450 看涨即可担保一张
900 空头，平仓立即解押。四侧成交均取自外部，其他账户的现金和持仓不能作担保。 -/

namespace ChanLab.Fin.DynamicNamedOption
@[expose] public section

open ChanLab.Fin.FiniteCallMarket ChanLab.Fin.CallReplication ChanLab.Fin.NamedOption
noncomputable section
set_option maxRecDepth 10000
attribute [local irreducible] lowPx highPx spot

/-- 实有现金、低执行价多头张数和高执行价空头张数；空头按正数记。 -/
structure Inv where
  cash : ℝ
  (low short : ℤ)

def rep (b : ℝ) (k : ℕ) : Inv := ⟨b, 2*(k:ℤ), k⟩
def book (a : Inv) := optionBook a.cash a.low (-a.short)
def Safe (a : Inv) := 0 ≤ a.cash ∧ 0 ≤ a.short ∧ a.short ≤ a.low

inductive Side4 | buyLow | sellLow | writeHigh | closeHigh deriving DecidableEq, Repr
abbrev Tape := Side4 → ℕ
def add (f : Tape) (s : Side4) (n : ℕ) : Tape := fun j => f j + if j=s then n else 0
open Side4

def after (t : Pre) (a : Inv) (f : Tape) : Inv :=
  ⟨a.cash + 100*((f sellLow:ℝ)-f buyLow)*lowPx t + 100*((f writeHigh:ℝ)-f closeHigh)*highPx t,
    a.low + (f buyLow:ℤ) - f sellLow, a.short + (f writeHigh:ℤ) - f closeHigh⟩

inductive Filled (t : Pre) (a : Inv) : Tape → Prop
| start : Safe a → Filled t a (fun _ => 0)
| trade {f : Tape} (s : Side4) (n : ℕ) : Filled t a f →
    Safe (after t a (add f s n)) → Filled t a (add f s n)

theorem finalSafe {t : Pre} {a : Inv} {f : Tape} (h : Filled t a f) : Safe (after t a f) := by
  cases h with
  | start hs => simpa [after] using hs
  | trade _ _ _ hs => exact hs

def need (j k : ℕ) : Tape
| buyLow => 2*(k-j) | sellLow => 2*(j-k) | writeHigh => k-j | closeHigh => j-k

def funds (t : Pre) (b : ℝ) (j k : ℕ) := b + 100*((j:ℝ)-k)*spot t

theorem parityCash (t : Pre) (b : ℝ) (j k : ℕ) (f : Tape)
    (l : (after t (rep b j) f).low = 2*(k:ℤ))
    (h : (after t (rep b j) f).short = k) :
    (after t (rep b j) f).cash = funds t b j k := by
  simp only [after,rep] at l h
  have ll : 2*(j:ℝ)+(f buyLow)-(f sellLow) = 2*(k:ℝ) := by exact_mod_cast l
  have hh : (j:ℝ)+(f writeHigh)-(f closeHigh) = k := by exact_mod_cast h
  have el : (f sellLow:ℝ)-f buyLow = 2*((j:ℝ)-k) := by linarith only [ll]
  have eh : (f writeHigh:ℝ)-f closeHigh = -((j:ℝ)-k) := by linarith only [hh]
  simp only [after,rep,funds,el,eh,← (prices t).2.2.2.2]
  ring

theorem lowerBounds {t : Pre} {b : ℝ} {j k : ℕ} {f : Tape} (e : after t (rep b j) f = rep (funds t b j k) k) :
    ∀ s, need j k s ≤ f s := by
  have l := congrArg Inv.low e; have h := congrArg Inv.short e
  simp only [after,rep] at l h
  intro s; cases s <;> simp [need] <;> omega

/-- 三笔证充分性；可行性判定不限制任意可合法周转的其他历史。
    加：买低、担保卖高、再买低。减：先卖自由低、买平高解押、再卖低。 -/
theorem build (t : Pre) (b : ℝ) (j k : ℕ) (old : 0 ≤ b) (hb : 0 ≤ funds t b j k) :
    Filled t (rep b j) (need j k) ∧ after t (rep b j) (need j k) = rep (funds t b j k) k := by
  let f0 : Tape := fun _ => 0
  have start : Filled t (rep b j) f0 := .start ⟨old,by simp [rep],by simp [rep]; omega⟩
  obtain ⟨hh,hs,hl,ls,eq⟩ := prices t
  have lh : highPx t ≤ lowPx t := by linarith
  by_cases up : j ≤ k
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le up
    have h1 := mul_le_mul_of_nonneg_left ls (show 0 ≤ 100*(d:ℝ) by positivity)
    have h2 := mul_nonneg (show 0 ≤ 100*(d:ℝ) by positivity) hh.le
    have h3 := congrArg ((100*(d:ℝ))*·) eq
    simp only [funds,Nat.cast_add] at hb
    let f1 := add f0 buyLow d
    let f2 := add f1 writeHigh d
    have u1 : Filled t (rep b j) f1 := by
      apply Filled.trade _ _ start
      simp [Safe,after,rep,add,f0]; constructor <;> linarith only [h1,hb]
    have u2 : Filled t (rep b j) f2 := by
      apply Filled.trade _ _ u1
      simp [Safe,after,rep,add,f0,f1]; constructor <;> first | linarith only [h1,hb,h2] | omega
    have he : add f2 buyLow d = need j (j+d) := by
      funext s; cases s <;> simp [add,f0,f1,f2,need]; omega
    have u3 : Filled t (rep b j) (add f2 buyLow d) := by
      apply Filled.trade _ _ u2
      simp [Safe,after,rep,add,f0,f1,f2]; constructor <;> first | linarith only [h3,hb] | omega
    refine ⟨he ▸ u3,?_⟩
    simp [after,rep,need,funds]; (repeat' constructor) <;> linarith only [h3]
  · have down : k ≤ j := by omega
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le down
    have h1 := mul_nonneg (show 0 ≤ 100*(d:ℝ) by positivity) hl
    have h2 := mul_le_mul_of_nonneg_left lh (show 0 ≤ 100*(d:ℝ) by positivity)
    have h3 := congrArg ((100*(d:ℝ))*·) eq
    let f1 := add f0 sellLow d
    let f2 := add f1 Side4.closeHigh d
    have d1 : Filled t (rep b (k+d)) f1 := by
      apply Filled.trade _ _ start
      simp [Safe,after,rep,add,f0]; constructor <;> first | linarith only [h1,old] | omega
    have d2 : Filled t (rep b (k+d)) f2 := by
      apply Filled.trade _ _ d1
      simp [Safe,after,rep,add,f0,f1]; constructor <;> linarith only [h2,old]
    have he : add f2 sellLow d = need (k+d) k := by
      funext s; cases s <;> simp [add,f0,f1,f2,need]; omega
    have d3 : Filled t (rep b (k+d)) (add f2 sellLow d) := by
      apply Filled.trade _ _ d2
      simp [Safe,after,rep,add,f0,f1,f2]; constructor <;> linarith only [h1,h2,old]
    refine ⟨he ▸ d3,?_⟩
    simp [after,rep,need,funds]; (repeat' constructor) <;> linarith only [h3]

/-- 实际逐腿的现金差正好抵销在本拍取得的期权市值。成立于任意中间毛量。 -/
theorem tradeCapital (t : Pre) (a : Inv) (f : Tape) :
    marked (book (after t a f)) t.castSucc none = marked (book a) t.castSucc none := by
  simp only [book,after,marked,optionBook,ChanLab.Fin.CallReplication.quote,qty,lowPx,highPx,
    Int.cast_sub,Int.cast_add,Int.cast_natCast,zero_mul,add_zero]
  ring

end
end
end ChanLab.Fin.DynamicNamedOption
