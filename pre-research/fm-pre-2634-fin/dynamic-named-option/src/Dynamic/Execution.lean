import ChanLab.Proved.Fin.Portfolio.NamedOption
import Mathlib.Tactic

/-! 一次调仓只接上拍留下的现金和未平两腿。覆盖式逐腿成交，可平旧仓；无股票字段。 -/
namespace Dynamic
open ChanLab.Fin.FiniteCallMarket ChanLab.Fin.CallReplication ChanLab.Fin.NamedOption
noncomputable section
set_option maxRecDepth 10000
attribute [local irreducible] lowPx highPx spot

structure Inv where
  cash : ℝ
  (low short : ℤ)

def rep (b : ℝ) (k : ℕ) : Inv := ⟨b, 2*(k:ℤ), k⟩
def book (a : Inv) := optionBook a.cash a.low (-a.short)
def Safe (a : Inv) := 0 ≤ a.cash ∧ 0 ≤ a.short ∧ a.short ≤ a.low

inductive Side4 | lb | lw | hw | hb deriving DecidableEq, Repr
-- lb: 买低；lw: 卖低；hw: 卖开高；hb: 买平高。每张按 100 股计。
abbrev Tape := Side4 → ℕ
def add (f : Tape) (s : Side4) (n : ℕ) : Tape := fun j => f j + if j=s then n else 0
open Side4

def after (t : Pre) (a : Inv) (f : Tape) : Inv :=
  ⟨a.cash + 100*((f lw:ℝ)-f lb)*lowPx t + 100*((f hw:ℝ)-f hb)*highPx t,
    a.low + (f lb:ℤ) - f lw, a.short + (f hw:ℤ) - f hb⟩

inductive Filled (t : Pre) (a : Inv) : Tape → Prop
| start : Safe a → Filled t a (fun _ => 0)
| trade {f} (s : Side4) (n : ℕ) : Filled t a f →
    Safe (after t a (add f s n)) → Filled t a (add f s n)

theorem finalSafe {t a f} (h : Filled t a f) : Safe (after t a f) := by
  cases h with
  | start hs => simpa [after] using hs
  | trade _ _ _ hs => exact hs

def need (j k : ℕ) : Tape
| lb => 2*(k-j) | lw => 2*(j-k) | hw => k-j | hb => j-k

def funds (t : Pre) (b : ℝ) (j k : ℕ) := b + 100*((j:ℝ)-k)*spot t

theorem parityCash (t : Pre) (b : ℝ) (j k : ℕ) (f : Tape)
    (l : (after t (rep b j) f).low = 2*(k:ℤ))
    (h : (after t (rep b j) f).short = k) :
    (after t (rep b j) f).cash = funds t b j k := by
  simp only [after,rep] at l h
  have ll : 2*(j:ℝ)+(f lb)-(f lw) = 2*(k:ℝ) := by exact_mod_cast l
  have hh : (j:ℝ)+(f hw)-(f hb) = k := by exact_mod_cast h
  have el : (f lw:ℝ)-f lb = 2*((j:ℝ)-k) := by linarith only [ll]
  have eh : (f hw:ℝ)-f hb = -((j:ℝ)-k) := by linarith only [hh]
  simp only [after,rep,funds,el,eh,← (prices t).2.2.2.2]
  ring

theorem lowerBounds {t b j k f} (e : after t (rep b j) f = rep (funds t b j k) k) :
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
    let f1 := add f0 lb d
    let f2 := add f1 hw d
    have u1 : Filled t (rep b j) f1 := by
      apply Filled.trade _ _ start
      simp [Safe,after,rep,add,f0]; constructor <;> linarith only [h1,hb]
    have u2 : Filled t (rep b j) f2 := by
      apply Filled.trade _ _ u1
      simp [Safe,after,rep,add,f0,f1]; constructor <;> first | linarith only [h1,hb,h2] | omega
    have he : add f2 lb d = need j (j+d) := by
      funext s; cases s <;> simp [add,f0,f1,f2,need]; omega
    have u3 : Filled t (rep b j) (add f2 lb d) := by
      apply Filled.trade _ _ u2
      simp [Safe,after,rep,add,f0,f1,f2]; constructor <;> first | linarith only [h3,hb] | omega
    refine ⟨he ▸ u3,?_⟩
    simp [after,rep,need,funds]; (repeat' constructor) <;> linarith only [h3]
  · have down : k ≤ j := by omega
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le down
    have h1 := mul_nonneg (show 0 ≤ 100*(d:ℝ) by positivity) hl
    have h2 := mul_le_mul_of_nonneg_left lh (show 0 ≤ 100*(d:ℝ) by positivity)
    have h3 := congrArg ((100*(d:ℝ))*·) eq
    let f1 := add f0 lw d
    let f2 := add f1 Side4.hb d -- 用 Side4.hb，非现金假设
    have d1 : Filled t (rep b (k+d)) f1 := by
      apply Filled.trade _ _ start
      simp [Safe,after,rep,add,f0]; constructor <;> first | linarith only [h1,old] | omega
    have d2 : Filled t (rep b (k+d)) f2 := by
      apply Filled.trade _ _ d1
      simp [Safe,after,rep,add,f0,f1]; constructor <;> linarith only [h2,old]
    have he : add f2 lw d = need (k+d) k := by
      funext s; cases s <;> simp [add,f0,f1,f2,need]; omega
    have d3 : Filled t (rep b (k+d)) (add f2 lw d) := by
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
end Dynamic
