import Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
namespace Reach
open Cross (Q rule)
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level ChanLab.Tower

/-- 父块的价域公式；不约束其余字段，更不由公式伪造父块。 -/
def band (k : Nat) : Nat → Q × Q
  | 0 => (4,8)
  | 1 => (3,17)
  | h+2 => if h < k then (price h-1,price h+5) else (price k-1,price k+1)

def Bands (xs : List (Seg Q)) (k t : Nat) :=
  xs.length = 2+k+t ∧ ∀ i (hi : i < xs.length),
    ((xs[i]'hi).range.lo,(xs[i]'hi).range.hi) = band k i

private theorem slope (k t : Nat) {xs : List (Seg Q)} (hk : 2 ≤ k) (h : Bands xs k t) :
    Separated xs (k+1) := by
  intro u hu hlen
  have a := congrArg Prod.snd (h.2 u (by omega))
  have c := congrArg Prod.fst (h.2 (u+2) hlen)
  rw [show (xs[u]'(by omega)).range.hi = _ from a, show (xs[u+2]'hlen).range.lo = _ from c]
  match u, hu with
  | 0, _ => norm_num [band,show 0 < k by omega,price]
  | 1, _ => norm_num [band,show 1 < k by omega,price]
  | j+2, hu =>
    have h1 : j < k := by omega
    by_cases b : j+2 < k
    · simp [band,h1,b,price]; linarith
    · have eq : k = j+2 := by omega
      subst k
      simp [band,price]; linarith

private theorem common_tail (k t : Nat) {xs : List (Seg Q)} (hk : 2 ≤ k) (h : Bands xs k t) :
    ∀ i, k+1 ≤ i → ∀ (hi : i < xs.length),
      (xs[i]'hi).range.lo ≤ price k ∧ price k ≤ (xs[i]'hi).range.hi := by
  intro i ge hi
  obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2,by omega⟩
  have a := h.2 (j+2) hi
  rw [show (xs[j+2]'hi).range.lo = _ from congrArg Prod.fst a,
      show (xs[j+2]'hi).range.hi = _ from congrArg Prod.snd a]
  by_cases b : j < k
  · have eq : k = j+1 := by omega
    subst k
    simp [band,price]; constructor <;> linarith
  · simp [band,b,price]

/-- 给定实际到达的父价域，非样本枚举：k 任意，首核第 k+1 个零基位置；
    t≤8 时恰在 t=8 发第一个上层块。 -/
theorem stair_confirmed {k t : Nat} {xs : List (Seg Q)} (hk : 2 ≤ k) (ht : t ≤ 8)
    (h : Bands xs k t) :
    confirmedRow rule 1 xs = if t=8 then [k+10] else [] := by
  have len := h.1
  have v := prefix_row 1 (slope k t hk h) (price k) (common_tail k t hk h) (by omega)
  rw [v]
  have eq : xs.length = k+1+9 ↔ t=8 := by omega
  simp only [eq,Nat.add_assoc]
end Reach
