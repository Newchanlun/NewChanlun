import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic
open scoped BigOperators
namespace R2.Xsec
variable {I T : Type*} (names : Finset I) (ticks : Finset T) (ht : ticks.Nonempty)
variable (w : I → ℚ) (x : I → T → ℚ)
def basket (t : T) := ∑ i ∈ names, w i * x i t
def high (X : T → ℚ) := ticks.sup' ht X
def low (X : T → ℚ) := ticks.inf' ht X
theorem high_le (hw : ∀ i ∈ names, 0 ≤ w i) :
 high ticks ht (basket names w x) ≤ ∑ i ∈ names, w i * high ticks ht (x i) := by
  apply Finset.sup'_le
  intro t hm
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ticks.le_sup' (x i) hm) (hw i hi)
theorem high_iff (hw : ∀ i ∈ names, 0 < w i) :
 high ticks ht (basket names w x) = (∑ i ∈ names, w i * high ticks ht (x i)) ↔
 ∃ t ∈ ticks, ∀ i ∈ names, x i t = high ticks ht (x i) := by
  constructor
  · intro eq
    obtain ⟨t,hm,atMax⟩ := ticks.exists_mem_eq_sup' ht (basket names w x)
    refine ⟨t, hm, ?_⟩
    intro i hi
    by_contra he
    have h := Finset.sum_lt_sum (s:=names)
      (fun j hj => mul_le_mul_of_nonneg_left (ticks.le_sup' (x j) hm) (hw j hj).le)
      ⟨i,hi,mul_lt_mul_of_pos_left (lt_of_le_of_ne (ticks.le_sup' (x i) hm) he) (hw i hi)⟩
    change basket names w x t < ∑ j ∈ names, w j * high ticks ht (x j) at h
    exact h.ne (atMax.symm.trans eq)
  · rintro ⟨t,hm,hj⟩
    apply le_antisymm (high_le names ticks ht w x fun i hi => (hw i hi).le)
    calc
      _ = basket names w x t := Finset.sum_congr rfl fun i hi => congrArg (w i * ·) (hj i hi).symm
      _ ≤ _ := ticks.le_sup' _ hm
theorem low_iff (hw : ∀ i ∈ names, 0 < w i) :
 low ticks ht (basket names w x) = (∑ i ∈ names, w i * low ticks ht (x i)) ↔
 ∃ t ∈ ticks, ∀ i ∈ names, x i t = low ticks ht (x i) := by
  constructor
  · intro eq
    obtain ⟨t,hm,atMin⟩ := ticks.exists_mem_eq_inf' ht (basket names w x)
    refine ⟨t, hm, ?_⟩
    intro i hi
    by_contra he
    have h := Finset.sum_lt_sum (s:=names)
      (fun j hj => mul_le_mul_of_nonneg_left (ticks.inf'_le (x j) hm) (hw j hj).le)
      ⟨i,hi,mul_lt_mul_of_pos_left (lt_of_le_of_ne (ticks.inf'_le (x i) hm) (Ne.symm he)) (hw i hi)⟩
    change (∑ j ∈ names, w j * low ticks ht (x j)) < basket names w x t at h
    exact h.ne (eq.symm.trans atMin)
  · rintro ⟨t,hm,hj⟩
    apply le_antisymm
    · calc
        _ ≤ basket names w x t := ticks.inf'_le _ hm
        _ = _ := Finset.sum_congr rfl fun i hi => congrArg (w i * ·) (hj i hi)
    · apply Finset.le_inf'
      intro u hu
      exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (ticks.inf'_le (x i) hu) (hw i hi).le
def a : Fin 4 → ℚ := ![2,5,1,3]
def b : Fin 4 → ℚ := ![3,7,1,4]
def c : Fin 4 → ℚ := ![3,1,7,4]
def bar (x : Fin 4 → ℚ) := (x 0, high Finset.univ Finset.univ_nonempty x,
 low Finset.univ Finset.univ_nonempty x,x 3)
theorem hiddenTiming :
 bar b = bar c ∧ bar (a+b) = (5,12,2,7) ∧ bar (a+c) = (5,8,5,7) := by decide +kernel
abbrev OHLC := ℚ × ℚ × ℚ × ℚ
theorem noBarCombiner : ¬∃ (f : OHLC → OHLC → OHLC), ∀ u v : Fin 4 → ℚ, f (bar u) (bar v) = bar (u+v) := by
  rintro ⟨f,h⟩
  have eqs := (h a b).symm.trans ((congrArg (f (bar a)) hiddenTiming.1).trans (h a c))
  rw [hiddenTiming.2.1,hiddenTiming.2.2] at eqs
  norm_num at eqs
#print axioms high_iff
#print axioms low_iff
#print axioms noBarCombiner
end R2.Xsec
