import ChanExplore.B17Market
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ChanExplore.B17
open Chan.Defs Chan.Defs.Alt Chan.Defs.Limits Chan.Defs.Order Chan.Defs.Signal
open Chan.Defs.Level Chan.Defs.Dynamics Chan.Hypotheses

/-- 时刻八完成观察，价格为八。此后偶数时刻为七，奇数时刻为 low。 -/
def price (low : ℚ) (t : ℕ) : ℚ :=
  if t ≤ 8 then obs[t]?.getD 1 else if t % 2 = 0 then 7 else low

def inward (p : ℚ) : ℚ := if p < 3 then 12 else if 5 < p then -12 else 0
def wrong (p : ℚ) : ℚ := if p = 6 then 2 else if p = 7 then -2 else inward p
def market (low : ℚ) (field : ℚ → ℚ) : DynamicsInputs :=
  ⟨rule, reader, 0, price low, 8, .up, anchor, field, 14, 1, 1, 13⟩
abbrev noBudget := market 6 inward
abbrev noPull := market 6 wrong
abbrev jumping := market 1 inward

theorem signal_and_registration (low : ℚ) (r : ℚ → ℚ) :
    Now (market low r) signal ∧ Registered (market low r) := by
  have h : H (market low r) = obs := by
    change prefixOf (price low) 9 = obs
    simp [prefixOf, price, obs]
  constructor
  · refine ⟨rfl, ?_⟩
    change DivOnline rule analyse 0 3 (H (market low r)) .up spec .strict = true
    rw [h]
    decide +kernel
  · refine ⟨newZ, ?_, rfl⟩
    change (reader 0 (H (market low r))).val.recent 0 (reader 0 (H (market low r))).val.steps.length = some newZ
    rw [h]
    decide +kernel

theorem market_live (low : ℚ) (r : ℚ → ℚ) (hlt : low < 7) : Live (market low r) := by
  intro since side
  let j := 2 * (since / 2) + 10
  let t := j+3
  have hj : 10 ≤ j := by dsimp [j]; omega
  have hj0 : j % 2 = 0 := by dsimp [j]; omega
  have htime : t ≤ since+13 := by dsimp [t,j]; omega
  have hj1 : (j+1) % 2 ≠ 0 := by omega
  have hj2 : (j+2) % 2 = 0 := by omega
  have p₀ : price low j = 7 := by simp [price,show ¬ j ≤ 8 by omega,hj0]
  have p₁ : price low (j+1) = low := by simp [price,show ¬ j+1 ≤ 8 by omega,hj1]
  have p₂ : price low (j+2) = 7 := by simp [price,show ¬ j+2 ≤ 8 by omega,hj2]
  let h := prefixOf (price low) (t+1)
  have mem (i : ℕ) (h₀ : 7 ≤ i) (h₁ : i+2 ≤ t) :
      edge i (price low i) (price low (i+1)) ∈ (reader 0 h).val.steps := by
    have len : h.length = t+1 := List.length_ofFn
    have hm := mem_observed h i h₀ (by omega)
    have get (k : ℕ) (hk : k < t+1) : h[k]?.getD 0 = price low k := by
      rw [List.getElem?_eq_getElem (show k < h.length by omega),Option.getD_some]
      exact List.getElem_ofFn _
    simpa only [raw,get i (by omega),get (i+1) (by omega)] using hm
  cases side with
  | up =>
    refine ⟨t, htime, edge (j+1) (price low (j+1)) (price low (j+2)), mem _ (by omega) (by dsimp [t]; omega),
      ?_, Nat.le_of_lt (Nat.lt_succ_self _), ?_, ?_⟩
    · change since ≤ j+1; dsimp [j]; omega
    · simp [edge,p₁,p₂,hlt.le]
    · change price low (j+1) < price low (j+2); simpa only [p₁,p₂] using hlt
  | down =>
    refine ⟨t, htime, edge j (price low j) (price low (j+1)), mem _ (by omega) (by dsimp [t]; omega),
      ?_, ?_, ?_, ?_⟩
    · change since ≤ j; dsimp [j]; omega
    · change j+1 ≤ j+3; omega
    · simp [edge,p₀,p₁,not_le.mpr hlt]
    · change price low (j+1) < price low j; simpa only [p₀,p₁] using hlt

theorem market_inertia (low : ℚ) (r : ℚ → ℚ) (h₁ : 1 ≤ low) (h₇ : low ≤ 7) :
    Inertia (market low r) := by
  have bounds (t : ℕ) : 1 ≤ price low t ∧ price low t ≤ 8 := by
    by_cases ht : t ≤ 8
    · interval_cases t <;> norm_num [price,obs]
    · simp only [price,ite_eq_right ht]; split <;> first | decide | exact ⟨h₁,h₇.trans (by decide)⟩
  refine ⟨by exact (by decide : (0 : ℚ) ≤ 14), ?_⟩
  intro t
  change |(price low (t+2)-price low (t+1)) - (price low (t+1)-price low t)| ≤ 14
  rw [abs_le]
  obtain ⟨a,b⟩ := bounds t
  obtain ⟨d,e⟩ := bounds (t+1)
  obtain ⟨f,g⟩ := bounds (t+2)
  constructor <;> linarith

theorem inward_pull (low : ℚ) : Pull (market low inward) := by
  refine ⟨by exact (by decide : (0 : ℚ) < 1), ?_⟩
  intro p
  change (p < 3 → 1 ≤ inward p) ∧ (5 < p → inward p ≤ -1)
  constructor
  · intro h; simp [inward,h]
  · intro h; simp [inward,h,show ¬ p < 3 by linarith]

/-- 起点八比随后高点七高一，第一笔残差因此多一。匹配的场恰好用完正预算一。 -/
theorem period_residual (low : ℚ) (r : ℚ → ℚ) (i : ℕ) :
    (market low r).residual (8+i) =
      (if i % 2 = 0 then 2*(7-low) - r low else 2*(low-7) - r 7) +
      (if i = 0 then 1 else 0) := by
  change (price low (8+i+2) - price low (8+i+1)) -
    (price low (8+i+1) - price low (8+i)) - r (price low (8+i+1)) = _
  by_cases hz : i = 0
  · subst i; norm_num [price,obs]; ring
  rw [ite_eq_right hz,add_zero]
  by_cases h : i % 2 = 0
  · simp [price,show ¬ 8+i+2 ≤ 8 by omega,show ¬ 8+i+1 ≤ 8 by omega,show ¬ 8+i ≤ 8 by omega,
      show (8+i+2)%2=0 by omega,show (8+i+1)%2≠0 by omega,show (8+i)%2=0 by omega,h]; ring
  · simp [price,show ¬ 8+i+2 ≤ 8 by omega,show ¬ 8+i+1 ≤ 8 by omega,show ¬ 8+i ≤ 8 by omega,
      show (8+i+1)%2=0 by omega,show (8+i)%2≠0 by omega,h]; ring

theorem matched_budget (low : ℚ) (r : ℚ → ℚ)
    (h₁ : r low = 2*(7-low)) (h₂ : r 7 = 2*(low-7)) : Exhaust (market low r) := by
  refine ⟨by exact (by decide : (0 : ℚ) ≤ 1), ?_⟩
  intro n
  change (Finset.range n).sum (fun i => max 0 ((market low r).residual (8+i))) ≤ 1
  have term (i : ℕ) : max 0 ((market low r).residual (8+i)) = if i=0 then 1 else 0 := by
    rw [period_residual,h₁,h₂]; split <;> split <;> simp
  simp_rw [term]
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  split <;> norm_num

theorem stays_above (r : ℚ → ℚ) : ¬ Cross (market 6 r) := by
  rintro ⟨t,ht,hx⟩
  change 8 < t at ht
  change price 6 t ≤ 5 at hx
  simp only [price,ite_eq_right (show ¬ t ≤ 8 by omega)] at hx
  split at hx <;> norm_num at hx

theorem no_finite_budget (B : ℚ) : ¬ ExhaustionHyp noBudget.residual .up 8 B := by
  intro he
  obtain ⟨n, hn⟩ := exists_nat_gt B
  have lower (i : ℕ) : (1 : ℚ) ≤ max 0 (noBudget.residual (8+i)) := by
    rw [period_residual]
    split <;> split <;> norm_num [inward]
  have hsum := Finset.sum_le_sum (s := Finset.range n) (fun i _ => lower i)
  have hB := he.2 n
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  exact hn.not_ge (hsum.trans hB)

theorem exhaustion_necessary :
    Live noBudget ∧ Inertia noBudget ∧ Pull noBudget ∧ Now noBudget signal ∧
    Registered noBudget ∧ ¬ Exhaust noBudget ∧ ¬ Cross noBudget := by
  have hh := signal_and_registration 6 inward
  refine ⟨market_live 6 _ (by decide), market_inertia 6 _ (by decide) (by decide),
    inward_pull 6, hh.1, hh.2, ?_, stays_above _⟩
  exact no_finite_budget 1

theorem pullback_necessary :
    Live noPull ∧ Inertia noPull ∧ Exhaust noPull ∧ Now noPull signal ∧
    Registered noPull ∧ ¬ Pull noPull ∧ ¬ Cross noPull := by
  have hh := signal_and_registration 6 wrong
  refine ⟨market_live 6 _ (by decide), market_inertia 6 _ (by decide) (by decide),
    matched_budget 6 _ (by decide +kernel) (by decide +kernel), hh.1, hh.2, ?_, stays_above _⟩
  intro hp
  exact (by decide : ¬ wrong 6 ≤ -1) ((hp.2 6).2 (by decide))

theorem full_jump :
    Live jumping ∧ Inertia jumping ∧ Exhaust jumping ∧ Pull jumping ∧ Now jumping signal ∧
    Registered jumping ∧ Cross jumping ∧ ¬ Touch jumping := by
  have hh := signal_and_registration 1 inward
  have he : Exhaust jumping := matched_budget 1 _ (by decide +kernel) (by decide +kernel)
  have hp := inward_pull 1
  refine ⟨market_live 1 _ (by decide), market_inertia 1 _ (by decide) (by decide),
    he, hp, hh.1, hh.2, ⟨9, by decide, by exact (by decide : (1 : ℚ) ≤ 5)⟩, ?_⟩
  rintro ⟨t,ht,hlo,hhi⟩
  change 8 < t at ht
  change 3 ≤ price 1 t at hlo
  change price 1 t ≤ 5 at hhi
  simp only [price,ite_eq_right (show ¬ t ≤ 8 by omega)] at hlo hhi
  by_cases q : t % 2 = 0
  · rw [ite_eq_left q] at hhi; norm_num at hhi
  · rw [ite_eq_right q] at hlo; norm_num at hlo

theorem bool_jump :
    DivCrossedCore rule analyse 0 3 obs [1] .up spec .strict = true ∧
    DivTouchedCore rule analyse 0 3 obs [1] .up spec .strict = false := by decide +kernel

end ChanExplore.B17
