import Chan.Hypotheses.Dynamics
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith

namespace ChanExplore.B17
open Chan.Defs Chan.Defs.Alt Chan.Defs.Limits Chan.Defs.Order Chan.Defs.Signal
open Chan.Hypotheses

abbrev Test := Chan.Defs.Path.History ℚ → Decomposition ℚ → Dir → Prop
abbrev H (s : DynamicsInputs) := prefixOf s.price (s.onset + 1)
abbrev D (s : DynamicsInputs) := (s.readStage s.depth (H s)).val
abbrev Live (s : DynamicsInputs) := LivenessHyp s.rule s.readStage s.depth s.livenessBound s.price
abbrev Inertia (s : DynamicsInputs) := InertiaHyp s.price s.accelerationCap
abbrev Exhaust (s : DynamicsInputs) := ExhaustionHyp s.residual s.side s.onset s.thrustBudget
abbrev Pull (s : DynamicsInputs) := PullbackHyp s.anchor s.restore s.minRestoringForce
abbrev Now (s : DynamicsInputs) (q : Test) := q (H s) (D s) s.side
abbrev Registered (s : DynamicsInputs) := ∃ z, (D s).recent 0 (D s).steps.length = some z ∧ z.core = s.anchor
abbrev Cross (s : DynamicsInputs) := ∃ t, s.onset < t ∧
  match s.side with | .up => s.price t ≤ s.anchor.hi | .down => s.anchor.lo ≤ s.price t
abbrev Touch (s : DynamicsInputs) := ∃ t, s.onset < t ∧ s.anchor.lo ≤ s.price t ∧ s.price t ≤ s.anchor.hi

/-- 只要中间价还在上沿外，每一步就至少损失 c 的速度，累计同向外推最多补 B。 -/
theorem scalar_cross (x f : ℕ → ℚ) (edge c B : ℚ) (hc : 0 < c)
    (budget : ∀ n, (Finset.range n).sum (fun i => max 0 (f i)) ≤ B)
    (step : ∀ i, edge < x (i+1) →
      (x (i+2) - x (i+1)) - (x (i+1) - x i) ≤ max 0 (f i) - c) :
    ∃ n : ℕ, 0 < n ∧ x n ≤ edge := by
  by_contra! outside
  let v (i : ℕ) := x (i+1) - x i
  have hv (n : ℕ) : v n ≤ v 0 + (Finset.range n).sum (fun i => max 0 (f i)) - n*c := by
    induction n with
    | zero => simp
    | succ k ih =>
      have hd : v (k+1) - v k ≤ max 0 (f k) - c := step k (outside _ (by omega))
      rw [Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((v 0 + B + 1) / c)
  have hcut := (div_lt_iff₀ hc).mp hN
  have hv' (k : ℕ) : v (N+1+k) ≤ -1 := by
    have h := hv (N+1+k)
    have hb := budget (N+1+k)
    have hn : (N : ℚ) ≤ ((N+1+k : ℕ) : ℚ) := by exact_mod_cast (show N ≤ N+1+k by omega)
    linarith [mul_le_mul_of_nonneg_right hn hc.le]
  have fall (k : ℕ) : x (N+1+k) ≤ x (N+1) - k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hv' k
      dsimp [v] at h
      rw [Nat.cast_succ]
      simpa only [Nat.add_assoc] using (show x (N+1+k+1) ≤ x (N+1) - ((k : ℚ)+1) by linarith)
  obtain ⟨k, hk⟩ := exists_nat_gt (x (N+1) - edge)
  linarith [fall k, outside (N+1+k) (by omega)]

theorem drop_four (s : DynamicsInputs) : Exhaust s → Pull s → Cross s := by
  intro he hp
  rcases hp with ⟨hc, hr⟩
  cases hs : s.side with
  | up =>
    have hb := he.2
    simp only [hs] at hb
    obtain ⟨n, hn, hx⟩ := scalar_cross (fun i => s.price (s.onset+i))
      (fun i => s.residual (s.onset+i)) s.anchor.hi s.minRestoringForce s.thrustBudget hc hb (by
        intro i hout
        have hrest := (hr _).2 hout
        have hm := le_max_right (0 : ℚ) (s.residual (s.onset+i))
        unfold DynamicsInputs.residual at hm ⊢
        simp only [Nat.add_assoc] at hm ⊢
        linarith)
    exact ⟨s.onset+n, by omega, by simpa only [hs] using hx⟩
  | down =>
    have hb := he.2
    simp only [hs] at hb
    obtain ⟨n, hn, hx⟩ := scalar_cross (fun i => -s.price (s.onset+i))
      (fun i => -s.residual (s.onset+i)) (-s.anchor.lo) s.minRestoringForce s.thrustBudget hc hb (by
        intro i hout
        have hrest := (hr _).1 (neg_lt_neg_iff.mp hout)
        have hm := le_max_right (0 : ℚ) (-s.residual (s.onset+i))
        unfold DynamicsInputs.residual at hm ⊢
        simp only [Nat.add_assoc] at hm ⊢
        linarith)
    exact ⟨s.onset+n, by omega, by simpa only [hs, neg_le_neg_iff] using hx⟩

theorem drop_live (s : DynamicsInputs) (q : Test) :
    Inertia s → Exhaust s → Pull s → Now s q → Registered s → Cross s :=
  fun _ e p _ _ => drop_four s e p

theorem drop_inertia (s : DynamicsInputs) (q : Test) :
    Live s → Exhaust s → Pull s → Now s q → Registered s → Cross s :=
  fun _ e p _ _ => drop_four s e p

theorem drop_now (s : DynamicsInputs) :
    Live s → Inertia s → Exhaust s → Pull s → Registered s → Cross s :=
  fun _ _ e p _ => drop_four s e p

theorem drop_registration (s : DynamicsInputs) (q : Test) :
    Live s → Inertia s → Exhaust s → Pull s → Now s q → Cross s :=
  fun _ _ e p _ => drop_four s e p

theorem original (s : DynamicsInputs) (q : Test) : DivReturnsToCenterStmt s q :=
  fun _ _ e p _ _ => drop_four s e p

theorem touch_implies_cross (s : DynamicsInputs) : Touch s → Cross s := by
  rintro ⟨t, ht, hlo, hhi⟩
  refine ⟨t, ht, ?_⟩
  cases s.side <;> assumption

end ChanExplore.B17
