module

public import Chan.Hypotheses.Dynamics
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# 越沿定理与 B-17 充分条件（#2484）

本模块基于主干现有类型与谓词（`Chan.Hypotheses.DynamicsInputs`、`Chan.Hypotheses.ExhaustionHyp`、
`Chan.Hypotheses.PullbackHyp`、`Chan.Hypotheses.DivReturnsToCenterHyp`）证明两组结果：
1. 越沿定理（`Chan.Proofs.DynamicsCrossing.scalar_crossing`、
   `Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback_raw`、
   `Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback_budget`、
   `Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback`）：
   推力衰竭与一致正回复构成一组充分条件，可推出离开时刻之后存在严格更晚的时刻越过或触及离开侧核沿。
   该结论是越过或触及离开侧核沿，不是落入中枢，也不是越沿的必要条件。
2. B-17 充分条件定理（`Chan.Proofs.DynamicsCrossing.divReturnsToCenterHyp_of_exists_exhaustion_pullback`）：
   若存在某个有理数预算使 `Chan.Hypotheses.ExhaustionHyp` 成立且 `Chan.Hypotheses.PullbackHyp` 成立，
   则对任意背驰判据 `q`，`Chan.Hypotheses.DivReturnsToCenterHyp s q` 成立。
   该证明直接给出越沿后件，不使用背驰判据 `q` 与最近枢配准前件。
-/

@[expose] public section

namespace Chan.Proofs.DynamicsCrossing

open Chan.Defs.Alt Chan.Defs.Limits Chan.Defs.Order Chan.Defs.Signal
open Chan.Hypotheses

/-- 一维标量越沿引理。
对任意序列 `x f : ℕ → ℚ`、边界 `edge : ℚ`、回复下界 `c : ℚ` 与预算上界 `B : ℚ`，
若满足 `0 < c`、对任意 `n : ℕ` 非负残余前缀和 `(Finset.range n).sum (fun i => max 0 (f i)) ≤ B`，
且对任意 `i : ℕ`，若 `edge < x (i + 1)` 则有二阶差分
`(x (i + 2) - x (i + 1)) - (x (i + 1) - x i) ≤ max 0 (f i) - c`，
则存在正步数 `n : ℕ` 满足 `0 < n` 且 `x n ≤ edge`。
这是一组充分条件；结论是序列落到边界 `edge` 或其下方，不要求落入某个有限闭区间。 -/
theorem scalar_crossing (x f : ℕ → ℚ) (edge c B : ℚ) (hc : 0 < c)
    (budget : ∀ n, (Finset.range n).sum (fun i => max 0 (f i)) ≤ B)
    (step : ∀ i, edge < x (i + 1) →
      (x (i + 2) - x (i + 1)) - (x (i + 1) - x i) ≤ max 0 (f i) - c) :
    ∃ n : ℕ, 0 < n ∧ x n ≤ edge := by
  by_contra! outside
  let v (i : ℕ) := x (i + 1) - x i
  have hv (n : ℕ) : v n - v 0 ≤ (Finset.range n).sum (fun i => max 0 (f i)) - n * c := by
    have hle : (Finset.range n).sum (fun i => v (i + 1) - v i) ≤
        (Finset.range n).sum (fun i => max 0 (f i) - c) :=
      Finset.sum_le_sum fun i _ => step i (outside (i + 1) (Nat.succ_pos i))
    rw [Finset.sum_range_sub v n, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hle
    exact hle
  obtain ⟨N, hN⟩ := exists_nat_gt ((v 0 + B + 1) / c)
  have hcut := (div_lt_iff₀ hc).mp hN
  have hv' (k : ℕ) : v (N + 1 + k) ≤ -1 := by
    have h := hv (N + 1 + k)
    have hb := budget (N + 1 + k)
    have hn : (N : ℚ) ≤ ((N + 1 + k : ℕ) : ℚ) := by
      exact_mod_cast (show N ≤ N + 1 + k by omega)
    linarith [mul_le_mul_of_nonneg_right hn hc.le]
  have fall (k : ℕ) : x (N + 1 + k) - x (N + 1) ≤ -(k : ℚ) := by
    have htele := Finset.sum_range_sub (fun i => x (N + 1 + i)) k
    have hle := Finset.sum_le_sum (s := Finset.range k) fun i _ => hv' i
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_neg, mul_one] at hle
    simpa [v, Nat.add_assoc] using htele.symm.trans_le hle
  obtain ⟨k, hk⟩ := exists_nat_gt (x (N + 1) - edge)
  linarith [fall k, outside (N + 1 + k) (by omega)]

/-- 平铺参数版越沿定理。
对任意价格路径 `price : Chan.Defs.Limits.InfPath Rat`、离开时刻 `onset : Nat`、
离开方向 `side : Chan.Defs.Alt.Dir`、锚定区间 `anchor : Chan.Defs.Order.Bar Rat`、
回复场 `restore : Rat → Rat`、预算 `budget : Rat` 与回复强度 `strength : Rat`，
若由 `price` 与 `restore` 构成的残余推力满足 `Chan.Hypotheses.ExhaustionHyp` 且
`Chan.Hypotheses.PullbackHyp anchor restore strength` 成立，则存在严格晚于 `onset` 的时刻 `t`，
向上离开时满足 `price t ≤ anchor.hi`，向下离开时满足 `anchor.lo ≤ price t`。
这是一组充分条件；结论是越过或触及离开侧核沿，不是落入中枢。 -/
theorem crossing_of_exhaustion_pullback_raw
    (price : InfPath Rat) (onset : Nat) (side : Dir) (anchor : Bar Rat)
    (restore : Rat → Rat) (budget strength : Rat) :
    ExhaustionHyp
      (fun t => (price (t + 2) - price (t + 1)) - (price (t + 1) - price t) - restore (price (t + 1)))
      side onset budget →
    PullbackHyp anchor restore strength →
    ∃ t, onset < t ∧
      match side with
      | .up => price t ≤ anchor.hi
      | .down => anchor.lo ≤ price t := by
  intro he hp
  rcases hp with ⟨hc, hr⟩
  cases side with
  | up =>
    have hb := he.2
    obtain ⟨n, hn, hx⟩ := scalar_crossing (fun i => price (onset + i))
      (fun i => (price (onset + i + 2) - price (onset + i + 1)) -
        (price (onset + i + 1) - price (onset + i)) - restore (price (onset + i + 1)))
      anchor.hi strength budget hc hb (by
        intro i hout
        have hrest := (hr _).2 hout
        have hm := le_max_right (0 : ℚ)
          ((price (onset + i + 2) - price (onset + i + 1)) -
            (price (onset + i + 1) - price (onset + i)) - restore (price (onset + i + 1)))
        simp only [Nat.add_assoc] at hm ⊢
        linarith)
    exact ⟨onset + n, by omega, hx⟩
  | down =>
    have hb := he.2
    obtain ⟨n, hn, hx⟩ := scalar_crossing (fun i => -price (onset + i))
      (fun i => -((price (onset + i + 2) - price (onset + i + 1)) -
        (price (onset + i + 1) - price (onset + i)) - restore (price (onset + i + 1))))
      (-anchor.lo) strength budget hc hb (by
        intro i hout
        have hrest := (hr _).1 (neg_lt_neg_iff.mp hout)
        have hm := le_max_right (0 : ℚ)
          (-((price (onset + i + 2) - price (onset + i + 1)) -
            (price (onset + i + 1) - price (onset + i)) - restore (price (onset + i + 1))))
        simp only [Nat.add_assoc] at hm ⊢
        linarith)
    exact ⟨onset + n, by omega, neg_le_neg_iff.mp hx⟩

/-- 任意预算版越沿定理（`Chan.Hypotheses.DynamicsInputs` 接口）。
对任意 `s : Chan.Hypotheses.DynamicsInputs` 与任意有理数 `budget : Rat`，
若 `Chan.Hypotheses.ExhaustionHyp s.residual s.side s.onset budget` 与
`Chan.Hypotheses.PullbackHyp s.anchor s.restore s.minRestoringForce` 成立，
则存在严格晚于 `s.onset` 的时刻 `t`，按 `s.side` 越过或触及离开侧核沿。
这是一组充分条件；结论是越过或触及离开侧核沿，不是落入中枢。 -/
theorem crossing_of_exhaustion_pullback_budget (s : DynamicsInputs) (budget : Rat) :
    ExhaustionHyp s.residual s.side s.onset budget →
    PullbackHyp s.anchor s.restore s.minRestoringForce →
    ∃ t, s.onset < t ∧
      match s.side with
      | .up => s.price t ≤ s.anchor.hi
      | .down => s.anchor.lo ≤ s.price t :=
  fun he hp =>
    crossing_of_exhaustion_pullback_raw s.price s.onset s.side s.anchor s.restore
      budget s.minRestoringForce he hp

/-- 固定预算版越沿定理（`Chan.Hypotheses.DynamicsInputs` 接口）。
对任意 `s : Chan.Hypotheses.DynamicsInputs`，若以 `s.thrustBudget` 为预算的
`Chan.Hypotheses.ExhaustionHyp s.residual s.side s.onset s.thrustBudget` 与
`Chan.Hypotheses.PullbackHyp s.anchor s.restore s.minRestoringForce` 成立，
则存在严格晚于 `s.onset` 的时刻 `t`，按 `s.side` 越过或触及离开侧核沿。
这是一组充分条件；结论是越过或触及离开侧核沿，不是落入中枢。 -/
theorem crossing_of_exhaustion_pullback (s : DynamicsInputs) :
    ExhaustionHyp s.residual s.side s.onset s.thrustBudget →
    PullbackHyp s.anchor s.restore s.minRestoringForce →
    ∃ t, s.onset < t ∧
      match s.side with
      | .up => s.price t ≤ s.anchor.hi
      | .down => s.anchor.lo ≤ s.price t :=
  crossing_of_exhaustion_pullback_budget s s.thrustBudget

/-- B-17 充分条件定理。
对任意 `s : Chan.Hypotheses.DynamicsInputs` 与任意背驰判据
`q : Chan.Defs.Path.History Rat → Chan.Defs.Signal.Decomposition Rat → Chan.Defs.Alt.Dir → Prop`，
若存在某个有理数 `budget : Rat` 使 `Chan.Hypotheses.ExhaustionHyp s.residual s.side s.onset budget`
成立，且 `Chan.Hypotheses.PullbackHyp s.anchor s.restore s.minRestoringForce` 成立，
则 `Chan.Hypotheses.DivReturnsToCenterHyp s q` 成立。
这是一组充分条件；证明直接由 `Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback_budget`
导出越沿后件，结论是越过或触及离开侧核沿，不是落入中枢。 -/
theorem divReturnsToCenterHyp_of_exists_exhaustion_pullback (s : DynamicsInputs)
    (q : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop)
    (he : ∃ budget : Rat, ExhaustionHyp s.residual s.side s.onset budget)
    (hp : PullbackHyp s.anchor s.restore s.minRestoringForce) :
    DivReturnsToCenterHyp s q := by
  intro _ _
  rcases he with ⟨budget, hbudget⟩
  exact crossing_of_exhaustion_pullback_budget s budget hbudget hp

end Chan.Proofs.DynamicsCrossing
