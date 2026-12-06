module

public import Chan.Hypotheses.Dynamics
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith

/-!
# 越沿定理（B-17 动力学核心结论）

本模块基于主干现有类型与谓词（`Chan.Hypotheses.DynamicsInputs`、`ExhaustionHyp`、
`PullbackHyp`、`DivReturnsToCenterStmt`）给出离散动力学越沿定理的机器证明：
仅由推力衰竭与一致正回复两项前件，即可推出离开时刻之后存在严格更晚的时刻触及或越过离开侧核沿。

与 `#2478` 研究目录 `ChanExplore.B17` 的对应关系：
- `scalar_crossing` 对应 `ChanExplore.B17.scalar_cross`（同义）。
- `crossing_of_exhaustion_pullback_raw` 平铺主干字段，剥离 `DynamicsInputs` 未用字段（加强，等价于对任意输入实例化）。
- `crossing_of_exhaustion_pullback_budget` 对任意有限预算参数 `budget` 陈述（配合存在有限预算桥接假设使用，加强）。
- `crossing_of_exhaustion_pullback` 直接对主干 `s : DynamicsInputs` 陈述（与 `ChanExplore.B17.drop_four` 定义同义）。
- `divReturnsToCenter_of_exhaustion_pullback` 直接证明主干现行 `DivReturnsToCenterStmt`（与 `ChanExplore.B17.original` 定义同义）。
-/

@[expose] public section

namespace Chan.Proofs.DynamicsCrossing

open Chan.Defs.Alt Chan.Defs.Limits Chan.Defs.Order Chan.Defs.Signal
open Chan.Hypotheses

/-- 一维标量越沿引理：若离开边界外每步二阶差分至多为非负残余推力减一致正回复下界 `c > 0`，
且非负残余推力任意有限前缀和不超过常数 `B`，则必存在正步数 `n > 0` 使序列落到 `edge` 或其下方。 -/
theorem scalar_crossing (x f : ℕ → ℚ) (edge c B : ℚ) (hc : 0 < c)
    (budget : ∀ n, (Finset.range n).sum (fun i => max 0 (f i)) ≤ B)
    (step : ∀ i, edge < x (i + 1) →
      (x (i + 2) - x (i + 1)) - (x (i + 1) - x i) ≤ max 0 (f i) - c) :
    ∃ n : ℕ, 0 < n ∧ x n ≤ edge := by
  by_contra! outside
  let v (i : ℕ) := x (i + 1) - x i
  have hv (n : ℕ) : v n ≤ v 0 + (Finset.range n).sum (fun i => max 0 (f i)) - n * c := by
    induction n with
    | zero => simp
    | succ k ih =>
      have hd : v (k + 1) - v k ≤ max 0 (f k) - c := step k (outside _ (by omega))
      rw [Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((v 0 + B + 1) / c)
  have hcut := (div_lt_iff₀ hc).mp hN
  have hv' (k : ℕ) : v (N + 1 + k) ≤ -1 := by
    have h := hv (N + 1 + k)
    have hb := budget (N + 1 + k)
    have hn : (N : ℚ) ≤ ((N + 1 + k : ℕ) : ℚ) := by exact_mod_cast (show N ≤ N + 1 + k by omega)
    linarith [mul_le_mul_of_nonneg_right hn hc.le]
  have fall (k : ℕ) : x (N + 1 + k) ≤ x (N + 1) - k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := hv' k
      dsimp [v] at h
      rw [Nat.cast_succ]
      simpa only [Nat.add_assoc] using
        (show x (N + 1 + k + 1) ≤ x (N + 1) - ((k : ℚ) + 1) by linarith)
  obtain ⟨k, hk⟩ := exists_nat_gt (x (N + 1) - edge)
  linarith [fall k, outside (N + 1 + k) (by omega)]

/-- 平铺参数版越沿定理：仅使用价格路径、离开时刻、离开方向、锚定闭核、回复场、推力预算与回复强度，
不依赖 `DynamicsInputs` 中与动力学无关的读数器、活性步数界与惯性上限字段。 -/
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

/-- 主干 `DynamicsInputs` 任意有限预算版越沿定理：只要存在某个预算 `budget` 满足推力衰竭，
并与一致正回复联立，即存在严格晚于 `s.onset` 的时刻越过或触及离开侧核沿。 -/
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

/-- 主干 `DynamicsInputs` 固定预算版越沿定理（与 `#2478` 的 `ChanExplore.B17.drop_four` 同义）：
仅由 `ExhaustionHyp` 与 `PullbackHyp` 两项前件推出越沿结论。 -/
theorem crossing_of_exhaustion_pullback (s : DynamicsInputs) :
    ExhaustionHyp s.residual s.side s.onset s.thrustBudget →
    PullbackHyp s.anchor s.restore s.minRestoringForce →
    ∃ t, s.onset < t ∧
      match s.side with
      | .up => s.price t ≤ s.anchor.hi
      | .down => s.anchor.lo ≤ s.price t :=
  crossing_of_exhaustion_pullback_budget s s.thrustBudget

/-- 主干现行 `DivReturnsToCenterStmt` 的直接证明（与 `#2478` 的 `ChanExplore.B17.original` 同义）：
六项前件中仅使用推力衰竭与一致正回复，其余四项（活性、惯性、`divNow`、最近枢配准）不参与推导。 -/
theorem divReturnsToCenter_of_exhaustion_pullback (s : DynamicsInputs)
    (divNow : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop) :
    DivReturnsToCenterStmt s divNow :=
  fun _ _ he hp _ _ => crossing_of_exhaustion_pullback s he hp

end Chan.Proofs.DynamicsCrossing
