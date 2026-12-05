import ChanExplore.B17Suffix

namespace ChanAudit.B17

open Chan.Defs Chan.Defs.Alt Chan.Defs.Limits Chan.Defs.Order Chan.Defs.Signal
open Chan.Defs.Level Chan.Defs.Dynamics Chan.Hypotheses ChanExplore.B17

-- R2: 逐项检查缩写与主干 DivReturnsToCenterStmt 的定义等价性 (rfl)
theorem r2_stmt_defeq (s : DynamicsInputs)
    (q : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop) :
    (Live s → Inertia s → Exhaust s → Pull s → Now s q → Registered s → Cross s) =
      DivReturnsToCenterStmt s q := rfl

-- 验证 .olean 中的 DivReturnsToCenterStmt 确与固定提交 Dynamics.lean:101-114 字面逐字一致
theorem r2_pinned_body_defeq (s : DynamicsInputs)
    (divNow : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop) :
    DivReturnsToCenterStmt s divNow =
      (let h := prefixOf s.price (s.onset + 1)
       let d := (s.readStage s.depth h).val
       LivenessHyp s.rule s.readStage s.depth s.livenessBound s.price →
       InertiaHyp s.price s.accelerationCap →
       ExhaustionHyp s.residual s.side s.onset s.thrustBudget →
       PullbackHyp s.anchor s.restore s.minRestoringForce →
       divNow h d s.side →
         (∃ z, d.recent 0 d.steps.length = some z ∧ z.core = s.anchor) →
         ∃ t, s.onset < t ∧
           match s.side with
           | .up => s.price t ≤ s.anchor.hi
           | .down => s.anchor.lo ≤ s.price t) := rfl

theorem r2_original_type :
    ∀ (s : DynamicsInputs) (q : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop),
      DivReturnsToCenterStmt s q :=
  ChanExplore.B17.original

-- R3: 见证 1 (受审模型 jumping 同时满足全部前件、起初在核外、核区间非退化)
theorem r3_jumping_nontrivial :
    Exhaust jumping ∧ Pull jumping ∧
    jumping.anchor.lo < jumping.anchor.hi ∧
    jumping.anchor.hi < jumping.price jumping.onset ∧
    jumping.price (jumping.onset + 1) ≤ jumping.anchor.hi := by
  refine ⟨full_jump.2.2.1, full_jump.2.2.2.1, by decide, ?_, ?_⟩
  · change (5 : ℚ) < price 1 8
    decide +kernel
  · change price 1 9 ≤ (5 : ℚ)
    decide +kernel

-- R3: 见证 2 (多步核外抛物线轨迹: t=0..9 全严格在核上沿 5 之外，直到 t=10 才越沿)
-- x(t) = 6 + 9*t/2 - t^2/2 = (12 + 9t - t^2)/2
-- x(0)=6, x(1)=10, x(2)=13, x(3)=15, x(4)=16, x(5)=16, x(6)=15, x(7)=13, x(8)=10, x(9)=6, x(10)=1
def paraPrice (t : ℕ) : ℚ := (12 + 9 * (t : ℚ) - (t : ℚ) * (t : ℚ)) / 2
def paraRestore (p : ℚ) : ℚ := if p < 3 then 1 else if 5 < p then -1 else 0
def paraModel : DynamicsInputs :=
  ⟨rule, reader, 0, paraPrice, 0, .up, anchor, paraRestore, 1, 0, 1, 0⟩

theorem r3_para_nontrivial :
    Exhaust paraModel ∧ Pull paraModel ∧
    (∀ t ≤ 9, paraModel.anchor.hi < paraModel.price t) ∧
    paraModel.price 10 ≤ paraModel.anchor.hi := by
  refine ⟨⟨le_rfl, ?_⟩, ⟨by decide, ?_⟩, ?_, ?_⟩
  · intro n
    have hres (i : ℕ) : max (0 : ℚ) (paraModel.residual (0 + i)) = 0 := by
      simp only [Nat.zero_add, DynamicsInputs.residual, paraModel]
      have hdiff : (paraPrice (i + 2) - paraPrice (i + 1)) - (paraPrice (i + 1) - paraPrice i) = -1 := by
        unfold paraPrice
        push_cast
        ring
      rw [hdiff]
      have hrest : -1 ≤ paraRestore (paraPrice (i + 1)) := by
        unfold paraRestore
        split_ifs <;> norm_num
      have hle : (-1 : ℚ) - paraRestore (paraPrice (i + 1)) ≤ 0 := by linarith
      exact max_eq_left hle
    change (Finset.range n).sum (fun i => max (0 : ℚ) (paraModel.residual (0 + i))) ≤ 0
    simp_rw [hres]
    simp
  · intro p
    dsimp [paraModel]
    unfold paraRestore anchor
    constructor
    · intro h; simp [h]
    · intro h; simp [h, show ¬ p < 3 by linarith]
  · intro t ht
    interval_cases t <;> norm_num [paraModel, paraPrice, anchor]
  · norm_num [paraModel, paraPrice, anchor]

-- R3: Cross 不恒真
theorem r3_cross_not_tautology : ¬ Cross noBudget ∧ ¬ Cross noPull :=
  ⟨exhaustion_necessary.2.2.2.2.2.2, pullback_necessary.2.2.2.2.2.2⟩

-- R5: 反模型非退化核查 (价格起初在核外、核区间非退化、noPull 对任意 c 均不满足 PullbackHyp)
theorem r5_models_nondegenerate :
    noBudget.anchor.lo < noBudget.anchor.hi ∧
    noBudget.anchor.hi < noBudget.price noBudget.onset ∧
    noPull.anchor.lo < noPull.anchor.hi ∧
    noPull.anchor.hi < noPull.price noPull.onset ∧
    (∀ c : ℚ, ¬ PullbackHyp noPull.anchor noPull.restore c) := by
  refine ⟨by decide, by decide +kernel, by decide, by decide +kernel, ?_⟩
  intro c ⟨hc, hr⟩
  have h6 : wrong 6 ≤ -c := (hr 6).2 (by decide)
  have hv : wrong 6 = 2 := by decide
  linarith

end ChanAudit.B17

#print axioms ChanAudit.B17.r2_stmt_defeq
#print axioms ChanAudit.B17.r2_pinned_body_defeq
#print axioms ChanAudit.B17.r2_original_type
#print axioms ChanAudit.B17.r3_jumping_nontrivial
#print axioms ChanAudit.B17.r3_para_nontrivial
#print axioms ChanAudit.B17.r3_cross_not_tautology
#print axioms ChanAudit.B17.r5_models_nondegenerate
