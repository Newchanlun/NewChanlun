import BridgeEvidence
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace B17Audit
open Chan.Defs Chan.Defs.Level Chan.Defs.Signal Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Limits
open Chan.Defs.Dynamics Chan.Hypotheses ChanResearch.B17Bridge

def B0 (s : DynamicsInputs)
    (q : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop) : Prop :=
  let h := prefixOf s.price (s.onset + 1)
  let d := (s.readStage s.depth h).val
  q h d s.side →
    (∃ z, d.recent 0 d.steps.length = some z ∧ z.core = s.anchor) →
    ∃ t, s.onset < t ∧
      match s.side with
      | .up => s.price t ≤ s.anchor.hi
      | .down => s.anchor.lo ≤ s.price t

abbrev Event (s : DynamicsInputs) (q : DivPred) :=
  let h := prefixOf s.price (s.onset + 1)
  let d := (s.readStage s.depth h).val
  q h d s.side ∧ (∃ z, d.recent 0 d.steps.length = some z ∧ z.core = s.anchor)
abbrev L (s : DynamicsInputs) := LivenessHyp s.rule s.readStage s.depth s.livenessBound s.price
abbrev I (s : DynamicsInputs) := InertiaHyp s.price s.accelerationCap
abbrev P (s : DynamicsInputs) := PullbackHyp s.anchor s.restore s.minRestoringForce
abbrev Lin (s : DynamicsInputs) := LinearPullbackHyp s.anchor s.restore 1 0
abbrev E (s : DynamicsInputs) := ExhaustionHyp s.residual s.side s.onset s.thrustBudget
abbrev B1 := DivImpliesExhaustionHyp
abbrev B2 := DivImpliesFiniteExhaustionHyp
abbrev B3 := DivImpliesExhaustionUnderDynHyp

theorem nonneg_budget_iff (s : DynamicsInputs) :
    (∃ b : Rat, ExhaustionHyp s.residual s.side s.onset b) ↔
    ∃ b : Rat, 0 ≤ b ∧ ExhaustionHyp s.residual s.side s.onset b :=
  ⟨fun ⟨b,h⟩ => ⟨b,h.1,h⟩, fun ⟨b,_,h⟩ => ⟨b,h⟩⟩

theorem b2_p (s : DynamicsInputs) (q : DivPred) :
    B2 s q → P s → B0 s q :=
  fun b p d r => crossing_of_B2 s q b p d r

theorem b3_lip (s : DynamicsInputs) (q : DivPred) :
    B3 s q → L s → I s → P s → B0 s q :=
  fun b l i p d r => crossing_of_B3 s q b l i p d r

abbrev yes := marketC 1 inwardC 1
theorem active_agreement :
    Event yes signalC ∧ L yes ∧ I yes ∧ P yes ∧ E yes ∧
    B1 yes signalC ∧ B2 yes signalC ∧ B3 yes signalC ∧ B0 yes signalC := by
  have e : E yes := matched_budgetC 1 inwardC 1 (by decide +kernel) (by decide +kernel)
  have b := exhaustion_implies_B1 yes signalC e
  have b' := B1_implies_B2 yes signalC b
  have p : P yes := by
    refine ⟨by decide, fun x => ⟨?_, ?_⟩⟩
    · change x < 3 → 1 ≤ inwardC x
      intro h; simp [inwardC,h]
    · change 5 < x → inwardC x ≤ -1
      intro h; simp [inwardC,h,show ¬ x < 3 by linarith]
  exact ⟨consol_signal_and_reg 1 inwardC 1, marketC_live _ _ _ (by decide),
    marketC_inertia _ _ _ (by decide) (by decide), p, e, b, b', B2_implies_B3 _ _ b',
    b2_p _ _ b' p⟩

theorem two_refute_b0 : ¬ B0 consolNoBudget signalC ∧ ¬ B0 trendNoBudget signalT := by
  have c := consol_signal_and_reg 6 strongLinearInwardC 1
  have t := trend_signal_and_reg
  exact ⟨fun b => consol_stays_above _ _ (b c.1 c.2),
    fun b => trendNoBudget_stays_above (b t.1 t.2)⟩

def asym (x : Rat) : Rat := if x < 3 then 3-x+1 else if 5 < x then -(x-5)-12 else 0
abbrev passed := marketC 1 asym 1

theorem crossed_without_budget :
    Event passed signalC ∧ L passed ∧ I passed ∧ P passed ∧ Lin passed ∧
    B0 passed signalC ∧ (∀ b : Rat, ¬ ExhaustionHyp passed.residual .up 8 b) ∧
    ¬ B3 passed signalC := by
  have h := consol_signal_and_reg 1 asym 1
  have l : L passed := marketC_live _ _ _ (by decide)
  have i : I passed := marketC_inertia _ _ _ (by decide) (by decide)
  have p : PullbackHyp anchorC asym 1 ∧ LinearPullbackHyp anchorC asym 1 0 := by
    refine ⟨⟨by decide, fun x => ⟨?_,?_⟩⟩, ⟨by decide, by decide, fun x => ⟨?_,?_⟩⟩⟩
    all_goals unfold asym anchorC; dsimp; intro hh
    all_goals split_ifs <;> linarith
  have no (b : Rat) : ¬ ExhaustionHyp passed.residual .up 8 b := by
    intro hb
    obtain ⟨n, hn⟩ := exists_nat_gt b
    have low (j : ℕ) : (1 : Rat) ≤ max 0 (passed.residual (8+j)) := by
      rw [period_residualC]
      split <;> split <;> norm_num [asym]
    have hs := Finset.sum_le_sum (s := Finset.range n) (fun j _ => low j)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hs
    exact hn.not_ge (hs.trans (hb.2 n))
  exact ⟨h,l,i,p.1,p.2,fun _ _ => ⟨9, by decide, by change (1 : Rat) ≤ 5; decide⟩,no,fun b => by
    obtain ⟨k,hk⟩ := b l i p.1 h.1 h.2
    exact no k hk⟩

theorem finite_without_crossing :
    Event consolNoPull signalC ∧ E consolNoPull ∧ B1 consolNoPull signalC ∧
    B2 consolNoPull signalC ∧ B3 consolNoPull signalC ∧ ¬ B0 consolNoPull signalC := by
  have e : E consolNoPull := matched_budgetC 6 wrongC 1 (by decide +kernel) (by decide +kernel)
  have h := consol_signal_and_reg 6 wrongC 1
  have b := exhaustion_implies_B1 _ signalC e
  have b' := B1_implies_B2 _ _ b
  exact ⟨h,e,b,b',B2_implies_B3 _ _ b',fun f => consol_stays_above _ _ (f h.1 h.2)⟩

theorem vacuous (s : DynamicsInputs) : B0 s (fun _ _ _ => False) := fun f => f.elim

example :
    ConsolDivEntry baseRule analyseC 0 3 (prefixOf consolNoBudget.price 9) .up specC .strict = true ∧
    TrendDiv baseRule analyseT 0 0 (prefixOf trendNoBudget.price 9) .up specT .strict = true ∧
    DivOnline baseRule analyseC 0 3 obsC .up specC .strict = true ∧
    DivOnline baseRule analyseT 0 0 obsT .up specT .strict = true ∧
    (readerC 0 obsC).val.recent 0 (readerC 0 obsC).val.steps.length = some newZC ∧
    (readerT 0 obsT).val.recent 0 (readerT 0 obsT).val.steps.length = some newZT ∧
    newZC.core = consolNoBudget.anchor ∧ newZT.core = trendNoBudget.anchor ∧
    evalForce specC obsC .up .earlier = some 6 ∧ evalForce specC obsC .up .later = some 5 ∧
    evalForce specT obsT .up .earlier = some 5 ∧ evalForce specT obsT .up .later = some 4 := by
  decide +kernel

example :
    ([8,9,10,11,12] : List Nat).map consolNoBudget.residual = [16,12,15,12,15] ∧
    ([8,9,10,11,12] : List Nat).map trendNoBudget.residual = [16,12,15,12,15] ∧
    ([8,9,10,11,12] : List Nat).map passed.residual = [10,2,9,2,9] ∧
    ([8,9,10,11,12] : List Nat).map yes.residual = [1,0,0,0,0] ∧
    yes.price 9 = 1 ∧ passed.price 9 = 1 := by decide +kernel
end B17Audit
