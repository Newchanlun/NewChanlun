import Supplement
import Chan.Audit.Literal.DynamicsAndAudit
import B17Cross

namespace B17Audit
open Chan.Audit.Literal Chan.Hypotheses ChanResearch.B17Bridge

theorem free_pair_fails : Chan.Audit.Literal.b31_localPairwiseArgumentUnforced :=
  ⟨⟨5,4,true,false⟩, rfl, by decide, rfl⟩

theorem strengthened_pair_closes : Chan.Audit.Literal.m19bD0_strengthenedPullbackClosure := by
  intro m t1 t2 fb fc hb hlt
  exact m.monotone _ _ fb fc hlt ((m.symmetric t2 fb).mpr ((m.timeInvariant t1 t2 .down fb).mp hb))

theorem b2_p_without_event :
    B2 consolNoBudget (fun _ _ _ => False) ∧ P consolNoBudget ∧
    ¬ ChanExplore.B17.Cross consolNoBudget :=
  ⟨fun h _ => h.elim, strongLinearInwardC_pull.1, consol_stays_above _ _⟩

abbrev lowCap : DynamicsInputs := { consolNoBudget with accelerationCap := 0 }
theorem b3_p_without_crossing :
    Event lowCap signalC ∧ L lowCap ∧ P lowCap ∧ Lin lowCap ∧
    B3 lowCap signalC ∧ ¬ B0 lowCap signalC := by
  have nr : ¬ I lowCap := by
    intro h
    have a := h.2 0
    change |((4 : Rat) - 2) - (2 - 5)| ≤ 0 at a
    exact (by decide +kernel : ¬ |((4 : Rat) - 2) - (2 - 5)| ≤ 0) a
  have evt := consol_signal_and_reg 6 strongLinearInwardC 1
  exact ⟨evt, marketC_live 6 strongLinearInwardC 1 (by decide), strongLinearInwardC_pull.1,
    strongLinearInwardC_pull.2, fun _ i => (nr i).elim, two_refute_b0.1⟩

open ChanExplore.B17 Chan.Proofs.DynamicsCrossing in
example : ∀ s, Exhaust s → Pull s → Cross s := crossing_of_exhaustion_pullback

open ChanExplore.B17 in
example : ∀ (s : DynamicsInputs) (q : Test), Chan.Hypotheses.DivReturnsToCenterStmt s q :=
  Chan.Proofs.DynamicsCrossing.divReturnsToCenter_of_exhaustion_pullback

open Chan.Proofs.DynamicsCrossing in
example (s : DynamicsInputs) (budget : Rat) :
    Chan.Hypotheses.ExhaustionHyp s.residual s.side s.onset budget →
    P s → ChanExplore.B17.Cross s :=
  crossing_of_exhaustion_pullback { s with thrustBudget := budget }

end B17Audit
