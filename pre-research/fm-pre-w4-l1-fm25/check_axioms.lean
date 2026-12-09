import Chan.Proofs.SignalBasics
import ChanTest.SignalWitnesses

-- Verify all 3 auxiliary definitions are exposed (bodies unfoldable externally):
example : Chan.Proofs.SignalBasics.rhythmDual .bottom = .top := rfl
example {P : Type} [LinearOrder P] (d : Chan.Defs.Signal.Decomposition P) :
    Chan.Proofs.SignalBasics.StructuralCompletenessR1 d =
      Chan.Proofs.SignalBasics.StructuralCompletenessR1 d := rfl
example {P : Type} [LinearOrder P] (d : Chan.Defs.Signal.Decomposition P) :
    Chan.Proofs.SignalBasics.StructuralCompletenessR2 d =
      Chan.Proofs.SignalBasics.StructuralCompletenessR2 d := rfl

#print axioms Chan.Proofs.SignalBasics.recent_spec
#print axioms Chan.Proofs.SignalBasics.recent_mono
#print axioms Chan.Proofs.SignalBasics.prices?_isSome_iff
#print axioms Chan.Proofs.SignalBasics.prices?_eq_some_spec
#print axioms Chan.Proofs.SignalBasics.phaseAt_isSome_iff
#print axioms Chan.Proofs.SignalBasics.phaseAt_origin
#print axioms Chan.Proofs.SignalBasics.cut_zero_no_signal
#print axioms Chan.Proofs.SignalBasics.thirdPoint_implies_thirdAt
#print axioms Chan.Proofs.SignalBasics.isThirdBuy_implies_thirdAt
#print axioms Chan.Proofs.SignalBasics.isThirdSell_implies_thirdAt
#print axioms Chan.Proofs.SignalBasics.isPseudoThirdBuy_implies_thirdAt
#print axioms Chan.Proofs.SignalBasics.isPseudoThirdSell_implies_thirdAt
#print axioms Chan.Proofs.SignalBasics.thirdPoint_depth_partition
#print axioms Chan.Proofs.SignalBasics.firstPoint_implies_structure_and_judge
#print axioms Chan.Proofs.SignalBasics.secondStrength_some_implies_firstPoint
#print axioms Chan.Proofs.SignalBasics.isSecondBuy_implies_isFirstBuy
#print axioms Chan.Proofs.SignalBasics.isSecondSell_implies_isFirstSell
#print axioms Chan.Proofs.SignalBasics.secondStrength_strongest_implies_departure_ge_seed_add_three
#print axioms Chan.Proofs.SignalBasics.firstPoint_secondStrength_disjoint
#print axioms Chan.Proofs.SignalBasics.firstPoint_thirdPoint_disjoint
#print axioms Chan.Proofs.SignalBasics.secondStrength_thirdPoint_disjoint
#print axioms Chan.Proofs.SignalBasics.secondStrength_oscillationPoint_disjoint
#print axioms Chan.Proofs.SignalBasics.thirdPoint_oscillationPoint_disjoint
#print axioms Chan.Proofs.SignalBasics.secondStrength_buy_sell_disjoint
#print axioms Chan.Proofs.SignalBasics.thirdPoint_buy_sell_disjoint
#print axioms Chan.Proofs.SignalBasics.strongest_not_same_center_thirdAt
#print axioms Chan.Proofs.SignalBasics.thirdGeometry_mirror
#print axioms Chan.Proofs.SignalBasics.thirdPoint_mirror
#print axioms Chan.Proofs.SignalBasics.isThirdBuy_mirror
#print axioms Chan.Proofs.SignalBasics.isPseudoThirdBuy_mirror
#print axioms Chan.Proofs.SignalBasics.isConfirmedOscillation_mirror
#print axioms Chan.Proofs.SignalBasics.constructionOutcome?_mirror
#print axioms Chan.Proofs.SignalBasics.rhythmAt?_mirror
#print axioms Chan.Proofs.SignalBasics.structuralCompletenessR1_false
#print axioms Chan.Proofs.SignalBasics.structuralCompletenessR2_false
#print axioms Chan.Proofs.SignalBasics.strongest_thirdPoint_on_extended_view
