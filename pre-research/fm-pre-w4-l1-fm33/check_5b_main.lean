import ChanTest.SegmentBasicsWitnesses
open Chan.Defs.Base Chan.Proofs.PenBridge ChanTest.SegmentBasicsWitnesses

def cand5b : List (Pen Int) := pensFromVertsInt .up [0, 2, 1, 4, 2, 4, 1, 4, 4]

theorem cand5b_valid :
    cand5b.IsChain penLinks ∧
    (∀ d', penGeometry d' cand5b) ∧
    (segmentTrace .main cand5b 0).length = 1 ∧
    ((segmentTrace .main cand5b 0).head?.map (·.endedBy.isSome)) = some true := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel⟩
  · show cand5b.IsChain (fun p q => p.stop.pivot = q.start.pivot)
    decide +kernel
  · intro d'
    unfold penGeometry penFits penNear penFar
    cases d' <;> decide +kernel

#print axioms cand5b_valid
