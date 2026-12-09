import Chan.Proofs.SegmentBasics
import ChanTest.SegmentBasicsWitnesses

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path
open Chan.Proofs.PenBridge Chan.Proofs.SegmentBasics ChanTest.SegmentBasicsWitnesses

namespace RevCexExtras

def latticeVerts (j : Nat) : List Int :=
  [0, 2, 1, 7, 3] ++ (List.replicate j [7, 1, 5, 3]).flatten ++ [7, 1]

def latencyVerts (j : Nat) : List Int :=
  [0, 2, 1, 4] ++ (List.replicate j [2, 4]).flatten ++ [2, 4, 1]

theorem extra_checks_on_cex_witnesses :
    -- 1. latticeVerts j=1,4,8: full entry guards, strict positive width, bottom fractal present, first stack length 1
    ([1, 4, 8].all fun j =>
      let ps := pensFromVertsInt .up (latticeVerts j)
      let before := ps.take 3
      let after := ps.drop 3
      let st := fm33Case2SecondStack .up after
      let bars := st.map FeatureElem.range
      let hasBotFrac := (List.range bars.length).any fun i =>
        if h : i + 2 < bars.length then
          classifyTriple bars[i] bars[i+1] bars[i+2] == some .bottom
        else false
      let firstLen :=
        match after with
        | f :: rest =>
          (rest.foldl (fun u p => if p.dir != .up then pushFeature .up ⟨p.range, ⟨0, 0, Nat.le_refl _⟩⟩ u else u)
            [⟨f.range, ⟨3, 3, Nat.le_refl _⟩⟩]).length
        | [] => 0
      (ps.all fun p => decide (p.range.lo < p.range.hi)) &&
      (segmentOfPens 0 none before).isSome &&
      (match (stdFeatureSeq .up (featureSeq .up before)).getLast?, after with
       | some l, f :: s :: t :: _ =>
         f.dir == .down && s.dir == .up && t.dir == .down &&
         decide (overlapsList f.range [s.range, t.range]) &&
         advances .up l.range.hi f.start.pivot.extreme
       | _, _ => false) &&
      hasBotFrac && (firstLen == 1)) = true ∧
    -- 2. latencyVerts j=0,1,3,6: agrees with fm33PenConfirmedEndingAt 0
    ([0, 1, 3, 6].all fun j =>
      let ps := pensFromVertsInt .up (latencyVerts j)
      (fm33PenConfirmedEndingAt 0 (ps.take (ps.length - 1)) 3).isEmpty &&
      (fm33PenConfirmedEndingAt 0 ps 3).length == 1) = true ∧
    -- 3. 8-period wave: starts 0, 2, 4, 6 all have dir .up
    (let ps := pensFromVertsInt .up ((List.replicate 8 [0, 1, 0, 2, 1, 2]).flatten ++ [0])
     [0, 2, 4, 6].all fun st => ps[st]?.map Pen.dir == some .up) = true := by
  decide +kernel

theorem latencyVerts_chain_and_geom :
    ∀ j ∈ [0, 1, 3, 6],
      let ps := pensFromVertsInt .up (latencyVerts j)
      ps.IsChain penLinks ∧ (∀ d', penGeometry d' ps) := by
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_⟩ <;>
    first
    | (show (pensFromVertsInt .up (latencyVerts _)).IsChain (fun p q => p.stop.pivot = q.start.pivot); decide +kernel)
    | (intro d'; unfold penGeometry penFits penNear penFar; cases d' <;> decide +kernel)

#print axioms extra_checks_on_cex_witnesses
#print axioms latencyVerts_chain_and_geom

end RevCexExtras
