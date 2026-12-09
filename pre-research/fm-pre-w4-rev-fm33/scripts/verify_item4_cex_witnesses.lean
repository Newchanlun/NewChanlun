import Chan.Proofs.SegmentBasics
import ChanTest.SegmentBasicsWitnesses

open Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Path
open Chan.Proofs.PenBridge Chan.Proofs.SegmentBasics ChanTest.SegmentBasicsWitnesses

-- Re-include the exact 5 closed witnesses from Fm33CexWitnesses.lean (without modifying statements)
namespace RevCexCheck

def zeroLenPens : List (Pen Int) := pensFromVertsInt .down [3, 3, 3, 2, 3, 2, 2, 2]

theorem cex_5b_nonmain_last_confirmed :
    zeroLenPens.IsChain penLinks ∧
    (∀ d', penGeometry d' zeroLenPens) ∧
    ((segmentTrace ⟨.anyThreePens, .eachTurningPoint⟩ zeroLenPens 0).getLast?.map
      (·.endedBy.isSome)) = some true ∧
    ((segmentTrace ⟨.anyThreePens, .extremeVertex⟩ zeroLenPens 0).getLast?.map
      (·.endedBy.isSome)) = some true ∧
    ((segmentTrace .main zeroLenPens 0).getLast?.map (·.endedBy.isSome)) ≠ some true := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · show zeroLenPens.IsChain (fun p q => p.stop.pivot = q.start.pivot)
    decide +kernel
  · intro d'
    unfold penGeometry penFits penNear penFar
    cases d' <;> decide +kernel

def latticeVerts (j : Nat) : List Int :=
  [0, 2, 1, 7, 3] ++ (List.replicate j [7, 1, 5, 3]).flatten ++ [7, 1]

theorem cex_item3_lattice_pending_stack_grows :
    let ok (j n : Nat) :=
      let ps := pensFromVertsInt .up (latticeVerts j)
      let before := ps.take 3
      let after := ps.drop 3
      (ps.all fun p => decide ((0 : Int) ≤ p.range.lo ∧ p.range.hi ≤ 7)) &&
      (match (stdFeatureSeq .up (featureSeq .up before)).getLast?, after with
       | some l, f :: rest =>
         decide (hasFeatureGap l ⟨f.range, ⟨3, 3, Nat.le_refl _⟩⟩) &&
         rest.all (fun p => !advances .up f.start.pivot.extreme p.stop.pivot.extreme)
       | _, _ => false) &&
      allCfgs.all (fun cfg => segmentBreak cfg .up before after == none) &&
      ((fm33Case2SecondStack .up after).length == n)
    ok 1 3 = true ∧ ok 4 9 = true ∧ ok 8 17 = true := by
  decide +kernel

theorem cex_item7_ordinal_and_count_artifacts :
    let m := mkMergedPtsInt compactConfirmedRaw27
    let rw := mkRawPtsInt compactConfirmedRaw27
    fm33MergedConfirmedCount .main oldPenRule .preferEarlier 0 (m.take (0 + 0 + 1)) 0 = 0 ∧
    fm33MergedConfirmedCount .main oldPenRule .preferEarlier 0 m 0 = 1 ∧
    (fm33MergedConfirmedNth .main oldPenRule .preferEarlier 0 (m.take (0 + 0 + 1)) 0).isNone = true ∧
    (fm33MergedConfirmedNth .main oldPenRule .preferEarlier 0 m 0).isSome = true ∧
    (fm33RawBaseSegAt ⟨.up⟩ oldPenRule 0 .main (rw.take (0 + 0 + 1)) 0).isNone = true ∧
    (fm33RawBaseSegAt ⟨.up⟩ oldPenRule 0 .main rw 0).isSome = true := by
  decide +kernel

def latencyVerts (j : Nat) : List Int := [0, 2, 1, 4] ++ (List.replicate j [2, 4]).flatten ++ [2, 4, 1]

theorem cex_item7_end_indexed_latency :
    let readEnd (h : List (Pen Int)) := ((segmentTrace .main h 0).filter fun s =>
      s.endedBy.isSome && s.firstPen + 3 + s.more.length == 3).length
    let ok (j : Nat) :=
      let ps := pensFromVertsInt .up (latencyVerts j)
      (ps.all fun p => decide (p.range.lo < p.range.hi)) &&
      readEnd (ps.take (ps.length - 1)) == 0 && readEnd ps == 1 &&
      ((fm33ConfirmedWithClock ps 0).map Prod.snd == [ps.length - 1])
    ok 0 = true ∧ ok 1 = true ∧ ok 3 = true ∧ ok 6 = true := by
  decide +kernel

theorem cex_item4a_other_start_pairs :
    let ps := pensFromVertsInt .up ((List.replicate 8 [0, 1, 0, 2, 1, 2]).flatten ++ [0])
    let cuts (st : Nat) := ((segmentTrace .main ps st).filter fun s => s.endedBy.isSome).map
      fun s => s.firstPen + 3 + s.more.length
    ((cuts 0).filter (· ≥ 15) == (cuts 4).filter (· ≥ 15)) &&
    (cuts 4).contains 15 && (cuts 0).contains 15 &&
    (cuts 0).all (fun c => !(cuts 2).contains c) &&
    (cuts 0).all (fun c => !(cuts 6).contains c) = true := by
  decide +kernel

#print axioms cex_5b_nonmain_last_confirmed
#print axioms cex_item3_lattice_pending_stack_grows
#print axioms cex_item7_ordinal_and_count_artifacts
#print axioms cex_item7_end_indexed_latency
#print axioms cex_item4a_other_start_pairs

end RevCexCheck
