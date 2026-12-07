import Research2555.Cases
import Probe
namespace Audit2555.More
open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Signal
open Research2555 Research2555.Structure Research2555.Reachability Audit2555
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
def small (P : Type) [LinearOrder P] (s : Seg P) : Decomposition P :=
 let xs := [s]
 let l : StageLedger noCapRule 0 xs [0] := {
  validMarks := by simp
  price := fun i => DirectedEndpoints.fromSeg xs[i.val]
  legal := by simp
  completed := []
  aligned := by simp
  centers := []
  chronological := by simp
  actual := by simp
  respectsCuts := by simp
  accounts := by simp
  origin := 0
  originBounded := Nat.zero_le _ }
 ⟨0,noCapRule,xs,[0],l,fun i => xs[i]?.map Seg.dir,by simp⟩
theorem biasNotMirror :
 ¬ ReaderMirrorEquiv (readPriceBiasUp (P := Int)) (readPriceBiasUp (P := OrderDual Int)) := by
 let a := small Int flatSeg
 let b := small (OrderDual Int) (dualSeg flatSeg)
 have h : IsDualDecomp a b := by
   refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
   intro i; cases i <;> rfl
 intro he
 have hh := he a b h 0
 exact (by decide : readPriceBiasUp b 0 ≠ (readPriceBiasUp a 0).map Dir.flip) hh
theorem netMirror {P : Type} [LinearOrder P] {d : Decomposition P} {dd : Decomposition (OrderDual P)}
 (h : IsDualDecomp d dd) (i j : Nat) : net dd i j = (net d i j).map Dir.flip := by
 unfold net
 rw [h.stepsEq]
 by_cases hij : i < j
 · cases ha : d.steps[i]? with
   | none => simp [hij,List.getElem?_map,ha]
   | some a =>
     cases hb : d.steps[j-1]? with
     | none => simp [hij,List.getElem?_map,ha,hb]
     | some b =>
       rcases lt_trichotomy a.entry b.exit with H|H|H
       · simp [hij,List.getElem?_map,ha,hb,dualSeg,OrderDual.toDual_lt_toDual,H,not_lt_of_gt H,Dir.flip]
       · simp [hij,List.getElem?_map,ha,hb,dualSeg,H]
       · simp [hij,List.getElem?_map,ha,hb,dualSeg,OrderDual.toDual_lt_toDual,H,not_lt_of_gt H,Dir.flip]
 · simp [hij]
#print axioms biasNotMirror
#print axioms netMirror
end Audit2555.More
