import Audit2597

namespace Audit2597
open Research2597
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Signal Chan.Defs.Level
open Chan.Proofs.CanonicalTower
open ChanTest.Fm2556SmallToBigWitnesses

/-- 共端交替的六段，第一组三段成核，后面从核下回入并触下沿。 -/
def p0 := mkSegQ .up 10 14 10 14 0 1 (by decide) (by decide) (by decide) (by decide)
def p1 := mkSegQ .down 10 14 14 10 1 2 (by decide) (by decide) (by decide) (by decide)
def p2 := mkSegQ .up 10 14 10 14 2 3 (by decide) (by decide) (by decide) (by decide)
def p3 := mkSegQ .down 8 14 14 8 3 4 (by decide) (by decide) (by decide) (by decide)
def phaseBase : AltSeq ℚ := ⟨[p0,p1,p2,p3,o4,o5],by decide⟩
def z : Center ℚ := ⟨0,p0,p1,p2,[],by decide,by simp⟩
def ledger : StageLedger ruleS 0 phaseBase.items [0] where
  validMarks := by decide
  price i := DirectedEndpoints.fromSeg phaseBase.items[i.val]
  legal := by simp
  completed := []
  aligned := rfl
  centers := [z]
  chronological := by decide
  actual := by intro t h; obtain rfl := List.mem_singleton.mp h; decide
  respectsCuts := by intro t ht j hj; obtain rfl := List.mem_singleton.mp ht; obtain rfl := List.mem_singleton.mp hj; decide
  accounts := by simp
  origin := 0
  originBounded := by decide
def certify (xs : List (Seg ℚ)) (ms : List Nat) : Option (StageLedger ruleS 0 xs ms) :=
  if h : xs = phaseBase.items then if m : ms = [0] then some (h ▸ m ▸ ledger) else none else none
def t := emptyTower ruleS .firstSegment phaseBase
theorem extractedPhase :
    ValidDecomp t = true ∧
    (Decomposition.ofTowerStage? t 0 certify).any (fun d =>
      phaseAt d 2 == some .transition && phaseAt d 3 == some .oscillation &&
      oscillationPoint d .up 6 &&
      secondStrengthCore cfgC4b d alwaysFalseJudge alwaysFalseConsol none .up 6 == some .intermediate &&
      secondStrengthCore cfgC5b d alwaysFalseJudge alwaysFalseConsol none .up 6 == some .intermediate) = true := by
  decide +kernel
#print axioms extractedPhase
end Audit2597
