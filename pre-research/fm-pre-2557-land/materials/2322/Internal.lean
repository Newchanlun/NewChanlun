
import Regression
namespace Audit2322
open Chan.Defs Chan.Defs.Alt Chan.Defs.Signal Chan.Defs.Level Chan.Defs.Order Chan.Defs.Center Chan.Defs.Dynamics Chan.Defs.Limits Chan.Proofs.RealEndpoints
set_option maxRecDepth 10000
def irPH : List ℚ := [0,3,0,3,16,20,14,24,16,25]


def irPLegs : List ImpulseLeg :=
  [leg 0 1 (by decide +kernel) (price irPH 0) (price irPH 1),
   leg 1 2 (by decide +kernel) (price irPH 1) (price irPH 2),
   leg 2 3 (by decide +kernel) (price irPH 2) (price irPH 3),
   leg 3 4 (by decide +kernel) (price irPH 3) (price irPH 4),
   leg 4 5 (by decide +kernel) (price irPH 4) (price irPH 5),
   leg 5 6 (by decide +kernel) (price irPH 5) (price irPH 6),
   leg 6 7 (by decide +kernel) (price irPH 6) (price irPH 7),
   leg 7 8 (by decide +kernel) (price irPH 7) (price irPH 8), leg 8 9 (by decide) (price irPH 8) (price irPH 9)]


def irPrev : Center ℚ :=
  ⟨0, (irPLegs[0]).seg, (irPLegs[1]).seg, (irPLegs[2]).seg, [], by decide +kernel, by
    intro s hs; simp at hs⟩


def irZ : Center ℚ :=
  ⟨4, (irPLegs[4]).seg, (irPLegs[5]).seg, (irPLegs[6]).seg, [], by decide +kernel, by
    intro s hs; simp at hs⟩


def irPSteps : List (Seg ℚ) :=
  ((irPLegs).take 8).map (·.seg)


def irPStage : Decomposition ℚ where
  depth := 0
  rule := witnessRule
  steps := irPSteps
  closingDir? := fun i => irPSteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  marks := [0]
  ledger := {
    validMarks := by
      refine ⟨by decide +kernel, by decide +kernel, ?_⟩
      intro j h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl
      decide +kernel
    price := priceTable (irPLegs.take 8)
    legal := by intro p h; simp at h
    completed := []
    aligned := rfl
    centers := [irPrev,irZ]
    chronological := by decide +kernel
    actual := by
      intro z h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      all_goals decide +kernel
    respectsCuts := by
      intro z h j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h hj
      rcases h with rfl | rfl
      all_goals (rcases hj with rfl)
      all_goals decide +kernel
    accounts := by
      intro b hb
      simp at hb
    origin := 0
    originBounded := by decide +kernel
  }


def irPFrame : DivFrame witnessRule 0 irPH where
  stage := irPStage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 8 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := some 8
  boundary := by
    intro j h
    have eq := Option.some.inj h; subst j; exact ⟨by decide +kernel, Or.inl (by decide +kernel)⟩



def irEH : List ℚ := [0,3,0,3,16,20,14,24,16,25,12]


def irELegs : List ImpulseLeg :=
  [leg 0 1 (by decide +kernel) (price irEH 0) (price irEH 1),
   leg 1 2 (by decide +kernel) (price irEH 1) (price irEH 2),
   leg 2 3 (by decide +kernel) (price irEH 2) (price irEH 3),
   leg 3 4 (by decide +kernel) (price irEH 3) (price irEH 4),
   leg 4 5 (by decide +kernel) (price irEH 4) (price irEH 5),
   leg 5 6 (by decide +kernel) (price irEH 5) (price irEH 6),
   leg 6 7 (by decide +kernel) (price irEH 6) (price irEH 7),
   leg 7 8 (by decide +kernel) (price irEH 7) (price irEH 8),
   leg 8 9 (by decide +kernel) (price irEH 8) (price irEH 9),
   leg 9 10 (by decide +kernel) (price irEH 9) (price irEH 10)]


def irZE : Center ℚ :=
  ⟨4, (irELegs[4]).seg, (irELegs[5]).seg, (irELegs[6]).seg, [(irELegs[7]).seg, (irELegs[8]).seg, (irELegs[9]).seg], by decide +kernel, by
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> decide +kernel⟩


def irESteps : List (Seg ℚ) :=
  ((irELegs).take 10).map (·.seg)


def irFinished : Finished irESteps where
  first := 0
  stop := 10
  bounded := by decide +kernel
  centers := [irPrev,irZE]
  inside := by
    intro z h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    all_goals decide +kernel
  ordered := by decide +kernel
  accounted := by
    intro i _ _ hi seed
    change i + 3 ≤ 10 at hi
    have hh : i ≤ 10 - 3 := by omega
    interval_cases i <;> revert seed <;> decide +kernel



def irEStage : Decomposition ℚ where
  depth := 0
  rule := witnessRule
  steps := irESteps
  closingDir? := fun i => irESteps[i]?.map Seg.dir
  closingAtBase := fun _ _ => rfl
  marks := [0,10]
  ledger := {
    validMarks := by
      refine ⟨by decide +kernel, by decide +kernel, ?_⟩
      intro j h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      all_goals decide +kernel
    price := priceTable (irELegs.take 10)
    legal := by intro _ _; rfl
    completed := [irFinished]
    aligned := rfl
    centers := [irPrev,irZE]
    chronological := by decide +kernel
    actual := by
      intro z h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      all_goals decide +kernel
    respectsCuts := by
      intro z h j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h hj
      rcases h with rfl | rfl
      all_goals (rcases hj with rfl | rfl)
      all_goals decide +kernel
    accounts := by
      intro b hb
      simp only [List.mem_singleton] at hb; subst b; rfl
    origin := 0
    originBounded := by decide +kernel
  }


def irEFrame : DivFrame witnessRule 0 irEH where
  stage := irEStage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 10 at i
    fin_cases i <;> decide +kernel
  chronological := by decide +kernel
  opened := none
  boundary := by
    intro j h
    cases h

def irSpec := std 6 7 8 9 (by decide) (by decide) (by decide)
theorem internal_reachable :
    DivGeometry.sameScope irPStage irZ.start irPH.length = [irZ] ∧
    (DivGeometry.consolWindowPair irPFrame irZ.start .up).1 = none ∧
    (DivGeometry.consolWindowPair irPFrame irZ.start .up).2.isSome = true ∧
    DivGeometry.confirmedCase? witnessRule (twoFrames irPH irEH irPFrame irEFrame)
      0 0 irPH [12] .up irSpec .strict = some .internalReversal := by decide +kernel
#print axioms internal_reachable
end Audit2322
