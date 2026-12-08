import Fm40cStmts
import ChanTest.Closeout2322Regressions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open Chan.Defs.Alt Chan.Defs.Dynamics
open Chan.Proofs.ForceSpecBasics
open ChanTest.Closeout2322Regressions

namespace IndependentOnline

def hinge (x : ℚ) : ℚ := x + 7 * max (x - 10) 0

theorem hinge_increasing : StrictMono hinge := fun _ _ h =>
  add_lt_add_of_lt_of_le h
    (mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_right h.le 10) le_rfl) (by linarith))

def warped := w13aH.map hinge

def warpedFrame : DivFrame witnessRule 0 warped where
  stage := w13aAStage
  atRule := rfl
  atDepth := rfl
  observed := by
    intro i
    change Fin 4 at i
    fin_cases i <;> decide +kernel
  chronological := w13aAFrame.chronological
  opened := some 4
  boundary := by
    intro j hj
    have eq := Option.some.inj hj
    subst j
    exact ⟨by decide +kernel, Or.inl (by decide +kernel)⟩

def spec : ForceSpec :=
  ⟨(std 0 1 4 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)).window,
    pricePotential, .endpointDiff, .interiorOnly⟩

def both := twoFrames w13aH warped w13aAFrame warpedFrame

theorem observed_entry_can_flip_online :
    StrictMono hinge ∧ hinge 10 - hinge 9 = 1 ∧ hinge 11 - hinge 10 = 8 ∧
    warped = [0,10,6,9,7,18] ∧
    DivGeometry.consolWindowPair w13aAFrame 0 .up =
      DivGeometry.consolWindowPair warpedFrame 0 .up ∧
    [evalForce spec w13aH .up .earlier, evalForce spec w13aH .up .later,
     evalForce spec warped .up .earlier, evalForce spec warped .up .later] =
      [some 10,some 4,some 10,some 11] ∧
    ConsolDivEntry witnessRule both 0 0 w13aH .up spec .strict = true ∧
    ConsolDivEntry witnessRule both 0 0 warped .up spec .strict = false ∧
    DivOnline witnessRule both 0 0 w13aH .up spec .strict = true ∧
    DivOnline witnessRule both 0 0 warped .up spec .strict = false :=
  ⟨hinge_increasing, by decide +kernel⟩

#print axioms observed_entry_can_flip_online

end IndependentOnline
