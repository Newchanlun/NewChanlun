module

public import Chan.Proofs.ForceSpecBasics
public import ChanTest.Closeout2322Regressions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section

namespace ChanTest.ForceSpecOnlineWitness

open Chan.Defs.Alt Chan.Defs.Dynamics
open Chan.Proofs.ForceSpecBasics
open ChanTest.Closeout2322Regressions

/-- 手给的换价函数：10 以下不变，10 以上斜率为 8。 -/
def hinge (x : ℚ) : ℚ := x + 7 * max (x - 10) 0

/-- `hinge` 严格单调。 -/
theorem hinge_increasing : StrictMono hinge := fun _ _ h =>
  add_lt_add_of_lt_of_le h
    (mul_le_mul_of_nonneg_left (max_le_max (sub_le_sub_right h.le 10) le_rfl) (by linarith))

/-- 判例价格列 `w13aH` 逐项经 `hinge` 换价后的价格列。 -/
def warped := w13aH.map hinge

/-- 换价后价格列上的手给帧，段表与原帧相同，观察证明逐项由内核核对。 -/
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

/-- 手给的力度配方：恒等势、端点差读法、只取窗内。 -/
def spec : ForceSpec :=
  ⟨(std 0 1 4 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)).window,
    pricePotential, .endpointDiff, .interiorOnly⟩

/-- 把原价格列与换价后价格列各自的手给帧并成一个分析接口。 -/
def both := twoFrames w13aH warped w13aAFrame warpedFrame

/-- 在这组手给的价格列、帧与配方上：`hinge` 严格单调且在 10 两侧斜率不同；换价前后盘整比较窗相同；
前后两窗的力度读数由 10、4 变为 10、11；严格档下 `ConsolDivEntry` 与 `DivOnline` 在原价格列上为真，在换价后为假。 -/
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

end ChanTest.ForceSpecOnlineWitness
end
