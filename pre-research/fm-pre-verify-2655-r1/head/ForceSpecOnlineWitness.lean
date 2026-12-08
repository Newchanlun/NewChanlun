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

/-- 将手给的价格列 `w13aH` 逐项经 `hinge` 换价。 -/
def warped := w13aH.map hinge

/-- 换价后价格列的手给帧。使用手给规则 `witnessRule`，复用原帧的分解与时序，待定段仍从下标 4 开始。 -/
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

/-- 手给的力度配置：无锚的前后闭窗分别为 `[0,1]` 和 `[4,5]`，使用恒等势、端点差与仅窗内起算。 -/
def spec : ForceSpec :=
  ⟨(std 0 1 4 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)).window,
    pricePotential, .endpointDiff, .interiorOnly⟩

/-- 仅在深度为 0 且价格列等于 `w13aH` 或 `warped` 时，返回对应的手给帧；其他输入无帧。 -/
def both := twoFrames w13aH warped w13aAFrame warpedFrame

/-- 在手给规则、价格列、帧与力度配置上，`hinge` 严格单调，从 9 到 10 的换价增量为 1，从 10 到 11 的换价增量为 8。
在深度与起点下标均为 0、方向向上时，换价前后盘整比较窗对的返回值相等；前后窗的力度读数由 10、4 变为 10、11；
严格档的 `ConsolDivEntry` 与 `DivOnline` 均由真变假。 -/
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
