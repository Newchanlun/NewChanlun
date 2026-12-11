import Formal
import Chan.Audit.Cases.Fm82BottomThirdSell
import ChanDyn.Thrust

namespace Q1aReview
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Signal
open Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry
open Chan.Audit.Separation.Fm82SecondBuy
open Chan.Audit.Cases.Fm82BottomThirdSell (oldView oldCenter)
open WF3RFm42Recipe

theorem empty_is_zero :
    Chan.Proofs.ForceSpecBasics.scheduledSpeedPotential (fun _ => none) =
      (⟨fun _ _ => 0⟩ : CausalPotential) := rfl

theorem all_five (k : ReadingKind) (e : EndpointConv) (w : ForceWindow) :
    ReadingShiftInvariant ⟨zeroPot,k,e⟩ ∧ PositiveAffineEquiv ⟨zeroPot,k,e⟩ ∧
    ReadingMirrorSymmetric ((⟨zeroPot,k,e⟩ : ForceRecipe).atWindow w) ∧
    PosHomogeneous zeroPot ∧ MirrorAntiSym zeroPot :=
  ⟨zeroRecipe_shift k e, zeroRecipe_posAffine k e, zeroRecipe_mirror k e w,
   zeroPot_posHom, zeroPot_mirror⟩

theorem bounds (r : ForceRecipe) (m : ForceCompareMode) (h : List ℚ)
    (d : Decomposition ℚ) (z : Center ℚ) (i j : Nat) :
    divJudge {r with potential := zeroPot} .strict h d z i j = false ∧
    (divJudge r m h d z i j = true →
     divJudge {r with potential := zeroPot} .nonStrict h d z i j = true) :=
  ⟨divJudge_zero_strict r.reading r.endpoint h d z i j, divJudge_le_zero_nonStrict r m h d z i j⟩

abbrev h := history .higherRetest
abbrev d := turnStage .higherRetest
abbrev z := lastCenter .higherRetest
abbrev zr : ForceRecipe := {amplitude with potential := zeroPot}
abbrev window? : Option ForceWindow := do
  let seg ← d.steps[7]?
  trendWindowOfDecomp? d (firstCenter .higherRetest) z seg.source

/-- 与 divJudge 的离开段终点相同：7 号段止于底层下标 8，故输入 9 个价格。 -/
def readings (r : ForceRecipe) (past : List ℚ) : Option ℚ × Option ℚ :=
  (window?.bind fun w => evalForce (r.atWindow w) past .down .earlier,
   window?.bind fun w => evalForce (r.atWindow w) past .down .later)

/-- 同一手给局部账本、历史、末枢和 (3,7)；真实判弱与只因零相等而通过分开。 -/
theorem same_input :
    (d.steps[7]?.map (·.source.last)) = some 8 ∧
    d.closingDir? 7 = some .down ∧
    (window?.map fun w => (w.earlier.first,w.earlier.last,w.later.first,w.later.last)) =
      some (3,4,7,8) ∧
    readings amplitude (h.take 9) = (some 10,some 5) ∧
    readings zr (h.take 9) = (some 0,some 0) ∧
    divJudge amplitude .strict h d z 3 7 = true ∧
    divJudge zr .strict h d z 3 7 = false ∧ divJudge zr .nonStrict h d z 3 7 = true := by
  decide +kernel

/-- 保持同读法和端点，原配方的非严格真集也可能是零势非严格真集的真子集。 -/
theorem inclusion_not_equality :
    let p := {amplitude with endpoint := EndpointConv.fromRest}
    let q := {p with potential := zeroPot}
    readings p (h.take 9) = (some (-18), some (-14)) ∧
    readings q (h.take 9) = (some 0, some 0) ∧
    divJudge p .nonStrict h d z 3 7 = false ∧ divJudge q .nonStrict h d z 3 7 = true := by
  decide +kernel

/-- 截短一价缺晚窗读数；旧视角仅一座枢，趋势比较缺前枢，却确有结构三卖。 -/
theorem missing_and_third :
    readings zr (h.take 8) = (some 0,none) ∧
    (window?.map (fun w => forceWeaker .nonStrict (zr.atWindow w) (h.take 8) .down)) = some false ∧
    divJudge zr .nonStrict (h.take 8) d z 3 7 = false ∧
    (oldView.ledger.centers.takeWhile (fun p => decide (p.start < oldCenter.start))).getLast? = none ∧
    divJudge zr .nonStrict h oldView oldCenter 3 8 = false ∧
    firstPoint oldView (divJudge zr .strict h) .down 9 = false ∧
    thirdPoint oldView .down 9 = true := by
  decide +kernel

/-- 仅消去不可满足的判弱前提。无论给哪个模型和期限，都不产生越沿步见证。 -/
theorem g3_strict_vacuous (k : ReadingKind) (e : EndpointConv) (w : ForceWindow)
    (past : List ℚ) (side : Dir) (model : ChanDyn.ThrustModel) (start deadline : Nat) :
    forceWeaker .strict ((⟨zeroPot,k,e⟩ : ForceRecipe).atWindow w) past side = true →
      ChanDyn.BoundedCrossingReturn model start deadline := by
  rw [forceWeaker_strict_zeroPot _ rfl]
  intro impossible
  cases impossible

#print axioms empty_is_zero
#print axioms all_five
#print axioms bounds
#print axioms same_input
#print axioms inclusion_not_equality
#print axioms missing_and_third
#print axioms g3_strict_vacuous
end Q1aReview
