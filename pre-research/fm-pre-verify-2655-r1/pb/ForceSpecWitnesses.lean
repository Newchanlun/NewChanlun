module

public import Chan.Proofs.ForceSpecBasics
public import ChanTest.StructImpulseWitnesses

@[expose] public section

namespace ChanTest.ForceSpecWitnesses

open Chan.Defs.Alt Chan.Defs.Dynamics Chan.Defs.Signal
open Chan.Proofs.ForceSpecBasics Chan.Proofs.StructImpulseBasics Chan.Proofs.InterfaceLaws
open ChanTest.StructImpulseWitnesses (leg)

def win (i j : Nat) (h : i ≤ j) : ForceWindow :=
  ⟨⟨i,j,h⟩, ⟨j,j,Nat.le_refl j⟩, none, Nat.le_refl j⟩
def point : ForceWindow := win 0 0 (by decide)
def pair : ForceWindow := win 0 1 (by decide)
def second : ForceWindow := win 1 1 (by decide)
def twoLegs : ForceWindow := ⟨⟨0,1,by decide⟩, ⟨2,3,by decide⟩, none, by decide⟩
def priceSpec : ForceSpec := ForceRecipe.atWindow ⟨pricePotential, .endpointDiff, .interiorOnly⟩ twoLegs

private theorem refute {P Q : Prop} (use : P → Q) (fail : ¬ Q) : ¬ P :=
  fun p => fail (use p)


/-- 恒等势从静止读取单点窗，平移前后端点差分别为一和二。 -/
theorem price_rest_singleton_shift_values :
    let spec := ForceRecipe.atWindow ⟨pricePotential, .endpointDiff, .fromRest⟩ point
    evalForce spec [1] .up .earlier = some 1 ∧ evalForce spec [2] .up .earlier = some 2 := by
  decide +kernel

/-- 以合法闭窗和整体平移一单位否定该配方的平移不变。 -/
theorem price_endpointDiff_fromRest_not_shift : ¬ ReadingShiftInvariant ⟨pricePotential, .endpointDiff, .fromRest⟩ :=
  refute (fun h => h point [1] .up .earlier 1) (by decide +kernel)

/-- 取正比例一与平移一单位，否定该配方的正仿射等变。 -/
theorem price_endpointDiff_fromRest_not_posAffine : ¬ PositiveAffineEquiv ⟨pricePotential, .endpointDiff, .fromRest⟩ :=
  refute (fun h => h point 1 1 (by decide +kernel) [1] .up .earlier) (by decide +kernel)

/-- 以合法闭窗和整体平移一单位否定该配方的平移不变。 -/
theorem price_posVar_fromRest_not_shift : ¬ ReadingShiftInvariant ⟨pricePotential, .posVar, .fromRest⟩ :=
  refute (fun h => h point [1] .up .earlier 1) (by decide +kernel)

/-- 取正比例一与平移一单位，否定该配方的正仿射等变。 -/
theorem price_posVar_fromRest_not_posAffine : ¬ PositiveAffineEquiv ⟨pricePotential, .posVar, .fromRest⟩ :=
  refute (fun h => h point 1 1 (by decide +kernel) [1] .up .earlier) (by decide +kernel)

/-- 以合法闭窗和整体平移一单位否定该配方的平移不变。 -/
theorem clip_endpointDiff_interiorOnly_not_shift : ¬ ReadingShiftInvariant ⟨clippedPotential, .endpointDiff, .interiorOnly⟩ :=
  refute (fun h => h pair [-2, 0] .up .earlier 1) (by decide +kernel)

/-- 取正比例一与平移一单位，否定该配方的正仿射等变。 -/
theorem clip_endpointDiff_interiorOnly_not_posAffine : ¬ PositiveAffineEquiv ⟨clippedPotential, .endpointDiff, .interiorOnly⟩ :=
  refute (fun h => h pair 1 1 (by decide +kernel) [-2, 0] .up .earlier) (by decide +kernel)

/-- 在给定闭窗，同时反号并翻转方向后，裁剪势的读数不同。 -/
theorem clip_endpointDiff_interiorOnly_not_mirror :
    ¬ ReadingMirrorSymmetric (ForceRecipe.atWindow ⟨clippedPotential, .endpointDiff, .interiorOnly⟩ pair) :=
  refute (fun h => h [-2, -1] .up .earlier) (by decide +kernel)

/-- 以合法闭窗和整体平移一单位否定该配方的平移不变。 -/
theorem clip_endpointDiff_withPredecessor_not_shift : ¬ ReadingShiftInvariant ⟨clippedPotential, .endpointDiff, .withPredecessor⟩ :=
  refute (fun h => h second [-2, 0] .up .earlier 1) (by decide +kernel)

/-- 取正比例一与平移一单位，否定该配方的正仿射等变。 -/
theorem clip_endpointDiff_withPredecessor_not_posAffine : ¬ PositiveAffineEquiv ⟨clippedPotential, .endpointDiff, .withPredecessor⟩ :=
  refute (fun h => h second 1 1 (by decide +kernel) [-2, 0] .up .earlier) (by decide +kernel)

/-- 在给定闭窗，同时反号并翻转方向后，裁剪势的读数不同。 -/
theorem clip_endpointDiff_withPredecessor_not_mirror :
    ¬ ReadingMirrorSymmetric (ForceRecipe.atWindow ⟨clippedPotential, .endpointDiff, .withPredecessor⟩ second) :=
  refute (fun h => h [-2, -1] .up .earlier) (by decide +kernel)

/-- 以合法闭窗和整体平移一单位否定该配方的平移不变。 -/
theorem clip_endpointDiff_fromRest_not_shift : ¬ ReadingShiftInvariant ⟨clippedPotential, .endpointDiff, .fromRest⟩ :=
  refute (fun h => h point [0] .up .earlier 1) (by decide +kernel)

/-- 取正比例一与平移一单位，否定该配方的正仿射等变。 -/
theorem clip_endpointDiff_fromRest_not_posAffine : ¬ PositiveAffineEquiv ⟨clippedPotential, .endpointDiff, .fromRest⟩ :=
  refute (fun h => h point 1 1 (by decide +kernel) [0] .up .earlier) (by decide +kernel)

/-- 在给定闭窗，同时反号并翻转方向后，裁剪势的读数不同。 -/
theorem clip_endpointDiff_fromRest_not_mirror :
    ¬ ReadingMirrorSymmetric (ForceRecipe.atWindow ⟨clippedPotential, .endpointDiff, .fromRest⟩ point) :=
  refute (fun h => h [1] .up .earlier) (by decide +kernel)

/-- 以合法闭窗和整体平移一单位否定该配方的平移不变。 -/
theorem clip_posVar_interiorOnly_not_shift : ¬ ReadingShiftInvariant ⟨clippedPotential, .posVar, .interiorOnly⟩ :=
  refute (fun h => h pair [-2, 0] .up .earlier 1) (by decide +kernel)

/-- 取正比例一与平移一单位，否定该配方的正仿射等变。 -/
theorem clip_posVar_interiorOnly_not_posAffine : ¬ PositiveAffineEquiv ⟨clippedPotential, .posVar, .interiorOnly⟩ :=
  refute (fun h => h pair 1 1 (by decide +kernel) [-2, 0] .up .earlier) (by decide +kernel)

/-- 在给定闭窗，同时反号并翻转方向后，裁剪势的读数不同。 -/
theorem clip_posVar_interiorOnly_not_mirror :
    ¬ ReadingMirrorSymmetric (ForceRecipe.atWindow ⟨clippedPotential, .posVar, .interiorOnly⟩ pair) :=
  refute (fun h => h [-2, -1] .up .earlier) (by decide +kernel)

/-- 以合法闭窗和整体平移一单位否定该配方的平移不变。 -/
theorem clip_posVar_withPredecessor_not_shift : ¬ ReadingShiftInvariant ⟨clippedPotential, .posVar, .withPredecessor⟩ :=
  refute (fun h => h second [-2, 0] .up .earlier 1) (by decide +kernel)

/-- 取正比例一与平移一单位，否定该配方的正仿射等变。 -/
theorem clip_posVar_withPredecessor_not_posAffine : ¬ PositiveAffineEquiv ⟨clippedPotential, .posVar, .withPredecessor⟩ :=
  refute (fun h => h second 1 1 (by decide +kernel) [-2, 0] .up .earlier) (by decide +kernel)

/-- 在给定闭窗，同时反号并翻转方向后，裁剪势的读数不同。 -/
theorem clip_posVar_withPredecessor_not_mirror :
    ¬ ReadingMirrorSymmetric (ForceRecipe.atWindow ⟨clippedPotential, .posVar, .withPredecessor⟩ second) :=
  refute (fun h => h [-2, -1] .up .earlier) (by decide +kernel)

/-- 以合法闭窗和整体平移一单位否定该配方的平移不变。 -/
theorem clip_posVar_fromRest_not_shift : ¬ ReadingShiftInvariant ⟨clippedPotential, .posVar, .fromRest⟩ :=
  refute (fun h => h point [0] .up .earlier 1) (by decide +kernel)

/-- 取正比例一与平移一单位，否定该配方的正仿射等变。 -/
theorem clip_posVar_fromRest_not_posAffine : ¬ PositiveAffineEquiv ⟨clippedPotential, .posVar, .fromRest⟩ :=
  refute (fun h => h point 1 1 (by decide +kernel) [0] .up .earlier) (by decide +kernel)

/-- 在给定闭窗，同时反号并翻转方向后，裁剪势的读数不同。 -/
theorem clip_posVar_fromRest_not_mirror :
    ¬ ReadingMirrorSymmetric (ForceRecipe.atWindow ⟨clippedPotential, .posVar, .fromRest⟩ point) :=
  refute (fun h => h [1] .up .earlier) (by decide +kernel)

/-- 固定跨度上的恒等势，两种非静止起算有有效读数，并保留缺前驱的无值。 -/
theorem nonrest_affine_premises :
    let a := ForceRecipe.atWindow ⟨pricePotential, .endpointDiff, .interiorOnly⟩ pair
    let b := ForceRecipe.atWindow ⟨pricePotential, .posVar, .withPredecessor⟩ second
    EndpointConv.interiorOnly ≠ .fromRest ∧ EndpointConv.withPredecessor ≠ .fromRest ∧
    (0 : ℚ) < 2 ∧
    [evalForce a [2,5] .up .earlier, evalForce a [5,11] .up .earlier,
     evalForce b [2,5] .up .earlier, evalForce b [5,11] .up .earlier,
     evalForce (ForceRecipe.atWindow ⟨pricePotential, .posVar, .withPredecessor⟩ point)
       [2,5] .up .earlier] = [some 3, some 6, some 3, some 6, none] := by
  decide +kernel

/-- 结构窗速度为负一和三，真实前驱速度为二；固定时刻表从同一原始历史读出这三段。 -/
theorem scheduled_speed_matches_three_structural_origins :
    let h : List ℚ := [0,2,4,3,6,9]
    let schedule : Nat → Option (Nat × Nat) := fun t =>
      if t < 2 then none else if t = 2 then some (0,2)
      else if t < 5 then some (2,3) else some (3,5)
    let p := leg 0 2 (by decide) 0 4
    let x := leg 2 3 (by decide) 4 3
    let y := leg 3 5 (by decide) 3 9
    let w : ImpulseWindow := ⟨x,[y],by decide +kernel⟩
    let adj : p.followedBy w.first := by decide +kernel
    [ReadingKind.endpointDiff, .posVar].map (fun k =>
      [EndpointConv.interiorOnly, .withPredecessor, .fromRest].map (fun e =>
        evalForce (ForceRecipe.atWindow ⟨scheduledSpeedPotential schedule,k,e⟩
          (win 3 5 (by decide))) h .up .earlier)) =
    [ReadingKind.endpointDiff, .posVar].map (fun k =>
      [some (impulseIn k .up w), some (impulsePre k .up p w adj), some (impulseZero k .up 0 w)]) ∧
    [impulseIn .endpointDiff .up w, impulsePre .endpointDiff .up p w adj,
     impulseZero .endpointDiff .up 0 w, impulseIn .posVar .up w,
     impulsePre .posVar .up p w adj, impulseZero .posVar .up 0 w] = [4,1,3,4,4,4] := by
  decide +kernel

/-- 两窗有读数且后窗严格较弱的实例，同时满足非严格档。 -/
theorem strict_premise_and_nonStrict :
    forceWeaker .strict priceSpec [0,3,4,6] .up = true ∧
    forceWeaker .nonStrict priceSpec [0,3,4,6] .up = true := by
  decide +kernel

/-- 两窗端点差相等时仅非严格档通过，反向蕴含失败。 -/
theorem nonStrict_not_strict :
    forceWeaker .nonStrict priceSpec [0,2,4,6] .up = true ∧
    forceWeaker .strict priceSpec [0,2,4,6] .up = false := by
  decide +kernel

def hinge (x : ℚ) : ℚ := x + max (x - 3) 0

theorem hinge_strictMono : StrictMono hinge :=
  fun _ _ h => add_lt_add_of_lt_of_le h (max_le_max (sub_le_sub_right h.le 3) le_rfl)

/-- 阈值三两侧的等长步分别映成一和二。换价严格保序，创新极值和推进仍为真，
但前后端点差从二和二分之三换成二和三，严格背驰窗门由真翻假。 -/
theorem nonaffine_flips_strict_passes :
    StrictMono hinge ∧
    hinge 2 - hinge 1 = 1 ∧ hinge 5 - hinge 4 = 2 ∧
    let h : List ℚ := [0,2,4,11/2]
    let g := h.map hinge
    DivGeometry.bounds? h twoLegs.later = some (4,11/2) ∧
    DivGeometry.bounds? g twoLegs.later = some (5,8) ∧
    DivGeometry.progresses h twoLegs.later .up = true ∧
    DivGeometry.progresses g twoLegs.later .up = true ∧
    MakesNewExtreme h .up twoLegs.earlier twoLegs.later = true ∧
    MakesNewExtreme g .up twoLegs.earlier twoLegs.later = true ∧
    [evalForce priceSpec h .up .earlier, evalForce priceSpec h .up .later,
     evalForce priceSpec g .up .earlier, evalForce priceSpec g .up .later] =
      [some 2, some (3/2), some 2, some 3] ∧
    forceWeaker .strict priceSpec h .up = true ∧ forceWeaker .strict priceSpec g .up = false ∧
    DivGeometry.passes .strict priceSpec h .up twoLegs = true ∧
    DivGeometry.passes .strict priceSpec g .up twoLegs = false :=
  ⟨hinge_strictMono, by decide +kernel⟩

def recipes : List ForceRecipe :=
  [pricePotential, unitSpeedPotential, clippedPotential].flatMap fun p =>
    [ReadingKind.endpointDiff, .posVar].flatMap fun k =>
      [EndpointConv.interiorOnly, .withPredecessor, .fromRest].map fun e => ⟨p,k,e⟩

def signature (r : ForceRecipe) : List (Option ℚ) :=
  [evalForce (r.atWindow (win 1 3 (by decide))) [-2,1,2,-2] .up .earlier,
   evalForce (r.atWindow (win 2 3 (by decide))) [-2,1,-1,-2] .down .earlier,
   evalForce (r.atWindow point) [1] .up .earlier]

def finiteSeparated (a b : List (Option ℚ)) : Bool :=
  (a.zip b).any fun (x,y) =>
    match x,y with
    | some p, some q => decide (p ≠ q)
    | _, _ => false

/-- 十八个具体配方两两能分离，而且每一对的分离输入都让双方同时有读数。 -/
theorem eighteen_recipes_separate_on_defined_readings :
    (recipes.map signature).length = 18 ∧
    (recipes.map signature).Pairwise (fun a b => finiteSeparated a b = true) := by
  decide +kernel

/-- 回吐量等于一时，末速相等而正变差仍相差六。 -/
theorem dip_terminal_can_equal :
    impulseFromRest .up (dipWindow 1 (by decide +kernel)) = ⟨2,8⟩ ∧
    impulseFromRest .up mergedDipWindow = ⟨2,2⟩ := by
  decide +kernel

/-- 取邻域半径十分之一、回吐百分之一，两种读数都有固定的非零差距。 -/
theorem dip_neighborhood_premise :
    let e : ℚ := 1/100
    let he : 0 < e := by decide +kernel
    (0 : ℚ) < 1/10 ∧ e < 1/10 ∧
    impulseFromRest .up (dipWindow e he) = ⟨101/100,301/50⟩ ∧
    (1/2 : ℚ) < (impulseFromRest .up mergedDipWindow).terminalSpeed -
      (impulseFromRest .up (dipWindow e he)).terminalSpeed ∧
    4 < (impulseFromRest .up (dipWindow e he)).positiveVariation -
      (impulseFromRest .up mergedDipWindow).positiveVariation := by
  decide +kernel

def splitWin (p q r : ℚ) (hc : (leg 1 2 (by decide) p q).followedBy
    (leg 2 3 (by decide) q r)) : ImpulseWindow :=
  ⟨leg 1 2 (by decide) p q, [leg 2 3 (by decide) q r], List.isChain_cons_cons.mpr ⟨hc, List.IsChain.singleton _⟩⟩

/-- 两个非零权重下同时满足端价组合、邻接和同号条件；前驱项与窗内项各自实算。 -/
theorem common_branch_premises_and_readings :
    let p₁ := leg 0 1 (by decide) 0 2
    let p₂ := leg 0 1 (by decide) 0 4
    let p := leg 0 1 (by decide) 0 6
    let w₁ := splitWin 2 1 3 (by decide +kernel)
    let w₂ := splitWin 4 2 5 (by decide +kernel)
    let w := splitWin 6 3 8 (by decide +kernel)
    let ha : p.followedBy w.first := by decide +kernel
    let ha₁ : p₁.followedBy w₁.first := by decide +kernel
    let ha₂ : p₂.followedBy w₂.first := by decide +kernel
    (0 : ℚ) ≤ 1 ∧ (0 : ℚ) ≤ 1 ∧ WindowPriceMix 1 1 w w₁ w₂ ∧ LegPriceMix 1 1 p p₁ p₂ ∧
    CommonSpeedBranch (speedIncrements (w₁.first.speedAlong .up) (speeds .up w₁).tail)
      (speedIncrements (w₂.first.speedAlong .up) (speeds .up w₂).tail) ∧
    CommonSpeedBranch (speedIncrements (p₁.speedAlong .up) (speeds .up w₁))
      (speedIncrements (p₂.speedAlong .up) (speeds .up w₂)) ∧
    [impulseIn .posVar .up w₁, impulseIn .posVar .up w₂, impulseIn .posVar .up w,
     impulsePre .posVar .up p₁ w₁ ha₁, impulsePre .posVar .up p₂ w₂ ha₂,
     impulsePre .posVar .up p w ha] = [3,5,8,3,5,8] := by
  simp only [WindowPriceMix, LegPriceMix, CommonSpeedBranch]
  decide +kernel

/-- 两枢分别取核 [0,2] 和 [4,6]，按固定分段换价。 -/
def zLo : Chan.Defs.Center ℚ :=
  ⟨0, (leg 0 1 (by decide) 0 2).seg, (leg 1 2 (by decide) 2 0).seg,
    (leg 2 3 (by decide) 0 2).seg, [], by decide +kernel, by simp⟩

def zHi : Chan.Defs.Center ℚ :=
  ⟨3, (leg 3 4 (by decide) 4 6).seg, (leg 4 5 (by decide) 6 4).seg,
    (leg 5 6 (by decide) 4 6).seg, [], by decide +kernel, by simp⟩

/-- 阈值换价保留触核、未触核、两枢向上分离，以及匹配和不匹配的锚。 -/
theorem shape_center_and_anchor_observed :
    let f := Chan.Defs.Path.OrderEmb.strict hinge hinge_strictMono
    let w : ForceWindow := {twoLegs with anchor := some (twoLegs.earlier, zLo.core)}
    let v : ForceWindow := {twoLegs with anchor := some (twoLegs.earlier, zHi.core)}
    [DivGeometry.touches zLo 2, DivGeometry.touches zLo 3,
     DivGeometry.touches (centerMapEmb f zLo) (hinge 2),
     DivGeometry.touches (centerMapEmb f zLo) (hinge 3),
     DivGeometry.trendSide .up [zLo,zHi],
     DivGeometry.trendSide .up ([zLo,zHi].map (centerMapEmb f)),
     DivGeometry.matchesWindow w w,
     DivGeometry.matchesWindow w v,
     DivGeometry.matchesWindow (mapWindowPrices f w) (mapWindowPrices f w),
     DivGeometry.matchesWindow (mapWindowPrices f w) (mapWindowPrices f v)] =
     [true,false,true,false,true,true,true,false,true,false] := by
  decide +kernel

/-- 保留结构方向与实际端价两套字段，构造主干类型允许的段。 -/
def taggedLeg (d : Dir) (i j : Nat) (h : i < j) (p q : ℚ) : ImpulseLeg :=
  let s := {(leg i j h p q).seg with dir := d}
  ⟨s, DirectedEndpoints.fromSeg s, h⟩

def taggedWin (p q r : ℚ) : ImpulseWindow :=
  ⟨taggedLeg .down 1 2 (by decide) p q,
    [taggedLeg .up 2 3 (by decide) q r], by
      simp [List.isChain_cons_cons, ImpulseLeg.followedBy, taggedLeg, leg, Seg.ofBounds]⟩

/-- 即使结构与非负权重条件都成立，去掉窗内增量的同号条件也会破坏线性。 -/
theorem impulseIn_needs_common_branch :
    let w₁ := taggedWin 0 2 3
    let w₂ := taggedWin 0 1 4
    let w := taggedWin 0 3 7
    WindowPriceMix 1 1 w w₁ w₂ ∧
    ¬ CommonSpeedBranch (speedIncrements (w₁.first.speedAlong .up) (speeds .up w₁).tail)
      (speedIncrements (w₂.first.speedAlong .up) (speeds .up w₂).tail) ∧
    [impulseIn .posVar .up w₁, impulseIn .posVar .up w₂, impulseIn .posVar .up w] = [0,2,1] := by
  simp only [WindowPriceMix, LegPriceMix, CommonSpeedBranch]
  decide +kernel

/-- 即使窗内增量同号，遗漏前驱到窗首这一步也会破坏带前驱的线性。 -/
theorem impulsePre_needs_initial_branch :
    let w₁ := taggedWin 0 1 4
    let w₂ := taggedWin 0 2 7
    let w := taggedWin 0 3 11
    let p₁ := taggedLeg .up 0 1 (by decide) (-2) 0
    let p₂ := taggedLeg .up 0 1 (by decide) 0 0
    let p := taggedLeg .up 0 1 (by decide) (-2) 0
    let h₁ : p₁.followedBy w₁.first := by decide +kernel
    let h₂ : p₂.followedBy w₂.first := by decide +kernel
    let h : p.followedBy w.first := by decide +kernel
    WindowPriceMix 1 1 w w₁ w₂ ∧ LegPriceMix 1 1 p p₁ p₂ ∧
    CommonSpeedBranch (speedIncrements (w₁.first.speedAlong .up) (speeds .up w₁).tail)
      (speedIncrements (w₂.first.speedAlong .up) (speeds .up w₂).tail) ∧
    ¬ CommonSpeedBranch (speedIncrements (p₁.speedAlong .up) (speeds .up w₁))
      (speedIncrements (p₂.speedAlong .up) (speeds .up w₂)) ∧
    [impulsePre .posVar .up p₁ w₁ h₁, impulsePre .posVar .up p₂ w₂ h₂,
     impulsePre .posVar .up p w h] = [2,5,6] := by
  simp only [WindowPriceMix, LegPriceMix, CommonSpeedBranch]
  decide +kernel

end ChanTest.ForceSpecWitnesses
end
