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


/-- 恒等势在手给的单点前窗以向上为比较方向，从静止起算，价格列 `[1]` 与 `[2]` 的端点差分别为 1 与 2。 -/
theorem price_rest_singleton_shift_values :
    let spec := ForceRecipe.atWindow ⟨pricePotential, .endpointDiff, .fromRest⟩ point
    evalForce spec [1] .up .earlier = some 1 ∧ evalForce spec [2] .up .earlier = some 2 := by
  decide +kernel

/-- 用手给的闭窗与价格列反驳由恒等势、端点差、从静止起算组成的配方的平移不变性。 -/
theorem price_endpointDiff_fromRest_not_shift : ¬ ReadingShiftInvariant ⟨pricePotential, .endpointDiff, .fromRest⟩ :=
  refute (fun h => h point [1] .up .earlier 1) (by decide +kernel)

/-- 用手给的闭窗、价格列与正仿射换价反驳由恒等势、端点差、从静止起算组成的配方的正仿射等变性。 -/
theorem price_endpointDiff_fromRest_not_posAffine : ¬ PositiveAffineEquiv ⟨pricePotential, .endpointDiff, .fromRest⟩ :=
  refute (fun h => h point 1 1 (by decide +kernel) [1] .up .earlier) (by decide +kernel)

/-- 用手给的闭窗与价格列反驳由恒等势、正变差、从静止起算组成的配方的平移不变性。 -/
theorem price_posVar_fromRest_not_shift : ¬ ReadingShiftInvariant ⟨pricePotential, .posVar, .fromRest⟩ :=
  refute (fun h => h point [1] .up .earlier 1) (by decide +kernel)

/-- 用手给的闭窗、价格列与正仿射换价反驳由恒等势、正变差、从静止起算组成的配方的正仿射等变性。 -/
theorem price_posVar_fromRest_not_posAffine : ¬ PositiveAffineEquiv ⟨pricePotential, .posVar, .fromRest⟩ :=
  refute (fun h => h point 1 1 (by decide +kernel) [1] .up .earlier) (by decide +kernel)

/-- 用手给的闭窗与价格列反驳由裁剪势、端点差、仅窗内起算组成的配方的平移不变性。 -/
theorem clip_endpointDiff_interiorOnly_not_shift : ¬ ReadingShiftInvariant ⟨clippedPotential, .endpointDiff, .interiorOnly⟩ :=
  refute (fun h => h pair [-2, 0] .up .earlier 1) (by decide +kernel)

/-- 用手给的闭窗、价格列与正仿射换价反驳由裁剪势、端点差、仅窗内起算组成的配方的正仿射等变性。 -/
theorem clip_endpointDiff_interiorOnly_not_posAffine : ¬ PositiveAffineEquiv ⟨clippedPotential, .endpointDiff, .interiorOnly⟩ :=
  refute (fun h => h pair 1 1 (by decide +kernel) [-2, 0] .up .earlier) (by decide +kernel)

/-- 在手给的闭窗上，对由裁剪势、端点差、仅窗内起算组成的配方，存在价格列、比较方向和前后窗选择，使价格反号并翻转方向后读数改变。 -/
theorem clip_endpointDiff_interiorOnly_not_mirror :
    ¬ ReadingMirrorSymmetric (ForceRecipe.atWindow ⟨clippedPotential, .endpointDiff, .interiorOnly⟩ pair) :=
  refute (fun h => h [-2, -1] .up .earlier) (by decide +kernel)

/-- 用手给的闭窗与价格列反驳由裁剪势、端点差、带前驱起算组成的配方的平移不变性。 -/
theorem clip_endpointDiff_withPredecessor_not_shift : ¬ ReadingShiftInvariant ⟨clippedPotential, .endpointDiff, .withPredecessor⟩ :=
  refute (fun h => h second [-2, 0] .up .earlier 1) (by decide +kernel)

/-- 用手给的闭窗、价格列与正仿射换价反驳由裁剪势、端点差、带前驱起算组成的配方的正仿射等变性。 -/
theorem clip_endpointDiff_withPredecessor_not_posAffine : ¬ PositiveAffineEquiv ⟨clippedPotential, .endpointDiff, .withPredecessor⟩ :=
  refute (fun h => h second 1 1 (by decide +kernel) [-2, 0] .up .earlier) (by decide +kernel)

/-- 在手给的闭窗上，对由裁剪势、端点差、带前驱起算组成的配方，存在价格列、比较方向和前后窗选择，使价格反号并翻转方向后读数改变。 -/
theorem clip_endpointDiff_withPredecessor_not_mirror :
    ¬ ReadingMirrorSymmetric (ForceRecipe.atWindow ⟨clippedPotential, .endpointDiff, .withPredecessor⟩ second) :=
  refute (fun h => h [-2, -1] .up .earlier) (by decide +kernel)

/-- 用手给的闭窗与价格列反驳由裁剪势、端点差、从静止起算组成的配方的平移不变性。 -/
theorem clip_endpointDiff_fromRest_not_shift : ¬ ReadingShiftInvariant ⟨clippedPotential, .endpointDiff, .fromRest⟩ :=
  refute (fun h => h point [0] .up .earlier 1) (by decide +kernel)

/-- 用手给的闭窗、价格列与正仿射换价反驳由裁剪势、端点差、从静止起算组成的配方的正仿射等变性。 -/
theorem clip_endpointDiff_fromRest_not_posAffine : ¬ PositiveAffineEquiv ⟨clippedPotential, .endpointDiff, .fromRest⟩ :=
  refute (fun h => h point 1 1 (by decide +kernel) [0] .up .earlier) (by decide +kernel)

/-- 在手给的闭窗上，对由裁剪势、端点差、从静止起算组成的配方，存在价格列、比较方向和前后窗选择，使价格反号并翻转方向后读数改变。 -/
theorem clip_endpointDiff_fromRest_not_mirror :
    ¬ ReadingMirrorSymmetric (ForceRecipe.atWindow ⟨clippedPotential, .endpointDiff, .fromRest⟩ point) :=
  refute (fun h => h [1] .up .earlier) (by decide +kernel)

/-- 用手给的闭窗与价格列反驳由裁剪势、正变差、仅窗内起算组成的配方的平移不变性。 -/
theorem clip_posVar_interiorOnly_not_shift : ¬ ReadingShiftInvariant ⟨clippedPotential, .posVar, .interiorOnly⟩ :=
  refute (fun h => h pair [-2, 0] .up .earlier 1) (by decide +kernel)

/-- 用手给的闭窗、价格列与正仿射换价反驳由裁剪势、正变差、仅窗内起算组成的配方的正仿射等变性。 -/
theorem clip_posVar_interiorOnly_not_posAffine : ¬ PositiveAffineEquiv ⟨clippedPotential, .posVar, .interiorOnly⟩ :=
  refute (fun h => h pair 1 1 (by decide +kernel) [-2, 0] .up .earlier) (by decide +kernel)

/-- 在手给的闭窗上，对由裁剪势、正变差、仅窗内起算组成的配方，存在价格列、比较方向和前后窗选择，使价格反号并翻转方向后读数改变。 -/
theorem clip_posVar_interiorOnly_not_mirror :
    ¬ ReadingMirrorSymmetric (ForceRecipe.atWindow ⟨clippedPotential, .posVar, .interiorOnly⟩ pair) :=
  refute (fun h => h [-2, -1] .up .earlier) (by decide +kernel)

/-- 用手给的闭窗与价格列反驳由裁剪势、正变差、带前驱起算组成的配方的平移不变性。 -/
theorem clip_posVar_withPredecessor_not_shift : ¬ ReadingShiftInvariant ⟨clippedPotential, .posVar, .withPredecessor⟩ :=
  refute (fun h => h second [-2, 0] .up .earlier 1) (by decide +kernel)

/-- 用手给的闭窗、价格列与正仿射换价反驳由裁剪势、正变差、带前驱起算组成的配方的正仿射等变性。 -/
theorem clip_posVar_withPredecessor_not_posAffine : ¬ PositiveAffineEquiv ⟨clippedPotential, .posVar, .withPredecessor⟩ :=
  refute (fun h => h second 1 1 (by decide +kernel) [-2, 0] .up .earlier) (by decide +kernel)

/-- 在手给的闭窗上，对由裁剪势、正变差、带前驱起算组成的配方，存在价格列、比较方向和前后窗选择，使价格反号并翻转方向后读数改变。 -/
theorem clip_posVar_withPredecessor_not_mirror :
    ¬ ReadingMirrorSymmetric (ForceRecipe.atWindow ⟨clippedPotential, .posVar, .withPredecessor⟩ second) :=
  refute (fun h => h [-2, -1] .up .earlier) (by decide +kernel)

/-- 用手给的闭窗与价格列反驳由裁剪势、正变差、从静止起算组成的配方的平移不变性。 -/
theorem clip_posVar_fromRest_not_shift : ¬ ReadingShiftInvariant ⟨clippedPotential, .posVar, .fromRest⟩ :=
  refute (fun h => h point [0] .up .earlier 1) (by decide +kernel)

/-- 用手给的闭窗、价格列与正仿射换价反驳由裁剪势、正变差、从静止起算组成的配方的正仿射等变性。 -/
theorem clip_posVar_fromRest_not_posAffine : ¬ PositiveAffineEquiv ⟨clippedPotential, .posVar, .fromRest⟩ :=
  refute (fun h => h point 1 1 (by decide +kernel) [0] .up .earlier) (by decide +kernel)

/-- 在手给的闭窗上，对由裁剪势、正变差、从静止起算组成的配方，存在价格列、比较方向和前后窗选择，使价格反号并翻转方向后读数改变。 -/
theorem clip_posVar_fromRest_not_mirror :
    ¬ ReadingMirrorSymmetric (ForceRecipe.atWindow ⟨clippedPotential, .posVar, .fromRest⟩ point) :=
  refute (fun h => h [1] .up .earlier) (by decide +kernel)

/-- 在手给的原价列与换价列上，恒等势的窗内端点差和带前驱正变差均由 3 变为 6；另一个缺前驱的单点前窗在原价列上没有带前驱读数。 -/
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

/-- 对手给的价格历史、时刻表、窗段与前驱段，以向上为比较方向，速度势的力度读数与对应的结构冲量读数相等。按窗内、带前驱、从静止的顺序，端点差分别为 4、1、3，正变差均为 4。 -/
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

/-- 在手给的两窗与价格列 `[0,3,4,6]` 上，以恒等势仅在窗内取端点差，向上比较时，严格档和非严格档均判为减弱。 -/
theorem strict_premise_and_nonStrict :
    forceWeaker .strict priceSpec [0,3,4,6] .up = true ∧
    forceWeaker .nonStrict priceSpec [0,3,4,6] .up = true := by
  decide +kernel

/-- 在手给的两窗与价格列 `[0,2,4,6]` 上，向上比较的窗内端点差相等。非严格档判为减弱，严格档不判为减弱。这一例反驳从非严格档为真推出严格档为真。 -/
theorem nonStrict_not_strict :
    forceWeaker .nonStrict priceSpec [0,2,4,6] .up = true ∧
    forceWeaker .strict priceSpec [0,2,4,6] .up = false := by
  decide +kernel

def hinge (x : ℚ) : ℚ := x + max (x - 3) 0

theorem hinge_strictMono : StrictMono hinge :=
  fun _ _ h => add_lt_add_of_lt_of_le h (max_le_max (sub_le_sub_right h.le 3) le_rfl)

/-- 手给的 `hinge` 严格保序，把从 1 到 2 和从 4 到 5 的等长步分别映成长度 1 和 2。对手给的价格列和窗，向上创新极值与后窗推进在换价前后均为真；
前后窗的端点差由 2 和 `3 / 2` 变为 2 和 3，严格档减弱与 `DivGeometry.passes` 均由真变假。 -/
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

/-- 对列出的 18 个配方，每一对在 `signature` 的固定试读中至少有一项让双方都取得读数，且两个读数不同。 -/
theorem eighteen_recipes_separate_on_defined_readings :
    (recipes.map signature).length = 18 ∧
    (recipes.map signature).Pairwise (fun a b => finiteSeparated a b = true) := by
  decide +kernel

/-- 回吐量为 1 时，以向上为比较方向，从静止起算，三段窗和合并窗的末速均为 2，正变差分别为 8 和 2。 -/
theorem dip_terminal_can_equal :
    impulseFromRest .up (dipWindow 1 (by decide +kernel)) = ⟨2,8⟩ ∧
    impulseFromRest .up mergedDipWindow = ⟨2,2⟩ := by
  decide +kernel

/-- 在半径 `1 / 10` 的邻域内取回吐量 `1 / 100`。以向上为比较方向，从静止起算，三段窗的末速比合并窗低逾半单位，正变差比合并窗高逾 4。 -/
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

/-- 在手给的三窗与各自相邻的前驱上，两个权重均为 1，窗和前驱满足端价组合；两输入窗的对应速度增量在窗内起算和带前驱起算下分别同支。沿向上方向，两种起算下的正变差都依次为 3、5、8。 -/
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

/-- 手给三个连续段构成的中枢，核为 `[0,2]`。 -/
def zLo : Chan.Defs.Center ℚ :=
  ⟨0, (leg 0 1 (by decide) 0 2).seg, (leg 1 2 (by decide) 2 0).seg,
    (leg 2 3 (by decide) 0 2).seg, [], by decide +kernel, by simp⟩

def zHi : Chan.Defs.Center ℚ :=
  ⟨3, (leg 3 4 (by decide) 4 6).seg, (leg 4 5 (by decide) 6 4).seg,
    (leg 5 6 (by decide) 4 6).seg, [], by decide +kernel, by simp⟩

/-- 对手给的中枢、探测价与带锚窗口，换价前后各有一例触核、一例不触核，两个中枢向上的外缘分离判定均为真。窗口 `w` 匹配自身而不匹配 `v`，换价后也是如此。 -/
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

/-- 用给定时点与端价构造段，以两端价的较小值和较大值作为区间边界，将结构方向设为 `d`，再从段内记录的两端价构造端点证书。 -/
def taggedLeg (d : Dir) (i j : Nat) (h : i < j) (p q : ℚ) : ImpulseLeg :=
  let s := {(leg i j h p q).seg with dir := d}
  ⟨s, DirectedEndpoints.fromSeg s, h⟩

def taggedWin (p q r : ℚ) : ImpulseWindow :=
  ⟨taggedLeg .down 1 2 (by decide) p q,
    [taggedLeg .up 2 3 (by decide) q r], by
      simp [List.isChain_cons_cons, ImpulseLeg.followedBy, taggedLeg, leg, Seg.ofBounds]⟩

/-- 在手给的窗上，端价按权重 1、1 组合，但两输入窗的窗内速度增量不同支。向上比较时，组合窗的窗内正变差不等于两输入窗的窗内正变差之和。 -/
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

/-- 在手给的窗和相邻前驱上，端价按权重 1、1 组合。两输入窗的窗内速度增量同支，但计入前驱到窗首的增量后不同支。向上比较时，组合窗的带前驱正变差不等于两输入窗的带前驱正变差之和。 -/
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
