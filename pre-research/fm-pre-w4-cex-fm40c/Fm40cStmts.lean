module

public import Chan.Defs.Dynamics.Divergence
public import Chan.Proofs.StructImpulseBasics
public import Chan.Proofs.InterfaceLaws
import Mathlib.Tactic.Linarith

@[expose] public section

namespace Chan.Proofs.ForceSpecBasics

open Chan.Defs.Alt Chan.Defs.Dynamics Chan.Defs.Order Chan.Defs.Signal
open Chan.Defs.Path
open Chan.Proofs.StructImpulseBasics Chan.Proofs.InterfaceLaws

/-- 恒等势，直接读取当前价格。 -/
def pricePotential : CausalPotential := ⟨fun _ x => x⟩

/-- 固定时刻表指定本时刻所读的段起止索引。只读取已到达的合法正历时段；
没有该段时取零。时刻表是外部输入，不从换价后的价格重新分段。 -/
def scheduledSpeedPotential (atTime : Nat → Option (Nat × Nat)) : CausalPotential :=
  ⟨fun past x =>
    match atTime past.length with
    | none => 0
    | some (i, j) =>
      if i < j ∧ j ≤ past.length then
        let seen := past ++ [x]
        match seen[i]?, seen[j]? with
        | some p, some q => (q - p) / ((j - i : Nat) : ℚ)
        | _, _ => 0
      else 0⟩

/-- 每段历时一格的结构速度特例；第一个原始样本之前没有段。 -/
def unitSpeedPotential : CausalPotential :=
  scheduledSpeedPotential fun t => if t = 0 then none else some (t - 1, t)

/-- 裁去负价的非线性势，用来区分三种变换义务。 -/
def clippedPotential : CausalPotential := ⟨fun _ x => max x 0⟩

/-- 窗跨度不变；有锚时把锚的价格核两端换价。 -/
def mapWindowPrices (f : OrderEmb ℚ ℚ) (w : ForceWindow) : ForceWindow :=
  {w with anchor := w.anchor.map (fun (s, core) => (s, mapBarEmb f core))}

/-- 匹配位置的速度增量同属非负支或同属非正支，允许零落在任一支。 -/
def CommonSpeedBranch (xs ys : List ℚ) : Prop :=
  (xs.zip ys).all (fun p => decide ((0 ≤ p.1 ∧ 0 ≤ p.2) ∨ (p.1 ≤ 0 ∧ p.2 ≤ 0))) = true

def pricedLeg (i j : Nat) (hij : i < j) (p q : ℚ) : ImpulseLeg :=
  let s := Seg.ofBounds (if p ≤ q then .up else .down) ⟨min p q, max p q, min_le_max⟩
    ⟨i, j, Nat.le_of_lt hij⟩ p q
    ⟨min_le_left .., le_max_left ..⟩ ⟨min_le_right .., le_max_right ..⟩
  ⟨s, DirectedEndpoints.fromSeg s, hij⟩

/-- 正回吐量 e 给出三段，端价依次为 0、5、5 减 e、6，每段历时一格。 -/
def dipWindow (e : ℚ) (he : 0 < e) : ImpulseWindow :=
  ⟨pricedLeg 0 1 (by decide) 0 5,
    [pricedLeg 1 2 (by decide) 5 (5 - e), pricedLeg 2 3 (by decide) (5 - e) 6], by
      have hd : ¬ (5 : ℚ) ≤ 5 - e := by linarith
      have hu : (5 : ℚ) - e ≤ 6 := by linarith
      simp [ImpulseLeg.followedBy, pricedLeg, Seg.ofBounds, hd, hu, List.isChain_cons_cons]⟩

/-- 合并后只有一段，端价仍是 0 与 6，总历时仍为三格。 -/
def mergedDipWindow : ImpulseWindow :=
  ⟨pricedLeg 0 3 (by decide) 0 6, [], List.IsChain.singleton _⟩


/-- 恒等势在窗内起算或以前驱起算时，两种读法均不受整体平移影响。 -/
theorem price_shift_nonrest (k : ReadingKind) (e : EndpointConv)
    (he : e ≠ .fromRest) : ReadingShiftInvariant ⟨pricePotential, k, e⟩ := by sorry

/-- 恒等势在窗内起算或以前驱起算时，正仿射换价使有值读数同比缩放，且保留无值。 -/
theorem price_posAffine_nonrest (k : ReadingKind) (e : EndpointConv)
    (he : e ≠ .fromRest) : PositiveAffineEquiv ⟨pricePotential, k, e⟩ := by sorry

/-- 恒等势的三种起算和两种读法均在价格反号、方向翻转后保持读数。 -/
theorem price_mirror (k : ReadingKind) (e : EndpointConv) (w : ForceWindow) :
    ReadingMirrorSymmetric (ForceRecipe.atWindow ⟨pricePotential, k, e⟩ w) := by sorry

/-- 固定时刻表的结构速度势不受整体平移影响，三种起算和两种读法均成立。 -/
theorem scheduledSpeed_shift (atTime : Nat → Option (Nat × Nat)) (k : ReadingKind)
    (e : EndpointConv) : ReadingShiftInvariant ⟨scheduledSpeedPotential atTime, k, e⟩ := by sorry

/-- 对同一固定时刻表，正仿射换价只缩放读数并保留无值，三种起算和两种读法均成立。 -/
theorem scheduledSpeed_posAffine (atTime : Nat → Option (Nat × Nat)) (k : ReadingKind)
    (e : EndpointConv) : PositiveAffineEquiv ⟨scheduledSpeedPotential atTime, k, e⟩ := by sorry

/-- 对同一固定时刻表，价格反号并翻转方向后，所有起算与读法的读数不变。 -/
theorem scheduledSpeed_mirror (atTime : Nat → Option (Nat × Nat)) (k : ReadingKind)
    (e : EndpointConv) (w : ForceWindow) :
    ReadingMirrorSymmetric (ForceRecipe.atWindow ⟨scheduledSpeedPotential atTime, k, e⟩ w) := by sorry

/-- 前后窗与力度配方不变时，严格减弱为真蕴含非严格减弱为真。 -/
theorem forceWeaker_strict_implies_nonStrict (spec : ForceSpec) (h : List ℚ) (side : Dir)
    (hs : forceWeaker .strict spec h side = true) :
    forceWeaker .nonStrict spec h side = true := by sorry

/-- 固定闭跨度和方向，对历史逐点严格保序换价，创新极值的判定不变。 -/
theorem makesNewExtreme_strictMono (f : ℚ → ℚ) (hf : StrictMono f) (h : List ℚ)
    (side : Dir) (a c : Span) : MakesNewExtreme (h.map f) side a c = MakesNewExtreme h side a c := by sorry

/-- 固定闭跨度与方向，严格保序换价不改变端价是否沿该方向推进。 -/
theorem progresses_strictMono (f : ℚ → ℚ) (hf : StrictMono f) (h : List ℚ)
    (side : Dir) (w : Span) : DivGeometry.progresses (h.map f) w side = DivGeometry.progresses h w side := by sorry

/-- 固定闭跨度，严格保序换价逐项映射存在的最低和最高价，并保留无值。 -/
theorem bounds_strictMono (f : ℚ → ℚ) (hf : StrictMono f) (h : List ℚ) (w : Span) :
    DivGeometry.bounds? (h.map f) w = (DivGeometry.bounds? h w).map (fun (x, y) => (f x, f y)) := by sorry

/-- 同时保序换价中枢和探测价，闭核触及判定不变。 -/
theorem touches_mapEmb (f : OrderEmb ℚ ℚ) (z : Chan.Defs.Center ℚ) (x : ℚ) :
    DivGeometry.touches (centerMapEmb f z) (f.apply x) = DivGeometry.touches z x := by sorry

/-- 中枢列表逐项保序换价，仍按同一方向判断趋势外缘的严格分离。 -/
theorem trendSide_mapEmb (f : OrderEmb ℚ ℚ) (side : Dir) (zs : List (Chan.Defs.Center ℚ)) :
    DivGeometry.trendSide side (zs.map (centerMapEmb f)) = DivGeometry.trendSide side zs := by sorry

/-- 两个窗的锚同时保序换价，跨度比对和可选锚匹配的结果不变。 -/
theorem matchesWindow_mapEmb (f : OrderEmb ℚ ℚ) (w v : ForceWindow) :
    DivGeometry.matchesWindow (mapWindowPrices f w) (mapWindowPrices f v) =
      DivGeometry.matchesWindow w v := by sorry

/-- 正回吐量 e 时，三段窗的末速为 1 加 e，正变差为 6 加两倍 e；合并窗两项均为 2。 -/
theorem dip_readings_all (e : ℚ) (he : 0 < e) :
    impulseFromRest .up (dipWindow e he) = ⟨1 + e, 6 + 2 * e⟩ ∧
    impulseFromRest .up mergedDipWindow = ⟨2, 2⟩ := by sorry

/-- 任意正回吐量的三段窗都比合并窗多出超过 4 的正变差。 -/
theorem dip_positiveVariation_gap (e : ℚ) (he : 0 < e) :
    4 < (impulseFromRest .up (dipWindow e he)).positiveVariation -
      (impulseFromRest .up mergedDipWindow).positiveVariation := by sorry

/-- 任意正邻域内都有正回吐量，三段窗的末速比合并窗低逾半单位，正变差高逾四单位。 -/
theorem dip_jump_in_every_neighborhood (δ : ℚ) (hδ : 0 < δ) :
    ∃ (e : ℚ) (he : 0 < e), e < δ ∧
      (1 / 2 : ℚ) < (impulseFromRest .up mergedDipWindow).terminalSpeed -
        (impulseFromRest .up (dipWindow e he)).terminalSpeed ∧
      4 < (impulseFromRest .up (dipWindow e he)).positiveVariation -
        (impulseFromRest .up mergedDipWindow).positiveVariation := by sorry

/-- 同结构窗的端价按非负权重组合，窗内对应速度增量同支时，窗内正变差也按该权重组合。 -/
theorem impulseIn_posVar_linear_on_common_branch (side : Dir) (a b : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (w w₁ w₂ : ImpulseWindow)
    (hmix : WindowPriceMix a b w w₁ w₂)
    (hbranch : CommonSpeedBranch (speedIncrements (w₁.first.speedAlong side) (speeds side w₁).tail)
      (speedIncrements (w₂.first.speedAlong side) (speeds side w₂).tail)) :
    impulseIn .posVar side w = a * impulseIn .posVar side w₁ + b * impulseIn .posVar side w₂ := by sorry

/-- 窗与相邻前驱端价按非负权重组合，带前驱的对应速度增量同支时，带前驱正变差也线性组合。 -/
theorem impulsePre_posVar_linear_on_common_branch (side : Dir) (a b : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (w w₁ w₂ : ImpulseWindow)
    (p p₁ p₂ : ImpulseLeg) (hp : LegPriceMix a b p p₁ p₂)
    (adj : p.followedBy w.first) (adj₁ : p₁.followedBy w₁.first) (adj₂ : p₂.followedBy w₂.first)
    (hmix : WindowPriceMix a b w w₁ w₂)
    (hbranch : CommonSpeedBranch (speedIncrements (p₁.speedAlong side) (speeds side w₁))
      (speedIncrements (p₂.speedAlong side) (speeds side w₂))) :
    impulsePre .posVar side p w adj =
      a * impulsePre .posVar side p₁ w₁ adj₁ + b * impulsePre .posVar side p₂ w₂ adj₂ := by sorry

end Chan.Proofs.ForceSpecBasics
end
