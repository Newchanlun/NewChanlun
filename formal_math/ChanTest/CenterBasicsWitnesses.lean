module

public import Chan.Proofs.InterfaceLaws
public import Chan.Proofs.CenterBasics

@[expose] public section

namespace ChanTest.CenterBasicsWitnesses

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order Chan.Defs.Path
open Chan.Proofs.CenterBasics (evens)

/-- 第 `i` 段：方向、值域 `[lo, hi]`、来源跨度 `[i, i]`；向上段从低到高，向下段从高到低。 -/
def sg (d : Dir) (lo hi : Nat) (h : lo ≤ hi) (i : Nat) : Seg Nat :=
  match d with
  | .up => Seg.ofBounds .up ⟨lo, hi, h⟩ ⟨i, i, Nat.le_refl i⟩ lo hi ⟨Nat.le_refl lo, h⟩ ⟨h, Nat.le_refl hi⟩
  | .down => Seg.ofBounds .down ⟨lo, hi, h⟩ ⟨i, i, Nat.le_refl i⟩ hi lo ⟨h, Nat.le_refl hi⟩ ⟨Nat.le_refl lo, h⟩

/-! ## 仿 `054:24` 的数值：回抽恰好触及核边界归核内震荡

这一组把回试放在第 5 段，比原文的转折次序晚两段，为的是满足正式判定的 `start + 3 ≤ k`。
原文次序上的读数见本文件末尾「`054:24` 的原文次序」一节。 -/

/-- 前三段成核 `[12, 18]`；第 5 段向上回抽的高点恰为 12，第 7 段向上回抽的高点为 10。 -/
def xs054 : List (Seg Nat) :=
  [sg .down 10 20 (by decide) 0, sg .up 10 18 (by decide) 1, sg .down 12 18 (by decide) 2,
   sg .up 12 19 (by decide) 3, sg .down 6 19 (by decide) 4, sg .up 6 12 (by decide) 5,
   sg .down 4 12 (by decide) 6, sg .up 4 10 (by decide) 7]

/-- 反事实：把第 5 段回抽的高点从 12 改成 11。 -/
def xs054' : List (Seg Nat) :=
  [sg .down 10 20 (by decide) 0, sg .up 10 18 (by decide) 1, sg .down 12 18 (by decide) 2,
   sg .up 12 19 (by decide) 3, sg .down 6 19 (by decide) 4, sg .up 6 11 (by decide) 5]

theorem w054_touch_is_oscillation :
    (window? xs054 0 5).map
      (fun z => (z.core.lo, z.core.hi, z.thirdSellAt xs054 4, z.destroyed xs054)) =
      some (12, 18, false, false) := by decide +kernel

theorem w054_touch_extends :
    (window? xs054 0 6).isSome = true ∧ (window? xs054 0 7).isSome = true ∧
      (window? xs054 0 8).isSome = false := by decide +kernel

theorem w054_third_sell_after_gap :
    (window? xs054 0 7).map (fun z => (z.thirdSellAt xs054 6, z.destroyed xs054)) =
      some (true, true) := by decide +kernel

theorem w054_counterfactual_third_sell :
    (window? xs054' 0 5).map (fun z => z.thirdSellAt xs054' 4) = some true := by decide +kernel

/-! ## 在 xsNonAlt 的这组三段上，zSegs 不等于覆盖列的偶数位 -/

def xsNonAlt : List (Seg Nat) :=
  [sg .up 10 20 (by decide) 0, sg .up 10 18 (by decide) 1, sg .down 12 18 (by decide) 2]

theorem zSegs_ne_evens_nonalternating :
    (window? xsNonAlt 0 3).map (fun z => decide (z.zSegs = evens z.cover)) = some false := by
  decide +kernel

/-! ## 两种外缘可以严格不同 -/

def xsHull : List (Seg Nat) :=
  [sg .down 10 20 (by decide) 0, sg .up 5 18 (by decide) 1, sg .down 12 18 (by decide) 2]

theorem zZone_hull_strictly_inside_zone_hull :
    (window? xsHull 0 3).map
      (fun z => (z.zZone.hull.lo, z.zZone.hull.hi, z.zone.hull.lo, z.zone.hull.hi)) =
      some (10, 20, 5, 20) := by decide +kernel

/-! ## 两个候选位置同时满足几何定位（段列方向不交替）时只认靠前的一个 -/

def xsTwoShapes : List (Seg Nat) :=
  [sg .down 10 20 (by decide) 0, sg .up 10 18 (by decide) 1, sg .down 12 18 (by decide) 2,
   sg .up 12 19 (by decide) 3, sg .down 19 25 (by decide) 4, sg .down 20 24 (by decide) 5]

theorem two_shapes_first_wins :
    (window? xsTwoShapes 0 4).map
      (fun z => (z.thirdShapeAt .up xsTwoShapes 3, z.thirdShapeAt .up xsTwoShapes 4,
        z.thirdAt .up xsTwoShapes 3, z.thirdAt .up xsTwoShapes 4)) =
      some (true, true, true, false) := by decide +kernel

/-! ## 只有成核三段时，第三段当离开段不算正式第三类事件 -/

def xsSeedOnly : List (Seg Nat) :=
  [sg .up 10 20 (by decide) 0, sg .down 10 19 (by decide) 1, sg .up 12 22 (by decide) 2,
   sg .down 20 22 (by decide) 3]

theorem seed_only_shape_but_not_third :
    (window? xsSeedOnly 0 3).map
      (fun z => (z.thirdShapeAt .up xsSeedOnly 2, z.thirdAt .up xsSeedOnly 2,
        z.thirdAt .up xsSeedOnly 3, z.destroyed xsSeedOnly)) =
      some (true, false, false, false) := by decide +kernel

/-! ## `054:24` 的原文次序

原文的转折次序里，离开段是第 2 段，回试 `d₂g₂` 是第 3 段。`g₂` 恰触核下沿时归震荡；
只把 `g₂` 降到核下方时，局部三卖事件与几何定位为真，正式三卖为假（被 `start + 3 ≤ k` 拦住）。 -/

/-- 原文次序，`g₂ = 12` 恰触核 `[12, 18]` 的下沿。 -/
def xs054src : List (Seg Nat) :=
  [sg .down 12 20 (by decide) 0, sg .up 12 18 (by decide) 1, sg .down 6 18 (by decide) 2,
   sg .up 6 12 (by decide) 3, sg .down 4 12 (by decide) 4, sg .up 4 10 (by decide) 5]

/-- 反事实：只把 `g₂` 从 12 降到 11。 -/
def xs054src' : List (Seg Nat) :=
  [sg .down 12 20 (by decide) 0, sg .up 12 18 (by decide) 1, sg .down 6 18 (by decide) 2,
   sg .up 6 11 (by decide) 3, sg .down 4 11 (by decide) 4, sg .up 4 10 (by decide) 5]

theorem w054src_touch_is_oscillation :
    (window? xs054src 0 3).map
      (fun z => (z.core.lo, z.core.hi, decide (z.extendsWith (sg .up 6 12 (by decide) 3)),
        z.thirdSellAt xs054src 2)) = some (12, 18, true, false) := by decide +kernel

theorem w054src_third_sell_after_gap :
    (window? xs054src 0 5).map (fun z => z.thirdSellAt xs054src 4) = some true := by decide +kernel

theorem w054src_counterfactual_formal_third_sell_false :
    (window? xs054src' 0 3).map
      (fun z => (decide (z.thirdSellEvent (sg .down 6 18 (by decide) 2) (sg .up 6 11 (by decide) 3)),
        z.thirdShapeAt .down xs054src' 2, z.thirdSellAt xs054src' 2)) =
      some (true, true, false) := by decide +kernel

end ChanTest.CenterBasicsWitnesses
