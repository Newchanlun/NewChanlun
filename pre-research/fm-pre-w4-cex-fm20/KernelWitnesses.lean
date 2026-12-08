module

public import Chan.Proofs.InterfaceLaws

@[expose] public section

namespace ChanTest.CenterBasicsWitnesses

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order Chan.Defs.Path

/-- 取第 0、2、4 等偶数位的项（与 `Chan.Proofs.CenterBasics.evens` 同一定义，证明文件入库后改为引用）。 -/
def evens {α : Type _} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: t => a :: evens t

/-- 第 `i` 段：方向、值域 `[lo, hi]`、来源跨度 `[i, i]`；向上段从低到高，向下段从高到低。 -/
def sg (d : Dir) (lo hi : Nat) (h : lo ≤ hi) (i : Nat) : Seg Nat :=
  match d with
  | .up => Seg.ofBounds .up ⟨lo, hi, h⟩ ⟨i, i, Nat.le_refl i⟩ lo hi ⟨Nat.le_refl lo, h⟩ ⟨h, Nat.le_refl hi⟩
  | .down => Seg.ofBounds .down ⟨lo, hi, h⟩ ⟨i, i, Nat.le_refl i⟩ hi lo ⟨h, Nat.le_refl hi⟩ ⟨Nat.le_refl lo, h⟩

/-! ## `054:24`：回抽恰好触及核边界归核内震荡 -/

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

/-! ## `zSegs` 与偶数位：方向不交替时不相等 -/

def xsNonAlt : List (Seg Nat) :=
  [sg .up 10 20 (by decide) 0, sg .up 10 18 (by decide) 1, sg .down 12 18 (by decide) 2]

theorem zSegs_ne_evens_nonalternating :
    (window? xsNonAlt 0 3).map (fun z => decide (z.zSegs = evens z.cover)) = some false := by decide +kernel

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

end ChanTest.CenterBasicsWitnesses
