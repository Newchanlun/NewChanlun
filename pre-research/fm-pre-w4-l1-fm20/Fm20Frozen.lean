module

public import Chan.Proofs.InterfaceLaws

@[expose] public section

namespace Chan.Proofs.CenterBasics

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Order Chan.Defs.Path
open Chan.Proofs.InterfaceLaws

variable {P Q : Type _} [LinearOrder P] [LinearOrder Q]

/-! ## 辅助定义 -/

/-- 取第 0、2、4 等偶数位的项。 -/
def evens {α : Type _} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: t => a :: evens t

/-! ## 一、核与两种外缘 -/

theorem zone_core (z : Center P) : z.zone.core = z.core := by sorry

theorem zZone_core (z : Center P) : z.zZone.core = z.core := by sorry

theorem seed_contains_core (z : Center P) :
    z.a.range.contains z.core ∧ z.b.range.contains z.core ∧ z.c.range.contains z.core := by sorry

theorem cover_overlaps_core (z : Center P) : ∀ s ∈ z.cover, overlaps z.core s.range := by sorry

theorem zone_hull_eq (z : Center P) :
    z.zone.hull = hullInterval z.core (z.cover.map (·.range)) := by sorry

theorem zZone_hull_eq (z : Center P) :
    z.zZone.hull = hullInterval z.core (z.zSegs.map (·.range)) := by sorry

theorem zone_hull_eq_cover_hull (z : Center P) :
    z.zone.hull = hullInterval z.a.range ((z.b :: z.c :: z.more).map (·.range)) := by sorry

theorem zone_hull_contains_cover (z : Center P) :
    ∀ s ∈ z.cover, z.zone.hull.contains s.range := by sorry

theorem zZone_hull_contains_zSegs (z : Center P) :
    ∀ s ∈ z.zSegs, z.zZone.hull.contains s.range := by sorry

theorem zZone_hull_contains_core (z : Center P) : z.zZone.hull.contains z.core := by sorry

theorem zone_hull_contains_zZone_hull (z : Center P) : z.zone.hull.contains z.zZone.hull := by sorry

theorem zone_hull_minimal (z : Center P) (b : Bar P) (h : ∀ s ∈ z.cover, b.contains s.range) :
    b.contains z.zone.hull := by sorry

theorem zZone_hull_minimal (z : Center P) (b : Bar P)
    (h : ∀ s ∈ z.zSegs, b.contains s.range) : b.contains z.zZone.hull := by sorry

/-! ## 二、Z 走势段 -/

theorem a_mem_zSegs (z : Center P) : z.a ∈ z.zSegs := by sorry

theorem zSegs_sublist (z : Center P) : z.zSegs.Sublist z.cover := by sorry

theorem mem_zSegs_iff (z : Center P) (s : Seg P) :
    s ∈ z.zSegs ↔ s ∈ z.cover ∧ s.dir = z.a.dir := by sorry

theorem zSegs_eq_evens_of_alternating (z : Center P)
    (h : z.cover.IsChain (fun a b => a.dir ≠ b.dir)) : z.zSegs = evens z.cover := by sorry

theorem window?_cover {xs : List (Seg P)} {i j : Nat} {z : Center P}
    (h : window? xs i j = some z) : z.start = i ∧ z.cover = xs.extract i j := by sorry

theorem window?_cover_alternating (s : AltSeq P) {i j : Nat} {z : Center P}
    (h : window? s.items i j = some z) :
    z.cover.IsChain (fun a b => a.dir ≠ b.dir) := by sorry

theorem window?_zSegs_eq_evens (s : AltSeq P) {i j : Nat} {z : Center P}
    (h : window? s.items i j = some z) : z.zSegs = evens (s.items.extract i j) := by sorry

/-! ## 三、第三类事件的定位 -/

theorem thirdShapeAt_up_iff (z : Center P) (xs : List (Seg P)) (k : Nat) :
    z.thirdShapeAt .up xs k = true ↔
      xs.extract z.start z.stop = z.cover ∧
      ∃ leave back, xs[k]? = some leave ∧ xs[k+1]? = some back ∧
        (k + 1 = z.stop ∨ (k = z.stop ∧ z.leavesUp leave)) ∧ z.thirdBuyEvent leave back := by sorry

theorem thirdShapeAt_down_iff (z : Center P) (xs : List (Seg P)) (k : Nat) :
    z.thirdShapeAt .down xs k = true ↔
      xs.extract z.start z.stop = z.cover ∧
      ∃ leave back, xs[k]? = some leave ∧ xs[k+1]? = some back ∧
        (k + 1 = z.stop ∨ (k = z.stop ∧ z.leavesDown leave)) ∧ z.thirdSellEvent leave back := by sorry

theorem thirdShapeAt_position {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (h : z.thirdShapeAt d xs k = true) : k + 1 = z.stop ∨ k = z.stop := by sorry

theorem thirdAt_imp_thirdShapeAt {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (h : z.thirdAt d xs k = true) : z.thirdShapeAt d xs k = true := by sorry

theorem thirdAt_imp_start_add_three_le {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (h : z.thirdAt d xs k = true) : z.start + 3 ≤ k := by sorry

theorem thirdAt_imp_first {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (h : z.thirdAt d xs k = true) : ∀ j, j < k → z.thirdShapeAt d xs j = false := by sorry

theorem thirdAt_unique {z : Center P} {d : Dir} {xs : List (Seg P)} {k k' : Nat}
    (h : z.thirdAt d xs k = true) (h' : z.thirdAt d xs k' = true) : k = k' := by sorry

theorem thirdAt_iff (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat) :
    z.thirdAt d xs k = true ↔
      z.start + 3 ≤ k ∧ z.thirdShapeAt d xs k = true ∧
        (k + 1 = z.stop ∨ (k = z.stop ∧ z.thirdShapeAt d xs (z.stop - 1) = false)) := by sorry

theorem thirdShapeAt_unique_of_alternating (s : AltSeq P) {z : Center P} {d : Dir} {k k' : Nat}
    (h : z.thirdShapeAt d s.items k = true) (h' : z.thirdShapeAt d s.items k' = true) : k = k' := by
  sorry

theorem thirdAt_iff_of_alternating (s : AltSeq P) (z : Center P) (d : Dir) (k : Nat) :
    z.thirdAt d s.items k = true ↔ z.start + 3 ≤ k ∧ z.thirdShapeAt d s.items k = true := by sorry

theorem thirdAt_last_cover_imp_more_ne_nil {z : Center P} {d : Dir} {xs : List (Seg P)}
    (h : z.thirdAt d xs (z.stop - 1) = true) : z.more ≠ [] := by sorry

theorem thirdAt_stop_of_shape_of_more_nil {z : Center P} {d : Dir} {xs : List (Seg P)}
    (hm : z.more = []) (h : z.thirdShapeAt d xs z.stop = true) :
    z.thirdAt d xs z.stop = true ↔ z.thirdShapeAt d xs (z.stop - 1) = false := by sorry

theorem departureIndex?_eq_some_iff (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat) :
    z.departureIndex? d xs = some k ↔ z.thirdAt d xs k = true := by sorry

theorem thirdBuyAt_iff_departure (z : Center P) (xs : List (Seg P)) (k : Nat) :
    z.thirdBuyAt xs k = true ↔ z.departureIndex? .up xs = some k := by sorry

theorem thirdSellAt_iff_departure (z : Center P) (xs : List (Seg P)) (k : Nat) :
    z.thirdSellAt xs k = true ↔ z.departureIndex? .down xs = some k := by sorry

theorem destroyed_iff (z : Center P) (xs : List (Seg P)) :
    z.destroyed xs = true ↔ ∃ d k, z.thirdAt d xs k = true := by sorry

/-! ## 四、买与卖互斥 -/

theorem leavesUp_not_leavesDown (z : Center P) (s : Seg P) :
    ¬ (z.leavesUp s ∧ z.leavesDown s) := by sorry

theorem thirdBuyEvent_not_thirdSellEvent (z : Center P) (leave back : Seg P) :
    ¬ (z.thirdBuyEvent leave back ∧ z.thirdSellEvent leave back) := by sorry

theorem thirdBuyEvent_thirdSellEvent_back_disjoint (z : Center P) (l₁ l₂ back : Seg P) :
    ¬ (z.thirdBuyEvent l₁ back ∧ z.thirdSellEvent l₂ back) := by sorry

theorem thirdShapeAt_up_down_exclusive (z : Center P) (xs : List (Seg P)) (k : Nat) :
    ¬ (z.thirdShapeAt .up xs k = true ∧ z.thirdShapeAt .down xs k = true) := by sorry

theorem thirdAt_up_down_exclusive (z : Center P) (xs : List (Seg P)) (k k' : Nat) :
    ¬ (z.thirdAt .up xs k = true ∧ z.thirdAt .down xs k' = true) := by sorry

theorem thirdBuyAt_thirdSellAt_exclusive (z : Center P) (xs : List (Seg P)) (k k' : Nat) :
    ¬ (z.thirdBuyAt xs k = true ∧ z.thirdSellAt xs k' = true) := by sorry

theorem departureIndex?_up_down_exclusive (z : Center P) (xs : List (Seg P)) :
    ¬ ((z.departureIndex? .up xs).isSome = true ∧ (z.departureIndex? .down xs).isSome = true) := by
  sorry

/-! ## 五、延伸判据与离开 -/

theorem not_extendsWith_iff (z : Center P) (s : Seg P) :
    ¬ z.extendsWith s ↔ z.leavesUp s ∨ z.leavesDown s := by sorry

theorem extends_leaves_trichotomy (z : Center P) (s : Seg P) :
    (z.extendsWith s ∧ ¬ z.leavesUp s ∧ ¬ z.leavesDown s) ∨
    (¬ z.extendsWith s ∧ z.leavesUp s ∧ ¬ z.leavesDown s) ∨
    (¬ z.extendsWith s ∧ ¬ z.leavesUp s ∧ z.leavesDown s) := by sorry

theorem extendsWith_of_touch_lo (z : Center P) (s : Seg P) (h : s.range.hi = z.core.lo) :
    z.extendsWith s := by sorry

theorem extendsWith_of_touch_hi (z : Center P) (s : Seg P) (h : s.range.lo = z.core.hi) :
    z.extendsWith s := by sorry

theorem thirdBuyEvent_back_not_extendsWith {z : Center P} {leave back : Seg P}
    (h : z.thirdBuyEvent leave back) : ¬ z.extendsWith back := by sorry

theorem thirdSellEvent_back_not_extendsWith {z : Center P} {leave back : Seg P}
    (h : z.thirdSellEvent leave back) : ¬ z.extendsWith back := by sorry

theorem not_thirdSellEvent_of_touch (z : Center P) (leave back : Seg P)
    (h : back.range.hi = z.core.lo) : ¬ z.thirdSellEvent leave back := by sorry

theorem not_thirdBuyEvent_of_touch (z : Center P) (leave back : Seg P)
    (h : back.range.lo = z.core.hi) : ¬ z.thirdBuyEvent leave back := by sorry

theorem window?_succ_isSome_iff {xs : List (Seg P)} {i j : Nat} {z : Center P} {s : Seg P}
    (h : window? xs i j = some z) (hs : xs[j]? = some s) :
    (window? xs i (j+1)).isSome = true ↔ z.extendsWith s := by sorry

theorem window?_succ_core {xs : List (Seg P)} {i j : Nat} {z z' : Center P}
    (h : window? xs i j = some z) (h' : window? xs i (j+1) = some z') : z'.core = z.core := by sorry

theorem window?_succ_cover {xs : List (Seg P)} {i j : Nat} {z z' : Center P} {s : Seg P}
    (h : window? xs i j = some z) (hs : xs[j]? = some s) (h' : window? xs i (j+1) = some z') :
    z'.cover = z.cover ++ [s] := by sorry

theorem window?_stops_iff_leaves {xs : List (Seg P)} {i j : Nat} {z : Center P} {s : Seg P}
    (h : window? xs i j = some z) (hs : xs[j]? = some s) :
    window? xs i (j+1) = none ↔ z.leavesUp s ∨ z.leavesDown s := by sorry

theorem destroyed_imp_back_leaves {z : Center P} {xs : List (Seg P)} (h : z.destroyed xs = true) :
    ∃ (d : Dir) (k : Nat) (back : Seg P),
      z.thirdAt d xs k = true ∧
      (k + 1 = z.stop ∨ k = z.stop) ∧
      xs[k + 1]? = some back ∧
      (match d with
       | .up => z.leavesUp back
       | .down => z.leavesDown back) := by sorry

theorem canSeedCenter_iff_window3 (xs : List (Seg P)) (i : Nat) :
    CanSeedCenter xs i = true ↔ (window? xs i (i+3)).isSome = true := by sorry

/-! ## 六、换价与对偶等变（主干缺的几项） -/

theorem zone_mapEmb (f : OrderEmb P Q) (z : Center P) :
    (centerMapEmb f z).zone = coreHullMapEmb f z.zone := by sorry

theorem zone_dual (z : Center P) : z.dual.zone = dualCoreHull z.zone := by sorry

theorem extendsWith_mapEmb (f : OrderEmb P Q) (z : Center P) (s : Seg P) :
    (centerMapEmb f z).extendsWith (s.mapEmb f) ↔ z.extendsWith s := by sorry

theorem leavesUp_mapEmb (f : OrderEmb P Q) (z : Center P) (s : Seg P) :
    (centerMapEmb f z).leavesUp (s.mapEmb f) ↔ z.leavesUp s := by sorry

theorem leavesDown_mapEmb (f : OrderEmb P Q) (z : Center P) (s : Seg P) :
    (centerMapEmb f z).leavesDown (s.mapEmb f) ↔ z.leavesDown s := by sorry

theorem thirdBuyEvent_mapEmb (f : OrderEmb P Q) (z : Center P) (leave back : Seg P) :
    (centerMapEmb f z).thirdBuyEvent (leave.mapEmb f) (back.mapEmb f) ↔
      z.thirdBuyEvent leave back := by sorry

theorem thirdSellEvent_mapEmb (f : OrderEmb P Q) (z : Center P) (leave back : Seg P) :
    (centerMapEmb f z).thirdSellEvent (leave.mapEmb f) (back.mapEmb f) ↔
      z.thirdSellEvent leave back := by sorry

theorem destroyed_mapEmb (f : OrderEmb P Q) (z : Center P) (xs : List (Seg P)) :
    (centerMapEmb f z).destroyed (xs.map (Seg.mapEmb f)) = z.destroyed xs := by sorry

theorem extendsWith_dual (z : Center P) (s : Seg P) :
    z.dual.extendsWith (dualSeg s) ↔ z.extendsWith s := by sorry

theorem leavesUp_dual (z : Center P) (s : Seg P) :
    z.dual.leavesUp (dualSeg s) ↔ z.leavesDown s := by sorry

theorem leavesDown_dual (z : Center P) (s : Seg P) :
    z.dual.leavesDown (dualSeg s) ↔ z.leavesUp s := by sorry

theorem thirdBuyEvent_dual (z : Center P) (leave back : Seg P) :
    z.dual.thirdBuyEvent (dualSeg leave) (dualSeg back) ↔ z.thirdSellEvent leave back := by sorry

theorem thirdSellEvent_dual (z : Center P) (leave back : Seg P) :
    z.dual.thirdSellEvent (dualSeg leave) (dualSeg back) ↔ z.thirdBuyEvent leave back := by sorry

theorem thirdBuyAt_dual (z : Center P) (xs : List (Seg P)) (k : Nat) :
    z.dual.thirdBuyAt (xs.map dualSeg) k = z.thirdSellAt xs k := by sorry

theorem thirdSellAt_dual (z : Center P) (xs : List (Seg P)) (k : Nat) :
    z.dual.thirdSellAt (xs.map dualSeg) k = z.thirdBuyAt xs k := by sorry

theorem destroyed_dual (z : Center P) (xs : List (Seg P)) :
    z.dual.destroyed (xs.map dualSeg) = z.destroyed xs := by sorry

end Chan.Proofs.CenterBasics
