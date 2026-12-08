module

public import Chan.Defs.Center.Center
public import Chan.Defs.Base.Fractal

/-!
# FM-85：B-41 作者陈述的局部判例

第 54 课取陈述库的 18.5 元起点、触边等式和不触核关系，另选与它们相容的整数分值补全端点次序，构造局部折线。
另外两例只计算作者陈述中能与主干接口对齐的输入约束，不重建历史图形。
-/

@[expose] public section

namespace Chan.Audit.Cases.Fm85AuthorCases

open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Center Chan.Defs.Order

def legs : Nat → List Nat → List (Seg Nat)
  | i, a :: b :: rest =>
    Seg.ofBounds (if a < b then .up else .down)
      ⟨min a b, max a b, le_trans (min_le_left _ _) (le_max_left _ _)⟩
      ⟨i, i + 1, Nat.le_succ i⟩ a b
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
      :: legs (i + 1) (b :: rest)
  | _, _ => []

/-- g0、d1、g1、d2、g2、d3、g3、d4、g4。单位为分；除 g0 外均为合成序值。
此处补入 d4 < d3 < d2 < g3 < d1 < g1 < g0，且按文字取 g2 = d1、g4 = d2。
这个前缀不含 g7。 -/
def turns026 : List Nat := [1850, 1848, 1849, 1846, 1848, 1844, 1847, 1843, 1846]

def segs026 : List (Seg Nat) := legs 0 turns026

/-- 与原例共用前三段；反事实只取到 g2，并把该点降到 d1 以下。 -/
def segs026Strict : List (Seg Nat) := legs 0 [1850, 1848, 1849, 1846, 1847]

/-- B-41，026 AS5：两段不成核；第三段结束成核，第四段触核并可延伸。
这里取第一种窗口，不涉及末图。 -/
theorem case026_seed_and_touch :
    (Center.window? segs026 0 2).isNone = true ∧
    (Center.window? segs026 0 3).map (fun z => (z.core.lo, z.core.hi)) = some (1848, 1849) ∧
    (Center.window? segs026 0 4).map (fun z => (z.stop, z.core.lo, z.core.hi)) =
      some (4, 1848, 1849) := by
  decide +kernel

/-- B-41，026 AS5、AS7、AS8、AS11：两种窗口延到 g2d3 后，正式三卖都定位在 g3
对应的回试。第二种窗口前三段的核为单价；这里不判整个分解是否唯一。 -/
theorem case026_two_windows_at_g3 :
    (Center.window? segs026 0 5).map (fun z =>
      (z.core.lo, z.core.hi, z.departureIndex? .down (segs026.take 6))) =
      some (1848, 1849, some 4) ∧
    (Center.window? segs026 1 5).map (fun z =>
      (z.core.lo, z.core.hi, z.departureIndex? .down (segs026.take 6))) =
      some (1848, 1848, some 4) := by
  decide +kernel

/-- B-41，附录七第 2 条，026 AS6：把 g2 降到核下，局部事件及几何定位都成立。
离开段是下标 2，未过成核后的时序门；正式三卖为假。 -/
theorem case026_as6_geometry_yes_formal_no :
    (Center.window? segs026Strict 0 3).map (fun z =>
      ((segs026Strict[2]?).bind fun leave =>
        (segs026Strict[3]?).map fun back => decide (z.thirdSellEvent leave back),
       z.thirdShapeAt .down segs026Strict 2, z.firstShapeIndex? .down segs026Strict,
       decide (z.start + 3 ≤ 2),
       z.thirdSellAt segs026Strict 2)) =
      some (some true, true, some 2, false, false) := by
  decide +kernel

/-- B-41，026 AS9：指定的两个窗口都成核且恰相接，没有留下连接段。
这只计算两个窗口，不判组合是不是一个合法的完成走势。 -/
theorem case026_as9_adjacent_windows :
    (Center.window? segs026 1 4).map (fun z => (z.start, z.stop)) = some (1, 4) ∧
    (Center.window? segs026 4 7).map (fun z => (z.start, z.stop)) = some (4, 7) ∧
    segs026.extract 4 4 = [] := by
  decide +kernel

def bars031WithHigh (hi1016 : Nat) (h : 538639 ≤ hi1016) : List (Bar Nat) :=
  [⟨538630, 538645, by decide⟩, ⟨538639, hi1016, h⟩,
   ⟨538647, 538655, by decide⟩, ⟨538633, 538642, by decide⟩]

def topRawIndices (bars : List (Bar Nat)) : List Nat :=
  ((scanLocalFractals (klineNormalize ⟨.up⟩ bars)).filter
    (fun f => decide (f.kind = .top))).map LocalFractal.extremeAt

/-- B-41，031 AS1、AS3 的数据缺口见证。若把 5386.39 暂读为 10:16 的低点，
固定两根低点与两翼，只改 10:16 的高点，内核分别把顶归到原始下标 2 与 1。
这是合成 K 线的结果，不判原例的分钟顶、成笔或中枢。 -/
theorem case031_as1_lows_do_not_locate_top :
    topRawIndices (bars031WithHigh 538650 (by decide)) = [2] ∧
    topRawIndices (bars031WithHigh 538660 (by decide)) = [1] := by
  decide +kernel

def segs043 : List (Seg Nat) := legs 0 [6124, 6121, 6123, 6120, 6123]

/-- B-41，附录七第 3 条，043 AS5：同一条四段折线整体收低，先后两个三段窗口
分别以向下、向上起笔，两者都成核且核相同。这只检查主干成核，不重建当日行情。 -/
theorem case043_as5_both_orientations_seed :
    (segs043.head?.map Seg.entry, segs043.getLast?.map Seg.exit) = (some 6124, some 6123) ∧
    ((segs043.take 3).map Seg.dir, ((segs043.drop 1).take 3).map Seg.dir) =
      ([.down, .up, .down], [.up, .down, .up]) ∧
    Center.CanSeedCenter segs043 0 = true ∧ Center.CanSeedCenter segs043 1 = true ∧
    (Center.window? segs043 0 3).map (fun z => (z.core.lo, z.core.hi)) = some (6121, 6123) ∧
    (Center.window? segs043 1 4).map (fun z => (z.core.lo, z.core.hi)) = some (6121, 6123) := by
  decide +kernel

end Chan.Audit.Cases.Fm85AuthorCases
