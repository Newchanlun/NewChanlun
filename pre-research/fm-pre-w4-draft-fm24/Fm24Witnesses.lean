module

public import Chan.Defs.Level.TrendType
public import Chan.Defs.Level.CarryNine
public import Chan.Defs.Alt.Zigzag

/-!
# M9 走势类型具体见证、紧性例与反例（FM-24 / #2695）

本文件为票 #2695（M9 `Chan.Defs.Level.TrendType`）提供内核可核验的具体见证，覆盖：
1. `classifyTrend` 无值情形（零中枢、外缘端点相触、三枢方向混杂）与不检查成核方向的见证；
2. 趋势段数下界紧性见证（一般 `AltSeq` 6 段、`Zigzag` 7 段、`TrendFormingProspect` 6 段）；
3. 多空对偶互换与盘整不变的具体核验；
4. 分解定理一、二与三连续块构成高一级中枢的正例及去前提反例；
5. 核不交而教义外缘相交不是趋势的见证，以及交替性两类无前提加强版的反例。
-/

@[expose] public section

namespace ChanTest.TrendTypeWitnesses

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level

/-! ## 基础构造辅助 -/

/-- 由方向、区间 `[lo, hi]` 与段序号 `i` 构造单个 `Seg Nat`，起止价按方向取端点。 -/
def mkSeg (d : Dir) (lo hi : Nat) (h : lo ≤ hi) (i : Nat) : Seg Nat :=
  match d with
  | .up => Seg.ofBounds .up ⟨lo, hi, h⟩ ⟨i, i + 1, Nat.le_succ i⟩ lo hi ⟨le_rfl, h⟩ ⟨h, le_rfl⟩
  | .down => Seg.ofBounds .down ⟨lo, hi, h⟩ ⟨i, i + 1, Nat.le_succ i⟩ hi lo ⟨h, le_rfl⟩ ⟨le_rfl, h⟩

/-- 由自然数价位表按相邻价位对构造共端段列。 -/
def polyNat (ps : List Nat) : List (Seg Nat) :=
  (ps.zip ps.tail).zipIdx.map fun ((a, b), i) =>
    Seg.ofBounds (if a < b then .up else .down)
      ⟨min a b, max a b, le_trans (min_le_left a b) (le_max_left a b)⟩
      ⟨i, i + 1, Nat.le_succ i⟩ a b
      ⟨min_le_left a b, le_max_left a b⟩
      ⟨min_le_right a b, le_max_right a b⟩

/-! ## 一、`classifyTrend` 无值情形与不检查成核方向（待证清单第 1、2 项） -/

/-- 2 段交替段列，长度不足 3，无法成核。 -/
def twoSegs : List (Seg Nat) :=
  [mkSeg .up 0 1 (by decide) 0, mkSeg .down 0 1 (by decide) 1]

/-- 3 段严格分离段列，无公共交，无法成核。 -/
def threeDisjointSegs : List (Seg Nat) :=
  [mkSeg .up 0 1 (by decide) 0, mkSeg .down 2 3 (by decide) 1, mkSeg .up 4 5 (by decide) 2]

/-- 2 段零中枢完成块。 -/
def finTwoZero : Finished twoSegs :=
  ⟨0, 2, by decide, [], by decide, by decide, by decide⟩

/-- 3 段无重叠零中枢完成块。 -/
def finThreeZero : Finished threeDisjointSegs :=
  ⟨0, 3, by decide, [], by decide, by decide, by decide⟩

/-- 零中枢完成块（2 段与 3 段无重叠）均满足 `classifyTrend = none`，反驳无前提的「每个完成块恰属一类」。 -/
theorem wit_zero_center_classify_none :
    classifyTrend finTwoZero = none ∧ classifyTrend finThreeZero = none := by
  decide +kernel

/-- 6 段两枢段列，两枢教义外缘分别为 `[0, 2]` 与 `[2, 4]`，在价位 `2` 恰相触。 -/
def touchHull6 : List (Seg Nat) :=
  [ mkSeg .up 0 2 (by decide) 0, mkSeg .down 0 2 (by decide) 1, mkSeg .up 0 2 (by decide) 2,
    mkSeg .down 2 4 (by decide) 3, mkSeg .up 2 4 (by decide) 4, mkSeg .down 2 4 (by decide) 5 ]

def touchC1 : Center Nat := (Center.window? touchHull6 0 3).get (by decide +kernel)
def touchC2 : Center Nat := (Center.window? touchHull6 3 6).get (by decide +kernel)

def finTouchHull6 : Finished touchHull6 :=
  ⟨0, 6, by decide, [touchC1, touchC2], by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 相邻两枢教义外缘恰相触（`hi = lo = 2`）时，`overlaps` 成立且 `classifyTrend = none`。 -/
theorem wit_touching_zZone_classify_none :
    touchC1.zZone.hull.hi = 2 ∧
    touchC2.zZone.hull.lo = 2 ∧
    overlaps touchC1.zZone.hull touchC2.zZone.hull ∧
    classifyTrend finTouchHull6 = none := by
  decide +kernel

/-- 9 段三枢方向混杂段列：前两枢教义外缘上移（`[0, 1]` 到 `[3, 4]`），后两枢下移（`[3, 4]` 到 `[0, 1]`）。 -/
def mixed9 : List (Seg Nat) :=
  [ mkSeg .up 0 1 (by decide) 0, mkSeg .down 0 1 (by decide) 1, mkSeg .up 0 1 (by decide) 2,
    mkSeg .down 3 4 (by decide) 3, mkSeg .up 3 4 (by decide) 4, mkSeg .down 3 4 (by decide) 5,
    mkSeg .up 0 1 (by decide) 6, mkSeg .down 0 1 (by decide) 7, mkSeg .up 0 1 (by decide) 8 ]

def mixedC1 : Center Nat := (Center.window? mixed9 0 3).get (by decide +kernel)
def mixedC2 : Center Nat := (Center.window? mixed9 3 6).get (by decide +kernel)
def mixedC3 : Center Nat := (Center.window? mixed9 6 9).get (by decide +kernel)

def finMixed9 : Finished mixed9 :=
  ⟨0, 9, by decide, [mixedC1, mixedC2, mixedC3],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 三枢方向混杂（前对 `gapUp`、后对 `gapDown`）时，`classifyTrend = none`。 -/
theorem wit_mixed_direction_classify_none :
    gapUp mixedC1.zZone.hull mixedC2.zZone.hull ∧
    gapDown mixedC2.zZone.hull mixedC3.zZone.hull ∧
    classifyTrend finMixed9 = none := by
  decide +kernel

/-- 6 段两枢段列，全部 6 段方向均为 `.down`，但两枢教义外缘从 `[0, 1]` 严格上移至 `[2, 3]`。 -/
def allDownSeedUp6 : List (Seg Nat) :=
  [ mkSeg .down 0 1 (by decide) 0, mkSeg .down 0 1 (by decide) 1, mkSeg .down 0 1 (by decide) 2,
    mkSeg .down 2 3 (by decide) 3, mkSeg .down 2 3 (by decide) 4, mkSeg .down 2 3 (by decide) 5 ]

def downSeedC1 : Center Nat := (Center.window? allDownSeedUp6 0 3).get (by decide +kernel)
def downSeedC2 : Center Nat := (Center.window? allDownSeedUp6 3 6).get (by decide +kernel)

def finAllDownSeedUp6 : Finished allDownSeedUp6 :=
  ⟨0, 6, by decide, [downSeedC1, downSeedC2],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 全部成核段方向均为 `.down` 时，只要教义外缘逐对 `gapUp`，`classifyTrend` 仍判为 `some .uptrend`；证实它不检查成核三段方向与走势方向的关系。 -/
theorem wit_all_down_seed_still_uptrend :
    (allDownSeedUp6.all fun s => s.dir == .down) = true ∧
    classifyTrend finAllDownSeedUp6 = some .uptrend := by
  decide +kernel

/-! ## 二、趋势段数下界紧性见证（待证清单第 3 项） -/

/-- 6 段严格交替段列（允许中枢间缺口），用于见证一般段列与 `AltSeq` 上趋势跨度下界 6 的紧性。 -/
def altUp6 : AltSeq Nat :=
  ⟨[ mkSeg .up 0 1 (by decide) 0, mkSeg .down 0 1 (by decide) 1, mkSeg .up 0 1 (by decide) 2,
     mkSeg .down 2 3 (by decide) 3, mkSeg .up 2 3 (by decide) 4, mkSeg .down 2 3 (by decide) 5 ],
   by decide +kernel⟩

def altUp6C1 : Center Nat := (Center.window? altUp6.items 0 3).get (by decide +kernel)
def altUp6C2 : Center Nat := (Center.window? altUp6.items 3 6).get (by decide +kernel)

def finAltUp6 : Finished altUp6.items :=
  ⟨0, 6, by decide, [altUp6C1, altUp6C2],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 在严格交替段列 `altUp6` 上，跨度为 6 的完成块可达 `some .uptrend`，见证一般下界 6 的紧性。 -/
theorem wit_altSeq_six_segs_uptrend_tight :
    finAltUp6.stop - finAltUp6.first = 6 ∧
    classifyTrend finAltUp6 = some .uptrend := by
  decide +kernel

/-- 7 段无缺口共端交替折线 `[3, 0, 2, 1, 6, 4, 5, 4]` 对应的 `Zigzag Nat`。 -/
def zigzagUp7 : Zigzag Nat :=
  ⟨⟨polyNat [3, 0, 2, 1, 6, 4, 5, 4], by decide +kernel⟩, by decide +kernel⟩

def zz7C1 : Center Nat := (Center.window? zigzagUp7.toAltSeq.items 0 3).get (by decide +kernel)
def zz7C1Ext : Center Nat := (Center.window? zigzagUp7.toAltSeq.items 0 4).get (by decide +kernel)
def zz7C2 : Center Nat := (Center.window? zigzagUp7.toAltSeq.items 4 7).get (by decide +kernel)

def finZigzagUp7WithGapSeg : Finished zigzagUp7.toAltSeq.items :=
  ⟨0, 7, by decide, [zz7C1, zz7C2],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def finZigzagUp7Ext : Finished zigzagUp7.toAltSeq.items :=
  ⟨0, 7, by decide, [zz7C1Ext, zz7C2],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 在 `Zigzag` 共端折线上，跨度为 7 的完成块可达 `some .uptrend`（带独立连接段与首枢延伸两划分均成立），见证 `Zigzag` 下界 7 的紧性。 -/
theorem wit_zigzag_seven_segs_uptrend_tight :
    finZigzagUp7WithGapSeg.stop - finZigzagUp7WithGapSeg.first = 7 ∧
    classifyTrend finZigzagUp7WithGapSeg = some .uptrend ∧
    finZigzagUp7Ext.stop - finZigzagUp7Ext.first = 7 ∧
    classifyTrend finZigzagUp7Ext = some .uptrend := by
  decide +kernel

/-- 6 段 `Zigzag Nat` 折线 `[10, 6, 9, 7, 15, 11, 18]`，用于 `TrendFormingProspect` 下界 6 的紧性见证。 -/
def prospect6 : Zigzag Nat :=
  ⟨⟨polyNat [10, 6, 9, 7, 15, 11, 18], by decide +kernel⟩, by decide +kernel⟩

def prospect6C1 : Center Nat := (Center.window? prospect6.toAltSeq.items 0 4).get (by decide +kernel)

/-- 在 6 段 `Zigzag` 折线上，`TrendFormingProspect` 在切点 5 为 `false`、在切点 6 为 `true`，见证下界 6 不可再少一步。 -/
theorem wit_trendFormingProspect_six_segs_tight :
    TrendFormingProspect prospect6.toAltSeq.items [prospect6C1] .up 5 = false ∧
    TrendFormingProspect prospect6.toAltSeq.items [prospect6C1] .up 6 = true := by
  decide +kernel

/-! ## 三、多空对偶具体核验（待证清单第 4 项） -/

/-- 3 段单枢盘整段列。 -/
def consol3 : List (Seg Nat) :=
  [mkSeg .up 0 2 (by decide) 0, mkSeg .down 0 2 (by decide) 1, mkSeg .up 0 2 (by decide) 2]

def consol3C : Center Nat := (Center.window? consol3 0 3).get (by decide +kernel)

def finConsol3 : Finished consol3 :=
  ⟨0, 3, by decide, [consol3C], by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 6 段下跌段列，两枢教义外缘由 `[2, 3]` 严格下移至 `[0, 1]`。 -/
def altDown6 : List (Seg Nat) :=
  [ mkSeg .down 2 3 (by decide) 0, mkSeg .up 2 3 (by decide) 1, mkSeg .down 2 3 (by decide) 2,
    mkSeg .up 0 1 (by decide) 3, mkSeg .down 0 1 (by decide) 4, mkSeg .up 0 1 (by decide) 5 ]

def altDown6C1 : Center Nat := (Center.window? altDown6 0 3).get (by decide +kernel)
def altDown6C2 : Center Nat := (Center.window? altDown6 3 6).get (by decide +kernel)

def finAltDown6 : Finished altDown6 :=
  ⟨0, 6, by decide, [altDown6C1, altDown6C2],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `altUp6` 经 `dualSeg` 与 `Center.dual` 映射后的对偶完成块。 -/
def finAltUp6Dual : Finished (altUp6.items.map dualSeg) :=
  ⟨0, 6, by decide, [altUp6C1.dual, altUp6C2.dual],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `altDown6` 经 `dualSeg` 与 `Center.dual` 映射后的对偶完成块。 -/
def finAltDown6Dual : Finished (altDown6.map dualSeg) :=
  ⟨0, 6, by decide, [altDown6C1.dual, altDown6C2.dual],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `consol3` 经 `dualSeg` 与 `Center.dual` 映射后的对偶完成块。 -/
def finConsol3Dual : Finished (consol3.map dualSeg) :=
  ⟨0, 3, by decide, [consol3C.dual],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 具体对偶见证：对偶将盘整保持为盘整，将上涨与下跌互换，并在 6 段形成前景例上将 `.up` 换为 `.down`。 -/
theorem wit_dual_swaps_uptrend_downtrend_and_keeps_consolidation :
    classifyTrend finConsol3 = some .consolidation ∧
    classifyTrend finConsol3Dual = some .consolidation ∧
    classifyTrend finAltUp6 = some .uptrend ∧
    classifyTrend finAltUp6Dual = some .downtrend ∧
    classifyTrend finAltDown6 = some .downtrend ∧
    classifyTrend finAltDown6Dual = some .uptrend ∧
    TrendFormingProspect (prospect6.toAltSeq.items.map dualSeg) [prospect6C1.dual] .down 6 = true := by
  decide +kernel

/-! ## 四、分解定理一、二、有限后继与三块高一级中枢（待证清单第 6 项） -/

/-- 3 段单枢盘整跨度为 3 且有分类，见证分解定理二下界 3 的紧性及分解定理一的正例。 -/
theorem wit_decomp_three_segs_consolidation_tight :
    finConsol3.stop - finConsol3.first = 3 ∧
    classifyTrend finConsol3 = some .consolidation ∧
    CanSeedCenter consol3 0 = true := by
  decide +kernel

/-- 3 段无重叠段列在所有位置均不能成核，且其唯一覆盖全段的完成块分类为 `none`（分解定理一无成核侧实例）。 -/
theorem wit_no_seed_no_classified_block :
    (∀ i, CanSeedCenter threeDisjointSegs i = false) ∧
    classifyTrend finThreeZero = none := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  cases i with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ m => simp [CanSeedCenter, threeDisjointSegs]

/-- 6 段盘整连接段列 `[0, 3)` 与 `[3, 6)`。 -/
def twoConsol6 : List (Seg Nat) :=
  [ mkSeg .up 0 2 (by decide) 0, mkSeg .down 0 2 (by decide) 1, mkSeg .up 0 2 (by decide) 2,
    mkSeg .down 0 2 (by decide) 3, mkSeg .up 0 2 (by decide) 4, mkSeg .down 0 2 (by decide) 5 ]

def tc6C1 : Center Nat := (Center.window? twoConsol6 0 3).get (by decide +kernel)
def tc6C2 : Center Nat := (Center.window? twoConsol6 3 6).get (by decide +kernel)

def finTC6First : Finished twoConsol6 :=
  ⟨0, 3, by decide, [tc6C1], by decide +kernel, by decide +kernel, by decide +kernel⟩

def finTC6Second : Finished twoConsol6 :=
  ⟨3, 6, by decide, [tc6C2], by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 有限后继可成核前提的满足实例：`finTC6First` 止于 3，位置 3 可成核，且存在紧接完成块 `finTC6Second` 有分类。 -/
theorem wit_next_block_exists_instance :
    CanSeedCenter twoConsol6 finTC6First.stop = true ∧
    finTC6Second.first = finTC6First.stop ∧
    classifyTrend finTC6Second = some .consolidation := by
  decide +kernel

/-- 9 段无缺口 `Zigzag Nat` 折线，切成 `[0, 3)`、`[3, 6)`、`[6, 9)` 三个盘整块，第三块值域与第一块重叠。 -/
def zzNineOverlap : Zigzag Nat :=
  ⟨⟨polyNat [0, 3, 1, 3, 2, 4, 2, 5, 2, 4], by decide +kernel⟩, by decide +kernel⟩

def znoB1 : Finished zzNineOverlap.toAltSeq.items :=
  ⟨0, 3, by decide, [(Center.window? zzNineOverlap.toAltSeq.items 0 3).get (by decide +kernel)],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def znoB2 : Finished zzNineOverlap.toAltSeq.items :=
  ⟨3, 6, by decide, [(Center.window? zzNineOverlap.toAltSeq.items 3 6).get (by decide +kernel)],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def znoB3 : Finished zzNineOverlap.toAltSeq.items :=
  ⟨6, 9, by decide, [(Center.window? zzNineOverlap.toAltSeq.items 6 9).get (by decide +kernel)],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 在 `Zigzag` 上三个紧接完成块满足第三块与第一块粗化值域重叠时，粗化后的三段构成高一级中枢窗口。 -/
theorem wit_three_blocks_zigzag_overlap_gives_higher_center :
    znoB1.stop = znoB2.first ∧ znoB2.stop = znoB3.first ∧
    classifyTrend znoB1 = some .consolidation ∧
    classifyTrend znoB2 = some .consolidation ∧
    classifyTrend znoB3 = some .consolidation ∧
    (match BlockRule.coarsen zzNineOverlap.toAltSeq.items znoB1.first znoB1.stop .firstSegment,
           BlockRule.coarsen zzNineOverlap.toAltSeq.items znoB2.first znoB2.stop .firstSegment,
           BlockRule.coarsen zzNineOverlap.toAltSeq.items znoB3.first znoB3.stop .firstSegment with
     | some s1, some s2, some s3 =>
       decide (overlaps s1.range s3.range) && (Center.window? [s1, s2, s3] 0 3).isSome
     | _, _, _ => false) = true := by
  decide +kernel

/-- 9 段阶梯上升无缺口 `Zigzag Nat` 折线，三个紧接盘整块相邻重叠，但第三块与第一块粗化值域不重叠。 -/
def zzNineDisjoint13 : Zigzag Nat :=
  ⟨⟨polyNat [0, 3, 1, 3, 2, 5, 4, 6, 5, 8], by decide +kernel⟩, by decide +kernel⟩

def zndB1 : Finished zzNineDisjoint13.toAltSeq.items :=
  ⟨0, 3, by decide, [(Center.window? zzNineDisjoint13.toAltSeq.items 0 3).get (by decide +kernel)],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def zndB2 : Finished zzNineDisjoint13.toAltSeq.items :=
  ⟨3, 6, by decide, [(Center.window? zzNineDisjoint13.toAltSeq.items 3 6).get (by decide +kernel)],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def zndB3 : Finished zzNineDisjoint13.toAltSeq.items :=
  ⟨6, 9, by decide, [(Center.window? zzNineDisjoint13.toAltSeq.items 6 9).get (by decide +kernel)],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 去掉「第三块与第一块重叠」前提的反例：三个紧接盘整块在 `Zigzag` 上相邻重叠，但第一块 `[0, 3]` 与第三块 `[4, 8]` 分离，不构成高一级中枢。 -/
theorem wit_three_blocks_zigzag_disjoint_no_higher_center :
    zndB1.stop = zndB2.first ∧ zndB2.stop = zndB3.first ∧
    (match BlockRule.coarsen zzNineDisjoint13.toAltSeq.items zndB1.first zndB1.stop .firstSegment,
           BlockRule.coarsen zzNineDisjoint13.toAltSeq.items zndB2.first zndB2.stop .firstSegment,
           BlockRule.coarsen zzNineDisjoint13.toAltSeq.items zndB3.first zndB3.stop .firstSegment with
     | some s1, some s2, some s3 =>
       decide (overlaps s1.range s2.range) &&
       decide (overlaps s2.range s3.range) &&
       !decide (overlaps s1.range s3.range) &&
       !(Center.window? [s1, s2, s3] 0 3).isSome
     | _, _, _ => false) = true := by
  decide +kernel

/-- 去掉相邻重叠前提的反例：三段值域 `[0, 0]`、`[1, 1]`、`[0, 0]` 满足第一与第三重叠，但与第二不相邻重叠，不能成核。 -/
theorem wit_three_segs_overlap13_without_adjacent_no_higher_center :
    let s1 := mkSeg .up 0 0 (by decide) 0
    let s2 := mkSeg .down 1 1 (by decide) 1
    let s3 := mkSeg .up 0 0 (by decide) 2
    overlaps s1.range s3.range ∧
    ¬ overlaps s1.range s2.range ∧
    CanSeedCenter [s1, s2, s3] 0 = false := by
  decide +kernel

/-! ## 五、核不交而教义外缘相交与交替性加强版反例（待证清单第 7 项） -/

/-- 6 段两枢段列：前枢核 `[0, 1]`、教义外缘 `[0, 3]`，后枢核 `[3, 4]`、教义外缘 `[2, 4]`，核分离而教义外缘相交。 -/
def coreDisjointZZoneOverlap6 : List (Seg Nat) :=
  [ mkSeg .up 0 3 (by decide) 0, mkSeg .down 0 1 (by decide) 1, mkSeg .up 0 1 (by decide) 2,
    mkSeg .down 2 4 (by decide) 3, mkSeg .up 3 4 (by decide) 4, mkSeg .down 3 4 (by decide) 5 ]

def cdzoC1 : Center Nat := (Center.window? coreDisjointZZoneOverlap6 0 3).get (by decide +kernel)
def cdzoC2 : Center Nat := (Center.window? coreDisjointZZoneOverlap6 3 6).get (by decide +kernel)

def finCoreDisjointZZoneOverlap6 : Finished coreDisjointZZoneOverlap6 :=
  ⟨0, 6, by decide, [cdzoC1, cdzoC2],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 项 7a 见证：两枢核严格分离（`gapUp cdzoC1.core cdzoC2.core`），教义外缘相交（`relPos = .expansionUp`、`expandsWith = true`），`classifyTrend = none` 而非趋势。 -/
theorem wit_core_disjoint_zZone_overlap_not_trend :
    gapUp cdzoC1.core cdzoC2.core ∧
    relPos cdzoC1.zZone cdzoC2.zZone = .expansionUp ∧
    expandsWith cdzoC1 cdzoC2 = true ∧
    classifyTrend finCoreDisjointZZoneOverlap6 = none := by
  decide +kernel

/-- 5 段段列：前 3 段成盘整完成块 `[0, 3)`，后 2 段无法再成核。 -/
def fiveTailNoSeed : List (Seg Nat) :=
  [ mkSeg .up 0 2 (by decide) 0, mkSeg .down 0 2 (by decide) 1, mkSeg .up 0 2 (by decide) 2,
    mkSeg .down 3 4 (by decide) 3, mkSeg .up 5 6 (by decide) 4 ]

def finFivePrefix : Finished fiveTailNoSeed :=
  ⟨0, 3, by decide, [(Center.window? fiveTailNoSeed 0 3).get (by decide +kernel)],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 项 7b 反例一（无后续前提加强版）：完成块 `finFivePrefix` 分类为盘整且后方尚有未分残余段（`3 < 5`），但不存在任何起于 `3` 且 `classifyTrend` 有值的下一个完成块。 -/
theorem wit_alternation_no_successor_counterexample :
    classifyTrend finFivePrefix = some .consolidation ∧
    finFivePrefix.stop < fiveTailNoSeed.length ∧
    ¬ ∃ b' : Finished fiveTailNoSeed,
      b'.first = finFivePrefix.stop ∧ (classifyTrend b').isSome = true := by
  refine ⟨by decide +kernel, by decide, ?_⟩
  rintro ⟨b', hfirst, hsome⟩
  have hstop_le : b'.stop ≤ 5 := b'.bounded.2
  cases hcs : b'.centers with
  | nil => simp [classifyTrend, hcs] at hsome
  | cons z rest =>
    have hzin : z ∈ b'.centers := by simp [hcs]
    obtain ⟨h1, h2, _⟩ := b'.inside z hzin
    have hzlen : z.start + 3 ≤ z.stop := by
      simp [Center.stop, Center.cover]
      omega
    have hfirst3 : b'.first = 3 := hfirst
    omega

/-- 15 段无缺口 `Zigzag Nat` 折线，可切分为首尾相接的两个上涨完成块 `[0, 7)` 与 `[7, 15)`。 -/
def zzFifteenTwoUptrends : Zigzag Nat :=
  ⟨⟨polyNat [3, 0, 2, 1, 6, 4, 5, 4, 10, 7, 9, 8, 15, 12, 14, 13], by decide +kernel⟩,
   by decide +kernel⟩

def z15C1 : Center Nat := (Center.window? zzFifteenTwoUptrends.toAltSeq.items 0 3).get (by decide +kernel)
def z15C2 : Center Nat := (Center.window? zzFifteenTwoUptrends.toAltSeq.items 4 7).get (by decide +kernel)
def z15C3 : Center Nat := (Center.window? zzFifteenTwoUptrends.toAltSeq.items 7 11).get (by decide +kernel)
def z15C4 : Center Nat := (Center.window? zzFifteenTwoUptrends.toAltSeq.items 12 15).get (by decide +kernel)

def finZ15First : Finished zzFifteenTwoUptrends.toAltSeq.items :=
  ⟨0, 7, by decide, [z15C1, z15C2],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def finZ15Second : Finished zzFifteenTwoUptrends.toAltSeq.items :=
  ⟨7, 15, by decide, [z15C3, z15C4],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 项 7b 反例二（无合并与转折前提加强版）：存在首尾相接的两个盘整完成块，也存在 `Zigzag` 上首尾相接的两个上涨完成块，否定现行 `Finished` 上「相邻完成块类别必不相同」的无前提加强版。 -/
theorem wit_alternation_same_kind_adjacent_blocks :
    (finTC6First.stop = finTC6Second.first ∧
      classifyTrend finTC6First = some .consolidation ∧
      classifyTrend finTC6Second = some .consolidation) ∧
    (finZ15First.stop = finZ15Second.first ∧
      classifyTrend finZ15First = some .uptrend ∧
      classifyTrend finZ15Second = some .uptrend) := by
  decide +kernel

end ChanTest.TrendTypeWitnesses
