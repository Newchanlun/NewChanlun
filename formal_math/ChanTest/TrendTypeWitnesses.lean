module

public import Chan.Defs.Level.TrendType
public import Chan.Defs.Level.CarryNine
public import Chan.Defs.Alt.Zigzag

/-! # 走势类型具体见证、紧性例与反例

本文件收录 `Chan.Defs.Level.TrendType` 相关的具体见证与反例，涵盖以下主题：
1. `classifyTrend` 无值情形（零中枢、教义外缘端点相触、三枢方向混杂）以及全向下成核段列的分类见证；
2. 趋势跨度下界紧性见证（`AltSeq` 6 段、`Zigzag` 7 段）与 `TrendFormingProspect` 切点下界 6 的紧性见证；
3. 多空对偶在具体盘整、上涨、下跌与形成前景实例上的核验；
4. 有分类完成块链正例与无成核段列实例、跨度下界 3 的紧性见证、有限后继完成块实例，以及三连续块与三段成核的正例和去前提反例；
5. 相邻两枢满足 `expandsWith` 时的分类见证，以及有限段列上后继残余段不足成核与同类完成块相邻的具体反例。 -/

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

/-! ## 一、`classifyTrend` 无值情形与不检查成核方向 -/

/-- 手工给定的 2 段交替段列，两段值域均为 `[0, 1]`。 -/
def twoSegs : List (Seg Nat) :=
  [mkSeg .up 0 1 (by decide) 0, mkSeg .down 0 1 (by decide) 1]

/-- 手工给定的 3 段交替段列，值域依次为 `[0, 1]`、`[2, 3]`、`[4, 5]`。 -/
def threeDisjointSegs : List (Seg Nat) :=
  [mkSeg .up 0 1 (by decide) 0, mkSeg .down 2 3 (by decide) 1, mkSeg .up 4 5 (by decide) 2]

/-- 手工给定在 `twoSegs` 上的 `[0, 2)` 零中枢完成块。 -/
def finTwoZero : Finished twoSegs :=
  ⟨0, 2, by decide, [], by decide, by decide, by decide⟩

/-- 手工给定在 `threeDisjointSegs` 上的 `[0, 3)` 零中枢完成块。 -/
def finThreeZero : Finished threeDisjointSegs :=
  ⟨0, 3, by decide, [], by decide, by decide, by decide⟩

/-- 在手工给定的零中枢完成块 `finTwoZero` 与 `finThreeZero` 上，两者均满足 `classifyTrend = none`，可作为无前提「每个完成块都有分类」的反例。 -/
theorem wit_zero_center_classify_none :
    classifyTrend finTwoZero = none ∧ classifyTrend finThreeZero = none := by
  decide +kernel

/-- 手工给定的 6 段交替段列：前 3 段值域均为 `[0, 2]`，后 3 段值域均为 `[2, 4]`。 -/
def touchHull6 : List (Seg Nat) :=
  [ mkSeg .up 0 2 (by decide) 0, mkSeg .down 0 2 (by decide) 1, mkSeg .up 0 2 (by decide) 2,
    mkSeg .down 2 4 (by decide) 3, mkSeg .up 2 4 (by decide) 4, mkSeg .down 2 4 (by decide) 5 ]

def touchC1 : Center Nat := (Center.window? touchHull6 0 3).get (by decide +kernel)
def touchC2 : Center Nat := (Center.window? touchHull6 3 6).get (by decide +kernel)

def finTouchHull6 : Finished touchHull6 :=
  ⟨0, 6, by decide, [touchC1, touchC2], by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 在手工给定的两枢完成块 `finTouchHull6`（中枢 `touchC1`、`touchC2`）上，
`touchC1.zZone.hull.hi = 2` 且 `touchC2.zZone.hull.lo = 2`，
两枢教义外缘满足 `overlaps` 且 `classifyTrend finTouchHull6 = none`。 -/
theorem wit_touching_zZone_classify_none :
    touchC1.zZone.hull.hi = 2 ∧
    touchC2.zZone.hull.lo = 2 ∧
    overlaps touchC1.zZone.hull touchC2.zZone.hull ∧
    classifyTrend finTouchHull6 = none := by
  decide +kernel

/-- 手工给定的 9 段交替段列：三组连续 3 段的值域依次为 `[0, 1]`、`[3, 4]`、`[0, 1]`。 -/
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

/-- 在手工给定的三枢完成块 `finMixed9`（中枢 `mixedC1`、`mixedC2`、`mixedC3`）上，前对教义外缘满足 `gapUp`、后对满足 `gapDown`，
且 `classifyTrend finMixed9 = none`。 -/
theorem wit_mixed_direction_classify_none :
    gapUp mixedC1.zZone.hull mixedC2.zZone.hull ∧
    gapDown mixedC2.zZone.hull mixedC3.zZone.hull ∧
    classifyTrend finMixed9 = none := by
  decide +kernel

/-- 手工给定的 6 段非交替段列：全部 6 段方向均为 `.down`，前 3 段值域为 `[0, 1]`，后 3 段值域为 `[2, 3]`。 -/
def allDownSeedUp6 : List (Seg Nat) :=
  [ mkSeg .down 0 1 (by decide) 0, mkSeg .down 0 1 (by decide) 1, mkSeg .down 0 1 (by decide) 2,
    mkSeg .down 2 3 (by decide) 3, mkSeg .down 2 3 (by decide) 4, mkSeg .down 2 3 (by decide) 5 ]

def downSeedC1 : Center Nat := (Center.window? allDownSeedUp6 0 3).get (by decide +kernel)
def downSeedC2 : Center Nat := (Center.window? allDownSeedUp6 3 6).get (by decide +kernel)

def finAllDownSeedUp6 : Finished allDownSeedUp6 :=
  ⟨0, 6, by decide, [downSeedC1, downSeedC2],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 在手工给定的非交替段列 `allDownSeedUp6` 及其完成块 `finAllDownSeedUp6` 上，段列中每段方向均为 `.down`，
而 `classifyTrend finAllDownSeedUp6 = some .uptrend`，具体见证 `classifyTrend` 不约束成核段方向。 -/
theorem wit_all_down_seed_still_uptrend :
    (allDownSeedUp6.all fun s => s.dir == .down) = true ∧
    classifyTrend finAllDownSeedUp6 = some .uptrend := by
  decide +kernel

/-! ## 二、趋势跨度与 `TrendFormingProspect` 切点下界紧性见证 -/

/-- 手工给定的 6 段 `AltSeq Nat`：前 3 段值域为 `[0, 1]`，后 3 段值域为 `[2, 3]`，前后两组间存在缺口。 -/
def altUp6 : AltSeq Nat :=
  ⟨[ mkSeg .up 0 1 (by decide) 0, mkSeg .down 0 1 (by decide) 1, mkSeg .up 0 1 (by decide) 2,
     mkSeg .down 2 3 (by decide) 3, mkSeg .up 2 3 (by decide) 4, mkSeg .down 2 3 (by decide) 5 ],
   by decide +kernel⟩

def altUp6C1 : Center Nat := (Center.window? altUp6.items 0 3).get (by decide +kernel)
def altUp6C2 : Center Nat := (Center.window? altUp6.items 3 6).get (by decide +kernel)

def finAltUp6 : Finished altUp6.items :=
  ⟨0, 6, by decide, [altUp6C1, altUp6C2],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 在手工给定的交替段列 `altUp6` 及其完成块 `finAltUp6` 上，
跨度 `finAltUp6.stop - finAltUp6.first = 6` 且 `classifyTrend finAltUp6 = some .uptrend`，
见证一般段列与 `AltSeq` 上趋势跨度下界 6 的紧性。 -/
theorem wit_altSeq_six_segs_uptrend_tight :
    finAltUp6.stop - finAltUp6.first = 6 ∧
    classifyTrend finAltUp6 = some .uptrend := by
  decide +kernel

/-- 由手工给定价位表 `[3, 0, 2, 1, 6, 4, 5, 4]` 构造的 7 段共端交替折线 `Zigzag Nat`。 -/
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

/-- 在手工给定的 `Zigzag` 折线 `zigzagUp7` 上，
手给的两个完成块 `finZigzagUp7WithGapSeg`（带独立连接段）与 `finZigzagUp7Ext`（首枢延伸）跨度均为 7 且 `classifyTrend` 均为 `some .uptrend`，
见证 `Zigzag` 上趋势跨度下界 7 的紧性。 -/
theorem wit_zigzag_seven_segs_uptrend_tight :
    finZigzagUp7WithGapSeg.stop - finZigzagUp7WithGapSeg.first = 7 ∧
    classifyTrend finZigzagUp7WithGapSeg = some .uptrend ∧
    finZigzagUp7Ext.stop - finZigzagUp7Ext.first = 7 ∧
    classifyTrend finZigzagUp7Ext = some .uptrend := by
  decide +kernel

/-- 由手工给定价位表 `[10, 6, 9, 7, 15, 11, 18]` 构造的 6 段 `Zigzag Nat` 折线。 -/
def prospect6 : Zigzag Nat :=
  ⟨⟨polyNat [10, 6, 9, 7, 15, 11, 18], by decide +kernel⟩, by decide +kernel⟩

def prospect6C1 : Center Nat := (Center.window? prospect6.toAltSeq.items 0 4).get (by decide +kernel)

/-- 在手工给定的 `Zigzag` 折线 `prospect6` 与手给单枢 `prospect6C1` 上，
方向 `.up` 的 `TrendFormingProspect` 在切点 5 为 `false`、在切点 6 为 `true`，见证切点下界 6 的紧性。 -/
theorem wit_trendFormingProspect_six_segs_tight :
    TrendFormingProspect prospect6.toAltSeq.items [prospect6C1] .up 5 = false ∧
    TrendFormingProspect prospect6.toAltSeq.items [prospect6C1] .up 6 = true := by
  decide +kernel

/-! ## 三、多空对偶具体核验 -/

/-- 手工给定的 3 段交替段列，三段值域均为 `[0, 2]`。 -/
def consol3 : List (Seg Nat) :=
  [mkSeg .up 0 2 (by decide) 0, mkSeg .down 0 2 (by decide) 1, mkSeg .up 0 2 (by decide) 2]

def consol3C : Center Nat := (Center.window? consol3 0 3).get (by decide +kernel)

def finConsol3 : Finished consol3 :=
  ⟨0, 3, by decide, [consol3C], by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 手工给定的 6 段交替段列：前 3 段值域均为 `[2, 3]`，后 3 段值域均为 `[0, 1]`。 -/
def altDown6 : List (Seg Nat) :=
  [ mkSeg .down 2 3 (by decide) 0, mkSeg .up 2 3 (by decide) 1, mkSeg .down 2 3 (by decide) 2,
    mkSeg .up 0 1 (by decide) 3, mkSeg .down 0 1 (by decide) 4, mkSeg .up 0 1 (by decide) 5 ]

def altDown6C1 : Center Nat := (Center.window? altDown6 0 3).get (by decide +kernel)
def altDown6C2 : Center Nat := (Center.window? altDown6 3 6).get (by decide +kernel)

def finAltDown6 : Finished altDown6 :=
  ⟨0, 6, by decide, [altDown6C1, altDown6C2],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 手工给定在 `altUp6.items.map dualSeg` 上的 `[0, 6)` 对偶完成块，中枢取 `altUp6C1.dual` 与 `altUp6C2.dual`。 -/
def finAltUp6Dual : Finished (altUp6.items.map dualSeg) :=
  ⟨0, 6, by decide, [altUp6C1.dual, altUp6C2.dual],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 手工给定在 `altDown6.map dualSeg` 上的 `[0, 6)` 对偶完成块，中枢取 `altDown6C1.dual` 与 `altDown6C2.dual`。 -/
def finAltDown6Dual : Finished (altDown6.map dualSeg) :=
  ⟨0, 6, by decide, [altDown6C1.dual, altDown6C2.dual],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 手工给定在 `consol3.map dualSeg` 上的 `[0, 3)` 对偶完成块，中枢取 `consol3C.dual`。 -/
def finConsol3Dual : Finished (consol3.map dualSeg) :=
  ⟨0, 3, by decide, [consol3C.dual],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 在手工给定的具体实例上核验对偶：`finConsol3` 与 `finConsol3Dual` 均判为 `some .consolidation`，
`finAltUp6` 与 `finAltUp6Dual` 分别判为 `some .uptrend` 与 `some .downtrend`，
`finAltDown6` 与 `finAltDown6Dual` 分别判为 `some .downtrend` 与 `some .uptrend`，
且 `prospect6` 与 `prospect6C1` 取对偶后在方向 `.down`、切点 6 处 `TrendFormingProspect` 为 `true`。 -/
theorem wit_dual_swaps_uptrend_downtrend_and_keeps_consolidation :
    classifyTrend finConsol3 = some .consolidation ∧
    classifyTrend finConsol3Dual = some .consolidation ∧
    classifyTrend finAltUp6 = some .uptrend ∧
    classifyTrend finAltUp6Dual = some .downtrend ∧
    classifyTrend finAltDown6 = some .downtrend ∧
    classifyTrend finAltDown6Dual = some .uptrend ∧
    TrendFormingProspect (prospect6.toAltSeq.items.map dualSeg) [prospect6C1.dual] .down 6 = true := by
  decide +kernel

/-! ## 四、有限段列分解、有限后继与三块高一级中枢见证 -/

/-- 在手工给定的段列 `consol3` 及其完成块 `finConsol3` 上，跨度 `finConsol3.stop - finConsol3.first = 3`、
`classifyTrend finConsol3 = some .consolidation` 且 `CanSeedCenter consol3 0 = true`，
见证有分类完成块跨度下界 3 的紧性及存在可成核窗口的正例。 -/
theorem wit_decomp_three_segs_consolidation_tight :
    finConsol3.stop - finConsol3.first = 3 ∧
    classifyTrend finConsol3 = some .consolidation ∧
    CanSeedCenter consol3 0 = true := by
  decide +kernel

/-- 在手工给定的无重叠段列 `threeDisjointSegs` 上，对任意位置 `i` 均有 `CanSeedCenter threeDisjointSegs i = false`，
且其手给完成块 `finThreeZero` 满足 `classifyTrend finThreeZero = none`（无成核段列的实例）。 -/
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

/-- 手工给定的 6 段交替段列，全部 6 段值域均为 `[0, 2]`。 -/
def twoConsol6 : List (Seg Nat) :=
  [ mkSeg .up 0 2 (by decide) 0, mkSeg .down 0 2 (by decide) 1, mkSeg .up 0 2 (by decide) 2,
    mkSeg .down 0 2 (by decide) 3, mkSeg .up 0 2 (by decide) 4, mkSeg .down 0 2 (by decide) 5 ]

def tc6C1 : Center Nat := (Center.window? twoConsol6 0 3).get (by decide +kernel)
def tc6C2 : Center Nat := (Center.window? twoConsol6 3 6).get (by decide +kernel)

def finTC6First : Finished twoConsol6 :=
  ⟨0, 3, by decide, [tc6C1], by decide +kernel, by decide +kernel, by decide +kernel⟩

def finTC6Second : Finished twoConsol6 :=
  ⟨3, 6, by decide, [tc6C2], by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 在手工给定的段列 `twoConsol6` 与手给完成块 `finTC6First`、`finTC6Second` 上，
`CanSeedCenter twoConsol6 finTC6First.stop = true`，`finTC6Second.first = finTC6First.stop`，
且 `classifyTrend finTC6Second = some .consolidation`，作为有限后继可成核前提的满足实例。 -/
theorem wit_next_block_exists_instance :
    CanSeedCenter twoConsol6 finTC6First.stop = true ∧
    finTC6Second.first = finTC6First.stop ∧
    classifyTrend finTC6Second = some .consolidation := by
  decide +kernel

/-- 由手工给定价位表 `[0, 3, 1, 3, 2, 4, 2, 5, 2, 4]` 构造的 9 段共端交替折线 `Zigzag Nat`。 -/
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

/-- 在手工给定的 `Zigzag` 折线 `zzNineOverlap` 及三个首尾相接的手给盘整完成块 `znoB1`、`znoB2`、`znoB3` 上，
经 `.firstSegment` 粗化得到三段 `s1`、`s2`、`s3` 后，
满足 `overlaps s1.range s3.range` 且 `(Center.window? [s1, s2, s3] 0 3).isSome = true`。 -/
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

/-- 由手工给定价位表 `[3, 0, 2, 1, 5, 4, 6, 4, 7, 5]` 构造的 9 段共端交替折线 `Zigzag Nat`。 -/
def zzNineDisjoint13 : Zigzag Nat :=
  ⟨⟨polyNat [3, 0, 2, 1, 5, 4, 6, 4, 7, 5], by decide +kernel⟩, by decide +kernel⟩

def zndB1 : Finished zzNineDisjoint13.toAltSeq.items :=
  ⟨0, 3, by decide, [(Center.window? zzNineDisjoint13.toAltSeq.items 0 3).get (by decide +kernel)],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def zndB2 : Finished zzNineDisjoint13.toAltSeq.items :=
  ⟨3, 6, by decide, [(Center.window? zzNineDisjoint13.toAltSeq.items 3 6).get (by decide +kernel)],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def zndB3 : Finished zzNineDisjoint13.toAltSeq.items :=
  ⟨6, 9, by decide, [(Center.window? zzNineDisjoint13.toAltSeq.items 6 9).get (by decide +kernel)],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 在手工给定的 `Zigzag` 折线 `zzNineDisjoint13` 及三个首尾相接的手给完成块 `zndB1`、`zndB2`、`zndB3` 上，
经 `.firstSegment` 粗化得到三段 `s1`、`s2`、`s3` 后，相邻两对均满足 `overlaps`，
但 `s1.range` 与 `s3.range` 不重叠且 `(Center.window? [s1, s2, s3] 0 3).isSome = false`，作为去掉首尾重叠前提的反例。 -/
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

/-- 在手工给定的三段 `s1`（`[0, 0]`）、`s2`（`[1, 1]`）、`s3`（`[0, 0]`）上，
满足 `overlaps s1.range s3.range` 与 `¬ overlaps s1.range s2.range`，
且 `CanSeedCenter [s1, s2, s3] 0 = false`，作为去掉相邻重叠前提的反例。 -/
theorem wit_three_segs_overlap13_without_adjacent_no_higher_center :
    let s1 := mkSeg .up 0 0 (by decide) 0
    let s2 := mkSeg .down 1 1 (by decide) 1
    let s3 := mkSeg .up 0 0 (by decide) 2
    overlaps s1.range s3.range ∧
    ¬ overlaps s1.range s2.range ∧
    CanSeedCenter [s1, s2, s3] 0 = false := by
  decide +kernel

/-! ## 五、核分离而教义外缘相交见证与有限段列后继、同类相邻反例 -/

/-- 手工给定的 6 段交替段列：前 3 段值域依次为 `[0, 3]`、`[0, 1]`、`[0, 1]`，后 3 段值域依次为 `[2, 4]`、`[3, 4]`、`[3, 4]`。 -/
def coreDisjointZZoneOverlap6 : List (Seg Nat) :=
  [ mkSeg .up 0 3 (by decide) 0, mkSeg .down 0 1 (by decide) 1, mkSeg .up 0 1 (by decide) 2,
    mkSeg .down 2 4 (by decide) 3, mkSeg .up 3 4 (by decide) 4, mkSeg .down 3 4 (by decide) 5 ]

def cdzoC1 : Center Nat := (Center.window? coreDisjointZZoneOverlap6 0 3).get (by decide +kernel)
def cdzoC2 : Center Nat := (Center.window? coreDisjointZZoneOverlap6 3 6).get (by decide +kernel)

def finCoreDisjointZZoneOverlap6 : Finished coreDisjointZZoneOverlap6 :=
  ⟨0, 6, by decide, [cdzoC1, cdzoC2],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 在手工给定的两枢完成块 `finCoreDisjointZZoneOverlap6`（中枢 `cdzoC1`、`cdzoC2`）上，
满足 `gapUp cdzoC1.core cdzoC2.core`、`relPos cdzoC1.zZone cdzoC2.zZone = .expansionUp`、
`expandsWith cdzoC1 cdzoC2 = true`，且 `classifyTrend finCoreDisjointZZoneOverlap6 = none`。 -/
theorem wit_core_disjoint_zZone_overlap_not_trend :
    gapUp cdzoC1.core cdzoC2.core ∧
    relPos cdzoC1.zZone cdzoC2.zZone = .expansionUp ∧
    expandsWith cdzoC1 cdzoC2 = true ∧
    classifyTrend finCoreDisjointZZoneOverlap6 = none := by
  decide +kernel

/-- 手工给定的 5 段交替段列：前 3 段值域均为 `[0, 2]`，后 2 段值域依次为 `[3, 4]`、`[5, 6]`。 -/
def fiveTailNoSeed : List (Seg Nat) :=
  [ mkSeg .up 0 2 (by decide) 0, mkSeg .down 0 2 (by decide) 1, mkSeg .up 0 2 (by decide) 2,
    mkSeg .down 3 4 (by decide) 3, mkSeg .up 5 6 (by decide) 4 ]

def finFivePrefix : Finished fiveTailNoSeed :=
  ⟨0, 3, by decide, [(Center.window? fiveTailNoSeed 0 3).get (by decide +kernel)],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- 有限段列上的后继反例（针对「有未分残余段即必有下一个有分类完成块」这一有限版加强，
而非无活性前提的高级中枢命题）：在手工给定的段列 `fiveTailNoSeed` 与手给完成块 `finFivePrefix` 上，
`classifyTrend finFivePrefix = some .consolidation` 且 `finFivePrefix.stop < fiveTailNoSeed.length`，
但不存在起于 `finFivePrefix.stop` 且 `classifyTrend` 有值的完成块 `b'`。 -/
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
    have hfirst3 : b'.first = 3 := hfirst
    omega

/-- 由手工给定价位表 `[3, 0, 2, 1, 6, 4, 5, 4, 10, 7, 9, 8, 15, 12, 14, 13]` 构造的 15 段共端交替折线 `Zigzag Nat`。 -/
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

/-- 有限段列上的同类相邻反例（针对「现行 `Finished` 上相邻完成块类别必不相同」这一有限版加强，而非无活性前提的高级中枢命题）：在手工给定的完成块对 `finTC6First`、
`finTC6Second` 上两者首尾相接且均判为 `some .consolidation`，
在手给 `Zigzag` 折线 `zzFifteenTwoUptrends` 的完成块对 `finZ15First`、
`finZ15Second` 上两者首尾相接且均判为 `some .uptrend`。 -/
theorem wit_alternation_same_kind_adjacent_blocks :
    (finTC6First.stop = finTC6Second.first ∧
      classifyTrend finTC6First = some .consolidation ∧
      classifyTrend finTC6Second = some .consolidation) ∧
    (finZ15First.stop = finZ15Second.first ∧
      classifyTrend finZ15First = some .uptrend ∧
      classifyTrend finZ15Second = some .uptrend) := by
  decide +kernel

end ChanTest.TrendTypeWitnesses
