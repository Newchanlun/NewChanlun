module

public import Chan.Defs.Level.CarryNine
public import Chan.Defs.Level.TrendType

/-!
# FM-22 默认九段进位规则具体见证与分离反例

本文件为票 #2667 提供内核可判定的具体见证，覆盖：
1. 块内连续延伸界 9（默认档）与 10（独立进入段档）的紧性，以及总块长可超 9 的分离；
2. 扫描器在线与离线 T 档在第二分量上的分离，以及非交替段列上 F 档与 T 档的分离；
3. 途径二正例见证（正式第三类事件与按 `zZone` 扩展）；
4. 标准上涨折线经典判例（全包络误判扩展而 `zZone` 判上涨、默认规则不判升级）；
5. 默认规则多升级候选时由 `score = 2` 唯一占优打破多候选的见证。
-/

@[expose] public section

namespace ChanTest.CarryNineWitnesses

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level

/-- 由自然数价位表构造相邻端点相接的段列。 -/
def polyNat (ps : List Nat) : List (Seg Nat) :=
  (ps.zip ps.tail).zipIdx.map fun ((a, b), i) =>
    Seg.ofBounds (if a < b then .up else .down)
      ⟨min a b, max a b, le_trans (min_le_left a b) (le_max_left a b)⟩
      ⟨i, i + 1, Nat.le_succ i⟩ a b
      ⟨min_le_left a b, le_max_left a b⟩
      ⟨min_le_right a b, le_max_right a b⟩

/-- 独立进入段对照参数档（其余沿用默认）。 -/
def reqEntryParams : CarryNineParams :=
  { CarryNineParams.default with entry := .requireEntry }

/-- 9 段平震严格交替折线，用于默认档延伸界 9 的紧性见证。 -/
def flat9Segs : List (Seg Nat) := polyNat [0, 1, 0, 1, 0, 1, 0, 1, 0, 1]

/-- 10 段平震严格交替折线，用于独立进入段档延伸界 10 的紧性见证。 -/
def flat10Segs : List (Seg Nat) := polyNat [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]

/-- 10 段带 1 段前导的九段进位严格交替折线，总块长为 10 而单核连续延伸为 9。 -/
def leadPlusNineSegs : List (Seg Nat) := polyNat [10, 20, 0, 1, 0, 1, 0, 1, 0, 1, 0]

/-- 7 段严格交替折线，既见证途径二向下扩展升级，又分离离线与在线 T 档的第二分量。 -/
def pullback7Segs : List (Seg Nat) := polyNat [0, 3, 2, 3, 0, 1, 0, 1]

/-- 7 段非交替共端路径，用于分离扫描器 `requireThird = false` 档与 `requireThird = true` 档。 -/
def nonAlt7Segs : List (Seg Nat) := polyNat [0, 1, 0, 2, 3, 0, 2, 3]

/-- 经典 7 段标准两枢上涨折线（10->6->9->7->20->16->19->17）。 -/
def standardUp7Segs : List (Seg Nat) := polyNat [10, 6, 9, 7, 20, 16, 19, 17]

/-- 8 段严格交替折线，在默认规则下同时产生 `score = 2` 与 `score = 1` 两个升级候选。 -/
def multiUpgrade8Segs : List (Seg Nat) := polyNat [4, 5, 3, 4, 1, 3, 2, 3, 0]

/-- 第 2 项紧性见证（默认档）：在 9 段平震折线 `flat9Segs` 上，默认规则给出块尾 `[(9, 2)]`，
满足 `CarryBounded ... 9 = true` 但 `CarryBounded ... 8 = false`。 -/
theorem default_carryBound_tight_at_9 :
    (carryNineRule.{0} CarryNineParams.default).ends 0 flat9Segs [] 0 = [(9, 2)] ∧
    CarryBounded (carryNineRule.{0} CarryNineParams.default) 9 0 flat9Segs [] 0 = true ∧
    CarryBounded (carryNineRule.{0} CarryNineParams.default) 8 0 flat9Segs [] 0 = false := by
  decide +kernel

/-- 第 2 项紧性见证（独立进入段档）：在 10 段平震折线 `flat10Segs` 上，独立进入段档给出块尾 `[(10, 2)]`，
满足 `CarryBounded ... 10 = true` 但 `CarryBounded ... 9 = false`。 -/
theorem requireEntry_carryBound_tight_at_10 :
    (carryNineRule.{0} reqEntryParams).ends 0 flat10Segs [] 0 = [(10, 2)] ∧
    CarryBounded (carryNineRule.{0} reqEntryParams) 10 0 flat10Segs [] 0 = true ∧
    CarryBounded (carryNineRule.{0} reqEntryParams) 9 0 flat10Segs [] 0 = false := by
  decide +kernel

/-- 第 2 项单核延伸界与总块长界分离见证：在 1 段前导加 9 段同核的 `leadPlusNineSegs` 上，
默认规则给出块尾 `[(10, 2)]`，满足 `CarryBounded ... 9 = true` 而 `BlockLengthBounded ... 9 = false`。 -/
theorem default_blockLength_exceeds_9_with_lead :
    (carryNineRule.{0} CarryNineParams.default).ends 0 leadPlusNineSegs [] 0 = [(10, 2)] ∧
    CarryBounded (carryNineRule.{0} CarryNineParams.default) 9 0 leadPlusNineSegs [] 0 = true ∧
    BlockLengthBounded (carryNineRule.{0} CarryNineParams.default) 9 0 leadPlusNineSegs [] 0 = false := by
  decide +kernel

/-- 第 3 项在线与离线 T 档分离见证：在 `pullback7Segs` 上，最大延伸枢 `[0, 4)` 的 `departureIndex? .down` 为 `some 3`，
离线 T 档返回 `some (4, true)`，在线 T 档返回 `some (4, false)`（切点均为 4，第二分量分离）。 -/
theorem scanner_online_vs_offline_hasExp_sep :
    ((Center.window? pullback7Segs 0 (0 + extRun pullback7Segs 0)).map fun z =>
      (z.stop, z.departureIndex? .up pullback7Segs <|> z.departureIndex? .down pullback7Segs)) =
      some (4, some 3) ∧
    firstBreakOrExpand? pullback7Segs 0 true = some (4, true) ∧
    firstOnlineBreakOrExpand? pullback7Segs 0 true = some (4, false) := by
  decide +kernel

/-- 第 3 项非交替路径上 F 档与 T 档分离见证：在 `nonAlt7Segs` 上，
最大延伸枢的 `departureIndex?` 与离线 T 档均为 `none`，而 F 档返回 `some (3, true)`。 -/
theorem scanner_nonAlt_false_vs_true_sep :
    ((Center.window? nonAlt7Segs 0 (0 + extRun nonAlt7Segs 0)).bind fun z =>
      z.departureIndex? .up nonAlt7Segs <|> z.departureIndex? .down nonAlt7Segs) = none ∧
    firstBreakOrExpand? nonAlt7Segs 0 true = none ∧
    firstBreakOrExpand? nonAlt7Segs 0 false = some (3, true) := by
  decide +kernel

/-- 第 4 项途径二正例见证：在 `pullback7Segs` 上，`earlyTimingPullback` 于 `j = 7` 为真，
默认规则评分 `some 2`，前枢 `[0, 4)` 在 `k = 3` 处满足正式向下第三类事件，
后枢 `[4, 7)` 与前枢按 `zZone` 为 `.expansionDown`。 -/
theorem pullback_witness_third_and_zZone :
    earlyTimingPullback pullback7Segs 0 7 = true ∧
    carryScore CarryNineParams.default pullback7Segs [] 0 7 = some 2 ∧
    ((Center.window? pullback7Segs 0 4).bind fun z =>
      (Center.window? pullback7Segs 4 7).map fun next =>
        (z.thirdAt .down pullback7Segs 3, firstSeedFrom pullback7Segs 4,
         relPos z.zZone next.zZone, expandsWith z next)) =
      some (true, some 4, .expansionDown, true) := by
  decide +kernel

/-- 第 5 项标准上涨折线经典判例见证：在 `standardUp7Segs`（10->6->9->7->20->16->19->17）上，
前枢 `[0, 4)` 与后枢 `[4, 7)` 存在，全包络判为 `.expansionUp` 而 `zZone` 判为 `.separatedUp`，
途径二为假，默认规则起点 0 合法块尾恰为 `[(4, 0)]`，且由该两枢构成的 `Finished` 分类为 `some .uptrend`。 -/
theorem standardUp_example_not_upgrade_and_uptrend :
    ((Center.window? standardUp7Segs 0 4).bind fun z1 =>
      (Center.window? standardUp7Segs 4 7).map fun z2 =>
        (relPos z1.zone z2.zone, relPos z1.zZone z2.zZone, expandsWith z1 z2)) =
      some (.expansionUp, .separatedUp, false) ∧
    earlyTimingPullback standardUp7Segs 0 7 = false ∧
    (carryNineRule.{0} CarryNineParams.default).ends 0 standardUp7Segs [] 0 = [(4, 0)] ∧
    ∃ b : Finished standardUp7Segs,
      b.first = 0 ∧ b.stop = 7 ∧ b.centers.length = 2 ∧ classifyTrend b = some .uptrend := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  let z1 : Center Nat := (Center.window? standardUp7Segs 0 4).get (by decide +kernel)
  let z2 : Center Nat := (Center.window? standardUp7Segs 4 7).get (by decide +kernel)
  exact ⟨⟨0, 7, by decide +kernel, [z1, z2], by decide +kernel, by decide +kernel, by decide +kernel⟩,
    rfl, rfl, rfl, by decide +kernel⟩

/-- 第 7 项多候选评分破并列见证：在 8 段折线 `multiUpgrade8Segs` 上，
默认规则起点 0 同时产生 `j = 7`（`score = 2`）与 `j = 8`（`score = 1`）两个升级候选及普通候选 `j = 4`，
经优先规则筛选后占优块尾唯一为 `[7]`。 -/
theorem default_multiple_upgrades_ranked_uniquely :
    (carryNineRule.{0} CarryNineParams.default).ends 0 multiUpgrade8Segs [] 0 =
      [(4, 0), (7, 2), (8, 1)] ∧
    (((carryNineRule.{0} CarryNineParams.default).ends 0 multiUpgrade8Segs [] 0).filter
      (fun q => (carryNineRule.{0} CarryNineParams.default).preferred 0 multiUpgrade8Segs [] 0 q.1)).map
      Prod.fst = [7] := by
  decide +kernel

end ChanTest.CarryNineWitnesses

#print axioms ChanTest.CarryNineWitnesses.default_carryBound_tight_at_9
#print axioms ChanTest.CarryNineWitnesses.requireEntry_carryBound_tight_at_10
#print axioms ChanTest.CarryNineWitnesses.default_blockLength_exceeds_9_with_lead
#print axioms ChanTest.CarryNineWitnesses.scanner_online_vs_offline_hasExp_sep
#print axioms ChanTest.CarryNineWitnesses.scanner_nonAlt_false_vs_true_sep
#print axioms ChanTest.CarryNineWitnesses.pullback_witness_third_and_zZone
#print axioms ChanTest.CarryNineWitnesses.standardUp_example_not_upgrade_and_uptrend
#print axioms ChanTest.CarryNineWitnesses.default_multiple_upgrades_ranked_uniquely
