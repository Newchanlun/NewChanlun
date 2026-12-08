module

public import Chan.Defs.Level.CarryNine
public import Chan.Defs.Level.TrendType

/-! # 九段进位规则具体见证与分离例

本文件收基于手给构造的 `Nat` 价位段列与手给参数档的若干具体见证主题，包括：
1. 块内单核连续延伸界（默认档 `CarryNineParams.default` 与独立进入段档 `reqEntryParams`）的紧性例及单核延伸界与总块长界的分离例；
2. 离线与在线扫描器在 `requireThird = true` 档的分离例，以及离线扫描器在非交替段列上 `requireThird = false` 档与 `requireThird = true` 档的分离例；
3. 途径二 `earlyTimingPullback` 的正例见证；
4. 首段向下的 7 段手给上涨折线判例；
5. 默认参数档 `CarryNineParams.default` 在多升级候选下的占优筛选例。
各条结论与输入见各自声明。 -/

@[expose] public section

namespace ChanTest.CarryNineWitnesses

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level

/-- 由自然数价位表 `ps` 按相邻价位对 `(a, b)` 与 0 起下标 `i` 构造 `List (Seg Nat)`：`a < b` 时方向取 `.up`，
否则（含 `a = b`）取 `.down`，值域区间取 `[min a b, max a b]`，来源跨度取 `[i, i + 1]`，入口价取 `a`，
出口价取 `b`（表长不足 2 时返回空列）。 -/
def polyNat (ps : List Nat) : List (Seg Nat) :=
  (ps.zip ps.tail).zipIdx.map fun ((a, b), i) =>
    Seg.ofBounds (if a < b then .up else .down)
      ⟨min a b, max a b, le_trans (min_le_left a b) (le_max_left a b)⟩
      ⟨i, i + 1, Nat.le_succ i⟩ a b
      ⟨min_le_left a b, le_max_left a b⟩
      ⟨min_le_right a b, le_max_right a b⟩

/-- 手给的独立进入段对照参数档：`{ CarryNineParams.default with entry := .requireEntry }`。 -/
def reqEntryParams : CarryNineParams :=
  { CarryNineParams.default with entry := .requireEntry }

/-- 手给构造的 9 段平震严格交替折线（价位 `[0, 1, 0, 1, 0, 1, 0, 1, 0, 1]`），
用于默认参数档 `CarryNineParams.default` 延伸界 9 的紧性见证。 -/
def flat9Segs : List (Seg Nat) := polyNat [0, 1, 0, 1, 0, 1, 0, 1, 0, 1]

/-- 手给构造的 10 段平震严格交替折线（价位 `[0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]`），
用于手给参数档 `reqEntryParams` 延伸界 10 的紧性见证。 -/
def flat10Segs : List (Seg Nat) := polyNat [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]

/-- 手给构造的 10 段严格交替折线（价位 `[10, 20, 0, 1, 0, 1, 0, 1, 0, 1, 0]`），第 0 段 `[10, 20]` 为前导段、
后 9 段围绕 `[0, 1]` 震荡，用于分离默认参数档 `CarryNineParams.default` 下的单核延伸界 9 与总块长界 9。 -/
def leadPlusNineSegs : List (Seg Nat) := polyNat [10, 20, 0, 1, 0, 1, 0, 1, 0, 1, 0]

/-- 手给构造的 7 段严格交替折线（价位 `[0, 3, 2, 3, 0, 1, 0, 1]`），
用于途径二 `earlyTimingPullback` 正例见证以及离线与在线扫描器 `requireThird = true` 档第二分量的分离见证。 -/
def pullback7Segs : List (Seg Nat) := polyNat [0, 3, 2, 3, 0, 1, 0, 1]

/-- 手给构造的 7 段非交替共端段列（价位 `[0, 1, 0, 2, 3, 0, 2, 3]`），
用于分离离线扫描器 `firstBreakOrExpand?` 的 `requireThird = false` 档与 `requireThird = true` 档。 -/
def nonAlt7Segs : List (Seg Nat) := polyNat [0, 1, 0, 2, 3, 0, 2, 3]

/-- 手给构造的首段向下 7 段上涨折线（价位 `[10, 6, 9, 7, 20, 16, 19, 17]`，满足 `StandardUpPrices` 构型）。 -/
def standardUp7Segs : List (Seg Nat) := polyNat [10, 6, 9, 7, 20, 16, 19, 17]

/-- 手给构造的 8 段严格交替折线（价位 `[4, 5, 3, 4, 1, 3, 2, 3, 0]`），
用于展示默认参数档 `CarryNineParams.default` 在起点 0 同时产生 `score = 2` 与 `score = 1` 两个升级候选时的占优筛选。 -/
def multiUpgrade8Segs : List (Seg Nat) := polyNat [4, 5, 3, 4, 1, 3, 2, 3, 0]

/-- 延伸界 9 的紧性见证：在手给 9 段折线 `flat9Segs`、层深 0、空历史 `[]`、起点 0 上，
默认参数档 `carryNineRule CarryNineParams.default` 给出块尾列表 `[(9, 2)]`，且 `CarryBounded` 取界 9 为 `true`、
取界 8 为 `false`。 -/
theorem default_carryBound_tight_at_9 :
    (carryNineRule.{0} CarryNineParams.default).ends 0 flat9Segs [] 0 = [(9, 2)] ∧
    CarryBounded (carryNineRule.{0} CarryNineParams.default) 9 0 flat9Segs [] 0 = true ∧
    CarryBounded (carryNineRule.{0} CarryNineParams.default) 8 0 flat9Segs [] 0 = false := by
  decide +kernel

/-- 延伸界 10 的紧性见证：在手给 10 段折线 `flat10Segs`、层深 0、空历史 `[]`、起点 0 上，
手给参数档 `reqEntryParams`（即 `{ CarryNineParams.default with entry := .requireEntry }`）的 `carryNineRule reqEntryParams` 给出块尾列表 `[(10, 2)]`，
且 `CarryBounded` 取界 10 为 `true`、取界 9 为 `false`。 -/
theorem requireEntry_carryBound_tight_at_10 :
    (carryNineRule.{0} reqEntryParams).ends 0 flat10Segs [] 0 = [(10, 2)] ∧
    CarryBounded (carryNineRule.{0} reqEntryParams) 10 0 flat10Segs [] 0 = true ∧
    CarryBounded (carryNineRule.{0} reqEntryParams) 9 0 flat10Segs [] 0 = false := by
  decide +kernel

/-- 单核延伸界与总块长界分离见证：在手给 10 段折线 `leadPlusNineSegs`、层深 0、空历史 `[]`、起点 0 上，
默认参数档 `carryNineRule CarryNineParams.default` 给出块尾列表 `[(10, 2)]`，
且 `CarryBounded` 取界 9 为 `true` 而 `BlockLengthBounded` 取界 9 为 `false`。 -/
theorem default_blockLength_exceeds_9_with_lead :
    (carryNineRule.{0} CarryNineParams.default).ends 0 leadPlusNineSegs [] 0 = [(10, 2)] ∧
    CarryBounded (carryNineRule.{0} CarryNineParams.default) 9 0 leadPlusNineSegs [] 0 = true ∧
    BlockLengthBounded (carryNineRule.{0} CarryNineParams.default) 9 0 leadPlusNineSegs [] 0 = false := by
  decide +kernel

/-- 在线与离线扫描器 `requireThird = true` 档分离见证：在手给 7 段折线 `pullback7Segs` 与起点 0 上，
起点 0 的最大延伸枢 `z`（`Center.window? pullback7Segs 0 (0 + extRun pullback7Segs 0)`）满足 `(z.stop, z.departureIndex? .up pullback7Segs <|> z.departureIndex? .down pullback7Segs) = (4, some 3)`，
离线扫描器 `firstBreakOrExpand? pullback7Segs 0 true = some (4, true)`，
在线扫描器 `firstOnlineBreakOrExpand? pullback7Segs 0 true = some (4, false)`。 -/
theorem scanner_online_vs_offline_hasExp_sep :
    ((Center.window? pullback7Segs 0 (0 + extRun pullback7Segs 0)).map fun z =>
      (z.stop, z.departureIndex? .up pullback7Segs <|> z.departureIndex? .down pullback7Segs)) =
      some (4, some 3) ∧
    firstBreakOrExpand? pullback7Segs 0 true = some (4, true) ∧
    firstOnlineBreakOrExpand? pullback7Segs 0 true = some (4, false) := by
  decide +kernel

/-- 非交替段列上离线扫描器 `requireThird = false` 档与 `requireThird = true` 档分离见证：在手给 7 段非交替段列 `nonAlt7Segs` 与起点 0 上，
`(Center.window? nonAlt7Segs 0 (0 + extRun nonAlt7Segs 0)).bind (fun z => z.departureIndex? .up nonAlt7Segs <|> z.departureIndex? .down nonAlt7Segs) = none`，
离线 `requireThird = true` 档 `firstBreakOrExpand? nonAlt7Segs 0 true = none`，
离线 `requireThird = false` 档 `firstBreakOrExpand? nonAlt7Segs 0 false = some (3, true)`。 -/
theorem scanner_nonAlt_false_vs_true_sep :
    ((Center.window? nonAlt7Segs 0 (0 + extRun nonAlt7Segs 0)).bind fun z =>
      z.departureIndex? .up nonAlt7Segs <|> z.departureIndex? .down nonAlt7Segs) = none ∧
    firstBreakOrExpand? nonAlt7Segs 0 true = none ∧
    firstBreakOrExpand? nonAlt7Segs 0 false = some (3, true) := by
  decide +kernel

/-- 途径二正例见证：在手给 7 段折线 `pullback7Segs` 上，起点 0、
终点 `j = 7` 的途径二判定 `earlyTimingPullback pullback7Segs 0 7 = true`，
默认参数档评分 `carryScore CarryNineParams.default pullback7Segs [] 0 7 = some 2`，
前枢 `[0, 4)` 与后枢 `[4, 7)` 存在且满足 `z.thirdAt .down pullback7Segs 3 = true`、
`firstSeedFrom pullback7Segs 4 = some 4`、
`relPos z.zZone next.zZone = .expansionDown` 及 `expandsWith z next = true`。 -/
theorem pullback_witness_third_and_zZone :
    earlyTimingPullback pullback7Segs 0 7 = true ∧
    carryScore CarryNineParams.default pullback7Segs [] 0 7 = some 2 ∧
    ((Center.window? pullback7Segs 0 4).bind fun z =>
      (Center.window? pullback7Segs 4 7).map fun next =>
        (z.thirdAt .down pullback7Segs 3, firstSeedFrom pullback7Segs 4,
         relPos z.zZone next.zZone, expandsWith z next)) =
      some (true, some 4, .expansionDown, true) := by
  decide +kernel

/-- 首段向下 7 段上涨折线具体判例见证：在手给折线 `standardUp7Segs`（价位 `[10, 6, 9, 7, 20, 16, 19, 17]`）上，
前枢 `[0, 4)` 与后枢 `[4, 7)` 存在且满足 `relPos z1.zone z2.zone = .expansionUp`、
`relPos z1.zZone z2.zZone = .separatedUp`、`expandsWith z1 z2 = false`；
`earlyTimingPullback standardUp7Segs 0 7 = false`；
默认参数档 `carryNineRule CarryNineParams.default` 在层深 0、空历史 `[]`、起点 0 的块尾列表为 `[(4, 0)]`；
且存在 `b : Finished standardUp7Segs` 满足 `b.first = 0`、`b.stop = 7`、
`b.centers.length = 2` 及 `classifyTrend b = some .uptrend`。 -/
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

/-- 多升级候选占优筛选见证：在手给 8 段折线 `multiUpgrade8Segs`、层深 0、空历史 `[]`、起点 0 上，
默认参数档 `carryNineRule CarryNineParams.default` 给出合法块尾列表 `[(4, 0), (7, 2), (8, 1)]`，
经 `preferred` 筛选并取首分量后唯一余 `[7]`。 -/
theorem default_multiple_upgrades_ranked_uniquely :
    (carryNineRule.{0} CarryNineParams.default).ends 0 multiUpgrade8Segs [] 0 =
      [(4, 0), (7, 2), (8, 1)] ∧
    (((carryNineRule.{0} CarryNineParams.default).ends 0 multiUpgrade8Segs [] 0).filter
      (fun q => (carryNineRule.{0} CarryNineParams.default).preferred 0 multiUpgrade8Segs [] 0 q.1)).map
      Prod.fst = [7] := by
  decide +kernel

end ChanTest.CarryNineWitnesses
