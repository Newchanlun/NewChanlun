module

public import Chan.Proofs.LevelTowerBasics

/-! # 同级别与不设上限规则具体见证与反例

本文件收不设上限规则违反延伸界与块长界、震荡输入对照、三实例分块分离、空塔与无旧塔负面结果及同级别规则深度移位的手给输入具体见证与反例。
各条的输入与结论见各自的陈述。 -/

@[expose] public section

namespace ChanTest.SameLevelNoCapWitnesses

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CanonicalTower.History Chan.Proofs.LevelTowerBasics

/-- 默认九段规则缩写。 -/
abbrev rC : BlockRule.{0} := carryNineRule CarryNineParams.default
/-- 不设上限规则缩写。 -/
abbrev rN : BlockRule.{0} := noCapRule
/-- 目标深度 0、委托 `noCapRule` 的同级别规则缩写（`sameLevelRule 0 noCapRule`）。 -/
abbrev rS0 : BlockRule.{0} := sameLevelRule 0 noCapRule
/-- 首段方向策略缩写。 -/
abbrev pol : CoarseDirPolicy := .firstSegment

/-- 构造方向为 `d`、价位区间为 `[lo, hi]`、来源跨度为 `[idx, idx + 1]` 的自然数价位段（向上时入口 `lo`、出口 `hi`，向下时入口 `hi`、
出口 `lo`）。 -/
def mkSegNat (d : Dir) (lo hi idx : Nat) (h : lo ≤ hi) : Seg Nat :=
  Seg.ofBounds d ⟨lo, hi, h⟩ ⟨idx, idx + 1, Nat.le_succ idx⟩
    (if d == .up then lo else hi) (if d == .up then hi else lo)
    (by by_cases hd : (d == .up) = true <;> simp [hd, h])
    (by by_cases hd : (d == .up) = true <;> simp [hd, h])

/-- 构造含 `n + 1` 个端点的 `0`/`1` 交替自然数价位表（偶数下标为 0、奇数下标为 1，经 `prices` 转为 `n` 段）。 -/
def oscPts (n : Nat) : List Nat :=
  (List.range (n + 1)).map fun i => if i % 2 == 0 then 0 else 1

/-! ## 一、不设上限规则违反延伸界（界 9 与界 10）与块长界（界 10）的手给见证 -/

/-- 手给 12 段自然数价位交替段列（由 `prices [10, 20, 10, 20, 10, 20, 10, 20, 10, 20, 10, 30, 25]` 构造的 `AltSeq Nat`：前 10 段在 `[10, 20]` 交替，
第 11 段由 10 升至 30，第 12 段由 30 回落至 25；共端证明见 `nocapBreak12Zig`）。 -/
def nocapBreak12Base : AltSeq Nat :=
  ⟨prices [10, 20, 10, 20, 10, 20, 10, 20, 10, 20, 10, 30, 25], by decide +kernel⟩

/-- `nocapBreak12Base` 满足相邻共端约束 `Zigzag Nat`。 -/
def nocapBreak12Zig : Zigzag Nat :=
  ⟨nocapBreak12Base, by decide +kernel⟩

/-- 在手给 12 段交替输入 `nocapBreak12Base` 上，`noCapRule` 于深度 0、空历史、起点 0 给出候选块尾 `[(11, 0)]`，
截出子段 `0` 至 `11` 的 `extRun` 为 11，
且 `CarryBounded`（界 9 与界 10）与 `BlockLengthBounded`（界 10）均返回 `false`。 -/
theorem nocap_violates_carryBounded_9_and_10 :
    nocapBreak12Base.items.length = 12 ∧
    noCapRule.ends 0 nocapBreak12Base.items [] 0 = [(11, 0)] ∧
    extRun (nocapBreak12Base.items.extract 0 11) 0 = 11 ∧
    CarryBounded noCapRule 9 0 nocapBreak12Base.items [] 0 = false ∧
    CarryBounded noCapRule 10 0 nocapBreak12Base.items [] 0 = false ∧
    BlockLengthBounded noCapRule 10 0 nocapBreak12Base.items [] 0 = false := by
  decide +kernel

/-! ## 二、手给 9 段震荡输入在不设上限与默认九段规则下的对照 -/

/-- 手给 9 段 `0`/`1` 交替段列（由 `prices (oscPts 9)` 构造的 `AltSeq Nat`；共端证明见 `osc9Zig`）。 -/
def osc9Base : AltSeq Nat :=
  ⟨prices (oscPts 9), by decide +kernel⟩

/-- `osc9Base` 满足相邻共端约束 `Zigzag Nat`。 -/
def osc9Zig : Zigzag Nat :=
  ⟨osc9Base, by decide +kernel⟩

/-- 手给单行塔（切点 `[[0, 9]]`），用于默认九段规则 `rC`、首段方向策略 `pol` 与手给输入 `osc9Base`。 -/
def osc9CarryTower : LevelTower rC pol osc9Base :=
  mkOneRowTower rC pol osc9Base
    ⟨[0, 9], by decide, by decide, by decide +kernel⟩ (by decide) (by decide +kernel)

/-- 在手给 9 段交替输入 `osc9Base` 与首段方向策略 `pol` 下，`noCapRule` 于深度 0、空历史、起点 0 的候选块尾为 `[]`，
其空塔同时满足现行 `IsLocalCanonical = true` 与旧全起点 `IsLegacyAllStartsCanonical = true`；
同一输入上默认九段规则 `rC` 于深度 0、空历史、
起点 0 给出 `[(9, 2)]` 且 `atCarryCap CarryNineParams.default osc9Base.items 0 9 = true`，
手给单行塔 `osc9CarryTower` 满足 `ValidDecomp = true`、现行 `IsLocalCanonical = true` 且切点为 `[[0, 9]]`。 -/
theorem osc9_nocap_empty_vs_carry_upgrade :
    osc9Base.items.length = 9 ∧
    noCapRule.ends 0 osc9Base.items [] 0 = [] ∧
    IsLocalCanonical (emptyTower noCapRule pol osc9Base) = true ∧
    IsLegacyAllStartsCanonical (emptyTower noCapRule pol osc9Base) = true ∧
    rC.ends 0 osc9Base.items [] 0 = [(9, 2)] ∧
    atCarryCap CarryNineParams.default osc9Base.items 0 9 = true ∧
    ValidDecomp osc9CarryTower = true ∧
    IsLocalCanonical osc9CarryTower = true ∧
    osc9CarryTower.cuts = [[0, 9]] := by
  decide +kernel

/-! ## 三、三实例在同一手给输入上分块分离的见证（一般交替段列 5 段、共端折线 6 段、三者均非空 7 段） -/

/-- 手给 5 段非共端交替 `List (Seg Nat)`（用于一般 `AltSeq` 允许空塔口径）：前 4 段依次在 `[10, 20]` 上下交替，
第 5 段向上跳空至 `[25, 30]`。 -/
def sep5Items : List (Seg Nat) :=
  [mkSegNat .up 10 20 0 (by decide),
   mkSegNat .down 10 20 1 (by decide),
   mkSegNat .up 10 20 2 (by decide),
   mkSegNat .down 10 20 3 (by decide),
   mkSegNat .up 25 30 4 (by decide)]

/-- 由手给 5 段列表 `sep5Items` 包装成的 `AltSeq Nat`。 -/
def sep5Base : AltSeq Nat := ⟨sep5Items, by decide⟩

/-- 手给单行塔（切点 `[[0, 4]]`），用于默认九段规则 `rC`、首段方向策略 `pol` 与手给输入 `sep5Base`。 -/
def sep5CarryTower : LevelTower rC pol sep5Base :=
  mkOneRowTower rC pol sep5Base
    ⟨[0, 4], by decide, by decide, by decide⟩ (by decide) (by decide)

/-- 手给单行塔（切点 `[[0, 3]]`），用于目标深度 0 同级别规则 `rS0`、首段方向策略 `pol` 与手给输入 `sep5Base`。 -/
def sep5SameTower : LevelTower rS0 pol sep5Base :=
  mkOneRowTower rS0 pol sep5Base
    ⟨[0, 3], by decide, by decide, by decide⟩ (by decide) (by decide)

/-- 一般交替段列（`AltSeq`、允许空塔）口径的 5 段分离见证（本条只证 5 段可分离，
长度不超过 4 不分离的最小性由 `SameLevelNoCapBasics.three_rules_no_separation_len_le_four` 给出）：在手给 5 段交替输入 `sep5Base` 与首段方向策略 `pol` 下，
默认九段规则 `rC` 的手给塔 `sep5CarryTower`、
不设上限规则 `rN` 的空塔与目标深度 0 同级别规则 `rS0` 的手给塔 `sep5SameTower` 均满足 `ValidDecomp = true` 与现行 `IsLocalCanonical = true`，
切点依次为 `[[0, 4]]`、`[]`、`[[0, 3]]`。 -/
theorem sep5_general_altseq_minimal :
    sep5Base.items.length = 5 ∧
    ValidDecomp sep5CarryTower = true ∧ IsLocalCanonical sep5CarryTower = true ∧
    sep5CarryTower.cuts = [[0, 4]] ∧
    ValidDecomp (emptyTower rN pol sep5Base) = true ∧
    IsLocalCanonical (emptyTower rN pol sep5Base) = true ∧
    (emptyTower rN pol sep5Base).cuts = [] ∧
    ValidDecomp sep5SameTower = true ∧ IsLocalCanonical sep5SameTower = true ∧
    sep5SameTower.cuts = [[0, 3]] := by
  decide +kernel

/-- 手给 6 段自然数价位交替段列（由 `prices [0, 1, 0, 3, 2, 3, 0]` 构造的 `AltSeq Nat`，用于共端折线允许空塔口径；共端证明见 `sep6Zig`）。 -/
def sep6Base : AltSeq Nat :=
  ⟨prices [0, 1, 0, 3, 2, 3, 0], by decide +kernel⟩

/-- `sep6Base` 满足相邻共端约束 `Zigzag Nat`。 -/
def sep6Zig : Zigzag Nat :=
  ⟨sep6Base, by decide +kernel⟩

/-- 手给单行塔（切点 `[[0, 3]]`），用于默认九段规则 `rC`、首段方向策略 `pol` 与手给输入 `sep6Base`。 -/
def sep6CarryTower : LevelTower rC pol sep6Base :=
  mkOneRowTower rC pol sep6Base
    ⟨[0, 3], by decide, by decide, by decide⟩ (by decide) (by decide)

/-- 手给单行塔（切点 `[[0, 3, 6]]`），用于目标深度 0 同级别规则 `rS0`、首段方向策略 `pol` 与手给输入 `sep6Base`。 -/
def sep6SameTower : LevelTower rS0 pol sep6Base :=
  mkOneRowTower rS0 pol sep6Base
    ⟨[0, 3, 6], by decide, by decide, by decide⟩ (by decide) (by decide)

/-- 共端折线（`Zigzag`、允许空塔）口径的 6 段分离见证（本条只证在 `sep6Base` 上 6 段可分离，共端性见 `sep6Zig`，
长度不超过 5 不分离的最小性由 `SameLevelNoCapBasics.three_rules_no_zigzag_separation_len_le_five` 给出）：在手给 6 段交替输入 `sep6Base` 与首段方向策略 `pol` 下，
默认九段规则 `rC` 的手给塔 `sep6CarryTower`、
不设上限规则 `rN` 的空塔与目标深度 0 同级别规则 `rS0` 的手给塔 `sep6SameTower` 均满足 `ValidDecomp = true` 与现行 `IsLocalCanonical = true`，
切点依次为 `[[0, 3]]`、`[]`、`[[0, 3, 6]]`。 -/
theorem sep6_zigzag_minimal :
    sep6Base.items.length = 6 ∧
    ValidDecomp sep6CarryTower = true ∧ IsLocalCanonical sep6CarryTower = true ∧
    sep6CarryTower.cuts = [[0, 3]] ∧
    ValidDecomp (emptyTower rN pol sep6Base) = true ∧
    IsLocalCanonical (emptyTower rN pol sep6Base) = true ∧
    (emptyTower rN pol sep6Base).cuts = [] ∧
    ValidDecomp sep6SameTower = true ∧ IsLocalCanonical sep6SameTower = true ∧
    sep6SameTower.cuts = [[0, 3, 6]] := by
  decide +kernel

/-- 手给 7 段自然数价位交替段列（由 `prices [0, 3, 2, 3, 0, 1, 0, 1]` 构造的 `AltSeq Nat`，用于三者均非空分离口径；
共端证明见 `sep7Zig`）。 -/
def sep7Base : AltSeq Nat :=
  ⟨prices [0, 3, 2, 3, 0, 1, 0, 1], by decide +kernel⟩

/-- `sep7Base` 满足相邻共端约束 `Zigzag Nat`。 -/
def sep7Zig : Zigzag Nat :=
  ⟨sep7Base, by decide +kernel⟩

/-- 手给单行塔（切点 `[[0, 7]]`），用于默认九段规则 `rC`、首段方向策略 `pol` 与手给输入 `sep7Base`。 -/
def sep7CarryTower : LevelTower rC pol sep7Base :=
  mkOneRowTower rC pol sep7Base
    ⟨[0, 7], by decide, by decide, by decide⟩ (by decide) (by decide)

/-- 手给单行塔（切点 `[[0, 4]]`），用于不设上限规则 `rN`、首段方向策略 `pol` 与手给输入 `sep7Base`。 -/
def sep7NoCapTower : LevelTower rN pol sep7Base :=
  mkOneRowTower rN pol sep7Base
    ⟨[0, 4], by decide, by decide, by decide⟩ (by decide) (by decide)

/-- 手给单行塔（切点 `[[0, 3, 6]]`），用于目标深度 0 同级别规则 `rS0`、首段方向策略 `pol` 与手给输入 `sep7Base`。 -/
def sep7SameTower : LevelTower rS0 pol sep7Base :=
  mkOneRowTower rS0 pol sep7Base
    ⟨[0, 3, 6], by decide, by decide, by decide⟩ (by decide) (by decide)

/-- 三者均非空口径的 7 段分离见证（本条只证在 `sep7Base` 上 7 段可三者均非空分离，共端性见 `sep7Zig`，
长度不超过 6 不分离的最小性由 `SameLevelNoCapBasics.three_rules_no_all_nonempty_separation_len_le_six` 给出）：在手给 7 段交替输入 `sep7Base` 与首段方向策略 `pol` 下，
深度 0、空历史、起点 0 处 `rC` 的候选块尾为 `[(4, 0), (7, 2)]` 且 `7` 占优、`rN` 为 `[(4, 0)]`、`rS0` 为 `[(3, 0)]`，
手给单行塔 `sep7CarryTower`、`sep7NoCapTower`、
`sep7SameTower` 均满足 `ValidDecomp = true` 与现行 `IsLocalCanonical = true`，切点依次为 `[[0, 7]]`、
`[[0, 4]]`、`[[0, 3, 6]]`。 -/
theorem sep7_all_nonempty_minimal :
    sep7Base.items.length = 7 ∧
    rC.ends 0 sep7Base.items [] 0 = [(4, 0), (7, 2)] ∧
    rC.preferred 0 sep7Base.items [] 0 7 = true ∧
    rN.ends 0 sep7Base.items [] 0 = [(4, 0)] ∧
    rS0.ends 0 sep7Base.items [] 0 = [(3, 0)] ∧
    ValidDecomp sep7CarryTower = true ∧ IsLocalCanonical sep7CarryTower = true ∧
    sep7CarryTower.cuts = [[0, 7]] ∧
    ValidDecomp sep7NoCapTower = true ∧ IsLocalCanonical sep7NoCapTower = true ∧
    sep7NoCapTower.cuts = [[0, 4]] ∧
    ValidDecomp sep7SameTower = true ∧ IsLocalCanonical sep7SameTower = true ∧
    sep7SameTower.cuts = [[0, 3, 6]] := by
  decide +kernel

/-! ## 四、空塔与无旧塔负面结果的现行与旧全起点规范性对照见证 -/

/-- 在 4 段交替输入 `CanonicalTower.History.bS`、
目标深度 0 同级别规则 `rS0` 与首段方向策略 `pol` 下：窗口 `[0, 3)` 不成核（`Center.window? bS.items 0 3 = none`），
窗口 `[1, 4)` 成核（`(Center.window? bS.items 1 4).isSome = true`），深度 0、空历史处自起点 0 的候选块尾为 `[]`、
自起点 1 为 `[(4, 0)]`；空塔满足现行 `IsLocalCanonical = true`，而旧全起点 `IsLegacyAllStartsCanonical = false`。 -/
theorem sameLevel0_unseeded_head_legacy_vs_local :
    bS.items.length = 4 ∧
    Center.window? bS.items 0 3 = none ∧
    (Center.window? bS.items 1 4).isSome = true ∧
    rS0.ends 0 bS.items [] 0 = [] ∧
    rS0.ends 0 bS.items [] 1 = [(4, 0)] ∧
    IsLocalCanonical (emptyTower rS0 pol bS) = true ∧
    IsLegacyAllStartsCanonical (emptyTower rS0 pol bS) = false := by
  decide +kernel

/-- 手给 4 段自然数价位交替段列（由 `prices [20, 10, 20, 10, 35]` 构造的 `AltSeq Nat`：前 3 段在 `[10, 20]` 交替，
第 4 段由 10 升至 35；共端证明见 `break4Zig`）。 -/
def break4Base : AltSeq Nat :=
  ⟨prices [20, 10, 20, 10, 35], by decide +kernel⟩

/-- `break4Base` 满足相邻共端约束 `Zigzag Nat`。 -/
def break4Zig : Zigzag Nat :=
  ⟨break4Base, by decide +kernel⟩

/-- 手给 5 段自然数价位交替段列（由 `prices [20, 10, 20, 10, 35, 25]` 构造的 `AltSeq Nat`，
在 `break4Base` 后追加由 35 回落至 25 的第 5 段；共端证明见 `break5Zig`）。 -/
def break5Base : AltSeq Nat :=
  ⟨prices [20, 10, 20, 10, 35, 25], by decide +kernel⟩

/-- `break5Base` 满足相邻共端约束 `Zigzag Nat`。 -/
def break5Zig : Zigzag Nat :=
  ⟨break5Base, by decide +kernel⟩

/-- 手给单行塔（切点 `[[0, 4]]`），用于不设上限规则 `rN`、首段方向策略 `pol` 与手给输入 `break5Base`。 -/
def break5NoCapTower : LevelTower rN pol break5Base :=
  mkOneRowTower rN pol break5Base
    ⟨[0, 4], by decide, by decide, by decide⟩ (by decide) (by decide)

/-- 在手给 4 段交替输入 `break4Base` 与首段方向策略 `pol` 下，窗口 `[0, 3)` 成核，深度 0、空历史、
起点 0 处不设上限规则 `rN` 的候选块尾为 `[]`（同输入上目标深度 0 同级别规则 `rS0` 给出 `[(3, 0)]`），
`rN` 的空塔同时满足现行 `IsLocalCanonical = true` 与旧全起点 `IsLegacyAllStartsCanonical = true`；
在手给 5 段交替输入 `break5Base` 上，`rN` 于深度 0、空历史、起点 0 给出 `[(4, 0)]`，
且手给单行塔 `break5NoCapTower` 满足 `ValidDecomp = true`、现行 `IsLocalCanonical = true` 且切点为 `[[0, 4]]`。 -/
theorem nocap_four_seg_continuous_breakout_no_block :
    break4Base.items.length = 4 ∧
    (Center.window? break4Base.items 0 3).isSome = true ∧
    rN.ends 0 break4Base.items [] 0 = [] ∧
    IsLocalCanonical (emptyTower rN pol break4Base) = true ∧
    IsLegacyAllStartsCanonical (emptyTower rN pol break4Base) = true ∧
    rS0.ends 0 break4Base.items [] 0 = [(3, 0)] ∧
    break5Base.items.length = 5 ∧
    rN.ends 0 break5Base.items [] 0 = [(4, 0)] ∧
    ValidDecomp break5NoCapTower = true ∧
    IsLocalCanonical break5NoCapTower = true ∧
    break5NoCapTower.cuts = [[0, 4]] := by
  decide +kernel

/-- 手给 4 段非共端交替段列（`AltSeq Nat`）：前 3 段在 `[10, 20]` 交替（向上、向下、向上），第 4 段是向下段，值域 `[25, 35]` 整体高于 `[10, 20]`（入口 35、出口 25），与第 3 段出口 20 之间向上跳空、不共端。 -/
def gapBreak4Base : AltSeq Nat :=
  ⟨[mkSegNat .up 10 20 0 (by decide),
    mkSegNat .down 10 20 1 (by decide),
    mkSegNat .up 10 20 2 (by decide),
    mkSegNat .down 25 35 3 (by decide)], by decide⟩

/-- 在手给 4 段非共端交替输入 `gapBreak4Base` 与首段方向策略 `pol` 下，窗口 `[0, 3)` 成核，深度 0、空历史、
起点 0 处默认九段规则 `rC` 的候选块尾为 `[(3, 0)]`，不设上限规则 `rN` 为 `[]`，
且 `rN` 的空塔同时满足现行 `IsLocalCanonical = true` 与旧全起点 `IsLegacyAllStartsCanonical = true`。 -/
theorem nocap_four_seg_gap_breakout_no_block :
    gapBreak4Base.items.length = 4 ∧
    (Center.window? gapBreak4Base.items 0 3).isSome = true ∧
    rC.ends 0 gapBreak4Base.items [] 0 = [(3, 0)] ∧
    rN.ends 0 gapBreak4Base.items [] 0 = [] ∧
    IsLocalCanonical (emptyTower rN pol gapBreak4Base) = true ∧
    IsLegacyAllStartsCanonical (emptyTower rN pol gapBreak4Base) = true := by
  decide +kernel

/-! ## 五、塔的移位手给对照见证（27 段移位、委托不匹配与越界截断反例） -/

/-- 手给 27 段 `0`/`1` 交替段列（由 `prices (oscPts 27)` 构造的 `AltSeq Nat`）。 -/
def osc27Base : AltSeq Nat :=
  ⟨prices (oscPts 27), by decide +kernel⟩

/-- 目标深度 1、委托默认九段规则的同级别实例。 -/
def rSL1Carry : BlockRule.{0} := sameLevelRule 1 rC

/-- 将 `rSL1Carry` 的目标深度平移 1 后所得的目标深度 0 实例。 -/
def rSL0Carry : BlockRule.{0} := sameLevelRule 0 rC

/-- 在手给 27 段交替输入 `osc27Base` 与首段方向策略 `pol` 下，
沿手给切点 `[0, 9, 18, 27]` 粗化成功得到 3 段阶段 `st1`（本条不另证 `[0, 9, 18, 27]` 为第 0 层规范切点，
只核 `st1` 上的 `ends` 分歧）：空历史、起点 0 处，`rSL1Carry` 在深度 1 给出候选块尾 `[(3, 0)]`，不平移而在深度 0 给出 `[]`，
目标深度平移为 0 的 `rSL0Carry` 在深度 0 给出 `[(3, 0)]`。 -/
theorem sameLevel1_carry_27_unshifted_vs_shifted :
    osc27Base.items.length = 27 ∧
    (((Stage.bottom osc27Base).ascend pol [0, 9, 18, 27]).any fun (_, st1) =>
      st1.items.length == 3 &&
      rSL1Carry.ends 1 st1.items [] 0 == [(3, 0)] &&
      rSL1Carry.ends 0 st1.items [] 0 == [] &&
      rSL0Carry.ends 0 st1.items [] 0 == [(3, 0)]) = true := by
  decide +kernel

/-- 手给 3 段自然数价位段列（由 `prices [0, 1, 0, 1]` 构造的 `List (Seg Nat)`）。 -/
def osc3Items : List (Seg Nat) := prices [0, 1, 0, 1]

/-- 在手给段列 `osc3Items`、空历史、
起止下标 `0` 与 `3` 处验证嵌套同级别规则平移需要委托规则匹配：原规则 `sameLevelRule 2 (sameLevelRule 1 rC)` 在深度 1 评分为 `some 0`；
仅将外层目标深度由 2 平移为 1 而保留内层 `sameLevelRule 1 rC` 时，深度 0 评分为 `none`；
同时将内层平移为 `sameLevelRule 0 rC` 后，深度 0 评分同为 `some 0`。 -/
theorem sameLevel_shift_requires_subrule_match :
    (sameLevelRule 2 (sameLevelRule 1 rC)).rank 1 osc3Items [] 0 3 = some 0 ∧
    (sameLevelRule 1 (sameLevelRule 1 rC)).rank 0 osc3Items [] 0 3 = none ∧
    (sameLevelRule 1 (sameLevelRule 0 rC)).rank 0 osc3Items [] 0 3 = some 0 := by
  decide

/-- 在手给段列 `osc3Items`、空历史、起止下标 `0` 与 `3` 处验证 `k ≤ d` 前提不可省（取 `d = 0`、
`k = 1`）：`sameLevelRule 0 noCapRule` 在深度 `1 + 0` 评分为 `none`，
而经自然数截断减法所得的 `sameLevelRule (0 - 1) noCapRule` 在深度 0 评分为 `some 0`；
同一点上 `silentRule` 在深度 0 评分为 `none`（一般移位一致定理见 `SameLevelNoCapBasics.sameLevel_past_target_depthShiftAgreement`）。 -/
theorem sameLevel_shift_past_target_truncation_counterexample :
    (sameLevelRule 0 noCapRule).rank (1 + 0) osc3Items [] 0 3 = none ∧
    (sameLevelRule (0 - 1) noCapRule).rank 0 osc3Items [] 0 3 = some 0 ∧
    (silentRule.{0}).rank 0 osc3Items [] 0 3 = none := by
  decide

end ChanTest.SameLevelNoCapWitnesses
