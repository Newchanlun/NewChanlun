module

public import Chan.Proofs.LevelTowerBasics

/-!
# FM-23（#2668）M8 同级别与不设上限对照实例：具体见证与反例

本文件包含票 #2668 对应的具体见证与反例，全部以内核可核验方式证完，不含 `sorry`。
-/

@[expose] public section

namespace ChanTest.SameLevelNoCapWitnesses

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CanonicalTower.History Chan.Proofs.LevelTowerBasics

/-- 默认九段规则缩写。 -/
abbrev rC : BlockRule.{0} := carryNineRule CarryNineParams.default
/-- 不设上限规则缩写。 -/
abbrev rN : BlockRule.{0} := noCapRule
/-- 目标深度 0 同级别规则缩写。 -/
abbrev rS0 : BlockRule.{0} := sameLevelRule 0 noCapRule
/-- 首段方向策略缩写。 -/
abbrev pol : CoarseDirPolicy := .firstSegment

/-- 构造区间 `[lo, hi]`、索引 `[idx, idx + 1]` 的自然数价位段，用于非共端跳空见证。 -/
def mkSegNat (d : Dir) (lo hi idx : Nat) (h : lo ≤ hi) : Seg Nat :=
  Seg.ofBounds d ⟨lo, hi, h⟩ ⟨idx, idx + 1, Nat.le_succ idx⟩
    (if d == .up then lo else hi) (if d == .up then hi else lo)
    (by by_cases hd : (d == .up) = true <;> simp [hd, h])
    (by by_cases hd : (d == .up) = true <;> simp [hd, h])

/-- 构造长度为 `n` 的 `[0, 1]` 交替价位表（`n + 1` 个端点）。 -/
def oscPts (n : Nat) : List Nat :=
  (List.range (n + 1)).map fun i => if i % 2 == 0 then 0 else 1

/-! ## 一、第 3 项：不设上限规则违反延伸界（界 9 与界 10） -/

/-- 12 段严格共端交替折线：前 10 段在 `[10, 20]` 交替震荡，第 11 段向上突破至 30，第 12 段回试至 25。 -/
def nocapBreak12Base : AltSeq Nat :=
  ⟨prices [10, 20, 10, 20, 10, 20, 10, 20, 10, 20, 10, 30, 25], by decide +kernel⟩

/-- `nocapBreak12Base` 满足相邻共端约束 `Zigzag Nat`。 -/
def nocapBreak12Zig : Zigzag Nat :=
  ⟨nocapBreak12Base, by decide +kernel⟩

/-- 在 12 段共端交替输入 `nocapBreak12Base` 上，`noCapRule` 自起点 0 闭合 11 段块 `[(11, 0)]`，
该块内单核延伸长度达到 11，从而同时违反 `CarryBounded`（界 9 与界 10）及 `BlockLengthBounded`（界 10）。 -/
theorem nocap_violates_carryBounded_9_and_10 :
    nocapBreak12Base.items.length = 12 ∧
    noCapRule.ends 0 nocapBreak12Base.items [] 0 = [(11, 0)] ∧
    extRun (nocapBreak12Base.items.extract 0 11) 0 = 11 ∧
    CarryBounded noCapRule 9 0 nocapBreak12Base.items [] 0 = false ∧
    CarryBounded noCapRule 10 0 nocapBreak12Base.items [] 0 = false ∧
    BlockLengthBounded noCapRule 10 0 nocapBreak12Base.items [] 0 = false := by
  decide +kernel

/-! ## 二、第 4 项：永久震荡在不设上限与九段进位规则下的对照 -/

/-- 9 段 `[0, 1]` 严格共端震荡输入。 -/
def osc9Base : AltSeq Nat :=
  ⟨prices (oscPts 9), by decide +kernel⟩

/-- `osc9Base` 满足相邻共端约束 `Zigzag Nat`。 -/
def osc9Zig : Zigzag Nat :=
  ⟨osc9Base, by decide +kernel⟩

/-- 默认九段规则在 `osc9Base` 上的单行塔 `[[0, 9]]`。 -/
def osc9CarryTower : LevelTower rC pol osc9Base :=
  mkOneRowTower rC pol osc9Base
    ⟨[0, 9], by decide, by decide, by decide +kernel⟩ (by decide) (by decide +kernel)

/-- 在 9 段震荡输入 `osc9Base` 上，`noCapRule` 自起点 0 无合法块尾，其空塔同时满足现行 `IsLocalCanonical`
与旧全起点 `IsLegacyAllStartsCanonical`；同一输入上默认九段规则已触达九段进位界（`ends = [(9, 2)]`、
`atCarryCap = true`）且切出局部规范塔 `[[0, 9]]`。 -/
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

/-! ## 三、第 5 项：三实例在同一输入上分块不同的最小例（三种口径） -/

/-- 口径一（一般 `AltSeq` 允许空塔）：5 段非共端严格非退化交替输入。 -/
def sep5Items : List (Seg Nat) :=
  [mkSegNat .up 10 20 0 (by decide),
   mkSegNat .down 10 20 1 (by decide),
   mkSegNat .up 10 20 2 (by decide),
   mkSegNat .down 10 20 3 (by decide),
   mkSegNat .up 25 30 4 (by decide)]

/-- 5 段一般交替段列 `sep5Base`。 -/
def sep5Base : AltSeq Nat := ⟨sep5Items, by decide⟩

/-- 默认九段规则在 `sep5Base` 上的单行塔 `[[0, 4]]`。 -/
def sep5CarryTower : LevelTower rC pol sep5Base :=
  mkOneRowTower rC pol sep5Base
    ⟨[0, 4], by decide, by decide, by decide⟩ (by decide) (by decide)

/-- 目标深度 0 同级别规则在 `sep5Base` 上的单行塔 `[[0, 3]]`。 -/
def sep5SameTower : LevelTower rS0 pol sep5Base :=
  mkOneRowTower rS0 pol sep5Base
    ⟨[0, 3], by decide, by decide, by decide⟩ (by decide) (by decide)

/-- 5 段一般 `AltSeq` 最小分离见证（配下界 `three_rules_no_separation_len_le_four`）：
在 `sep5Base` 上，默认九段、不设上限、目标深度 0 同级别三者的局部规范塔切点分别为
`[[0, 4]]`、`[]`、`[[0, 3]]`，两两不同。 -/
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

/-- 口径二（严格共端 `Zigzag` 允许空塔）：6 段共端交替折线 `[0, 1, 0, 3, 2, 3, 0]`。 -/
def sep6Base : AltSeq Nat :=
  ⟨prices [0, 1, 0, 3, 2, 3, 0], by decide +kernel⟩

/-- `sep6Base` 满足相邻共端约束 `Zigzag Nat`。 -/
def sep6Zig : Zigzag Nat :=
  ⟨sep6Base, by decide +kernel⟩

/-- 默认九段规则在 `sep6Base` 上的单行塔 `[[0, 3]]`。 -/
def sep6CarryTower : LevelTower rC pol sep6Base :=
  mkOneRowTower rC pol sep6Base
    ⟨[0, 3], by decide, by decide, by decide⟩ (by decide) (by decide)

/-- 目标深度 0 同级别规则在 `sep6Base` 上的单行塔 `[[0, 3, 6]]`。 -/
def sep6SameTower : LevelTower rS0 pol sep6Base :=
  mkOneRowTower rS0 pol sep6Base
    ⟨[0, 3, 6], by decide, by decide, by decide⟩ (by decide) (by decide)

/-- 6 段共端 `Zigzag` 最小分离见证（配下界 `three_rules_no_zigzag_separation_len_le_five`）：
在 `sep6Base` 上，默认九段、不设上限、目标深度 0 同级别三者的局部规范塔切点分别为
`[[0, 3]]`、`[]`、`[[0, 3, 6]]`，两两不同。 -/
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

/-- 口径三（三者全部非空分块，全口径绝对最小）：7 段严格共端交替折线 `[0, 3, 2, 3, 0, 1, 0, 1]`。 -/
def sep7Base : AltSeq Nat :=
  ⟨prices [0, 3, 2, 3, 0, 1, 0, 1], by decide +kernel⟩

/-- `sep7Base` 满足相邻共端约束 `Zigzag Nat`。 -/
def sep7Zig : Zigzag Nat :=
  ⟨sep7Base, by decide +kernel⟩

/-- 默认九段规则在 `sep7Base` 上的单行塔 `[[0, 7]]`（途径二扩展升级占优）。 -/
def sep7CarryTower : LevelTower rC pol sep7Base :=
  mkOneRowTower rC pol sep7Base
    ⟨[0, 7], by decide, by decide, by decide⟩ (by decide) (by decide)

/-- 不设上限规则在 `sep7Base` 上的单行塔 `[[0, 4]]`。 -/
def sep7NoCapTower : LevelTower rN pol sep7Base :=
  mkOneRowTower rN pol sep7Base
    ⟨[0, 4], by decide, by decide, by decide⟩ (by decide) (by decide)

/-- 目标深度 0 同级别规则在 `sep7Base` 上的单行塔 `[[0, 3, 6]]`。 -/
def sep7SameTower : LevelTower rS0 pol sep7Base :=
  mkOneRowTower rS0 pol sep7Base
    ⟨[0, 3, 6], by decide, by decide, by decide⟩ (by decide) (by decide)

/-- 7 段全非空最小分离见证（配下界 `three_rules_no_all_nonempty_separation_len_le_six`）：
在 `sep7Base` 上，三者均在起点 0 闭合非空首块且占优首块尾两两不同（依次为 `7`、`4`、`3`），
对应的局部规范塔均非空且切点依次为 `[[0, 7]]`、`[[0, 4]]`、`[[0, 3, 6]]`。 -/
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

/-! ## 四、第 6 项：两条已知负面结果的现式与旧式对照见证 -/

/-- 第 6 项前件对照见证（使用主干 4 段共端折线 `bS = [1, 0, 3, 2, 3]`）：
首三段不成核而第 1 至 3 段成核；目标深度 0 同级别规则在此输入上，现行 `IsLocalCanonical`
接受空塔（故恰有唯一空塔），旧全起点 `IsLegacyAllStartsCanonical` 拒绝空塔（对应主干无旧塔定理）。 -/
theorem sameLevel0_unseeded_head_legacy_vs_local :
    bS.items.length = 4 ∧
    Center.window? bS.items 0 3 = none ∧
    (Center.window? bS.items 1 4).isSome = true ∧
    rS0.ends 0 bS.items [] 0 = [] ∧
    rS0.ends 0 bS.items [] 1 = [(4, 0)] ∧
    IsLocalCanonical (emptyTower rS0 pol bS) = true ∧
    IsLegacyAllStartsCanonical (emptyTower rS0 pol bS) = false := by
  decide +kernel

/-- 第 6 项后件（连续突破）：4 段严格共端突破折线 `[20, 10, 20, 10, 35]`（前 3 段成核 `[10, 20]`，第 4 段突破至 35）。 -/
def break4Base : AltSeq Nat :=
  ⟨prices [20, 10, 20, 10, 35], by decide +kernel⟩

/-- `break4Base` 满足相邻共端约束 `Zigzag Nat`。 -/
def break4Zig : Zigzag Nat :=
  ⟨break4Base, by decide +kernel⟩

/-- 在 `break4Base` 后追加第 5 段回试（35 回落至 25，严格高于核上沿 20）。 -/
def break5Base : AltSeq Nat :=
  ⟨prices [20, 10, 20, 10, 35, 25], by decide +kernel⟩

/-- `break5Base` 满足相邻共端约束 `Zigzag Nat`。 -/
def break5Zig : Zigzag Nat :=
  ⟨break5Base, by decide +kernel⟩

/-- 不设上限规则在 `break5Base` 上的单行塔 `[[0, 4]]`。 -/
def break5NoCapTower : LevelTower rN pol break5Base :=
  mkOneRowTower rN pol break5Base
    ⟨[0, 4], by decide, by decide, by decide⟩ (by decide) (by decide)

/-- 第 6 项后件连续突破见证：在 4 段共端突破输入 `break4Base` 上，`noCapRule` 自起点 0 不闭块，
空塔在现行 `IsLocalCanonical` 与旧全起点 `IsLegacyAllStartsCanonical` 下均为真（同输入上
`sameLevelRule 0 noCapRule` 切出 `[(3, 0)]`）；追加第 5 段回试至 `break5Base` 后，
`noCapRule` 立即在 4 处闭块并得到规范塔 `[[0, 4]]`。 -/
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

/-- 第 6 项后件（跳空突破）：4 段非共端跳空突破输入（前 3 段成核 `[10, 20]`，第 4 段跳空至 `[25, 35]`）。 -/
def gapBreak4Base : AltSeq Nat :=
  ⟨[mkSegNat .up 10 20 0 (by decide),
    mkSegNat .down 10 20 1 (by decide),
    mkSegNat .up 10 20 2 (by decide),
    mkSegNat .down 25 35 3 (by decide)], by decide⟩

/-- 第 6 项后件跳空突破见证：在 4 段跳空突破输入 `gapBreak4Base` 上，默认九段规则因第 4 段脱核
立即闭合 `[(3, 0)]`，而不设上限规则仍不闭块（`ends = []`），空塔在现行与旧式规范性下均为真。 -/
theorem nocap_four_seg_gap_breakout_no_block :
    gapBreak4Base.items.length = 4 ∧
    (Center.window? gapBreak4Base.items 0 3).isSome = true ∧
    rC.ends 0 gapBreak4Base.items [] 0 = [(3, 0)] ∧
    rN.ends 0 gapBreak4Base.items [] 0 = [] ∧
    IsLocalCanonical (emptyTower rN pol gapBreak4Base) = true ∧
    IsLegacyAllStartsCanonical (emptyTower rN pol gapBreak4Base) = true := by
  decide +kernel

/-! ## 五、第 7 项：塔的移位对照见证（27 段移位、委托不匹配与越界截断反例） -/

/-- 27 段 `[0, 1]` 严格共端交替震荡输入。 -/
def osc27Base : AltSeq Nat :=
  ⟨prices (oscPts 27), by decide +kernel⟩

/-- 目标深度 1、委托默认九段规则的同级别实例。 -/
def rSL1Carry : BlockRule.{0} := sameLevelRule 1 rC

/-- 将 `rSL1Carry` 的目标深度平移 1 后所得的目标深度 0 实例。 -/
def rSL0Carry : BlockRule.{0} := sameLevelRule 0 rC

/-- 在 27 段交替输入 `osc27Base` 上，先沿 `[0, 9, 18, 27]` 粗化至第 1 层阶段（3 个粗化段）：
`rSL1Carry` 在深度 1 给出唯一占优块尾 `[(3, 0)]`；若重起时保持绝对目标深度 1 不平移，
在深度 0 走九段规则返回 `[]`（丢失顶层块 `[0, 27]`）；若将目标深度平移为 0（`rSL0Carry`），
在深度 0 返回 `[(3, 0)]` 与原规则深度 1 完全一致。 -/
theorem sameLevel1_carry_27_unshifted_vs_shifted :
    osc27Base.items.length = 27 ∧
    (((Stage.bottom osc27Base).ascend pol [0, 9, 18, 27]).any fun (_, st1) =>
      st1.items.length == 3 &&
      rSL1Carry.ends 1 st1.items [] 0 == [(3, 0)] &&
      rSL1Carry.ends 0 st1.items [] 0 == [] &&
      rSL0Carry.ends 0 st1.items [] 0 == [(3, 0)]) = true := by
  decide +kernel

/-- 3 段 `[0, 1]` 严格共端成核输入，用于移位规则的轻量级分歧见证。 -/
def osc3Items : List (Seg Nat) := prices [0, 1, 0, 1]

/-- 委托规则匹配前提不可省见证（`d = 2, k = 1`）：原规则为 `sameLevelRule 2 (sameLevelRule 1 rC)`；
若仅把外层目标深度从 2 平移为 1 而不平移内层委托规则，深度 0 评分返回 `none`，与原规则深度 1 的
`some 0` 不相等；同时把内层委托规则平移为 `sameLevelRule 0 rC` 后，深度 0 与原规则深度 1 均为 `some 0`。 -/
theorem sameLevel_shift_requires_subrule_match :
    (sameLevelRule 2 (sameLevelRule 1 rC)).rank 1 osc3Items [] 0 3 = some 0 ∧
    (sameLevelRule 1 (sameLevelRule 1 rC)).rank 0 osc3Items [] 0 3 = none ∧
    (sameLevelRule 1 (sameLevelRule 0 rC)).rank 0 osc3Items [] 0 3 = some 0 := by
  decide

/-- `k ≤ d` 前提不可省见证（`d = 0, k = 1`）：自然数截断减法使 `sameLevelRule (0 - 1) noCapRule`
退化为 `sameLevelRule 0 noCapRule`，在深度 0 给 `some 0`，而原规则在深度 `1 + 0 = 1` 给 `none`；
超过目标深度时与之匹配的规则是 `silentRule`（恒返回 `none`）。 -/
theorem sameLevel_shift_past_target_truncation_counterexample :
    (sameLevelRule 0 noCapRule).rank (1 + 0) osc3Items [] 0 3 = none ∧
    (sameLevelRule (0 - 1) noCapRule).rank 0 osc3Items [] 0 3 = some 0 ∧
    (silentRule.{0}).rank 0 osc3Items [] 0 3 = none := by
  decide

end ChanTest.SameLevelNoCapWitnesses
