# FM-23（#2668）M8 同级别与不设上限对照实例：主干对照与陈述起草报告

- 对应票号：Newchanlun/NewChanlun#2668（FM-23，M8 同级别与不设上限对照实例）
- 主干基线提交：`93e86d558563463f1765b880ae1eb91b454ee6b6`
- 任务书提交：`568cfe455f9fe200c828469bcff4989b3d5a9b6d`（`pack/w4-stmts/briefs/DRAFT-FM-23.md`，SHA-256 `753d89afadaee324d998d9bc3468694f008a9dc7d45aacbfbe7d4441bb32545a` 已核验一致）
- 工具链：Lean 4.36.0（OrbStack Ubuntu arm64，只读挂载金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`）

## 一、环境磁盘基线（`df -h`）

macOS 宿主：

```text
Filesystem            Size    Used   Avail Capacity Mounted on
/dev/disk3s1s1       926Gi    15Gi    59Gi    21%   /
/dev/disk3s5         926Gi   823Gi    59Gi    94%   /System/Volumes/Data
/dev/disk7s1         931Gi   905Gi    26Gi    98%   /Volumes/AgentStorage
OrbStack:/OrbStack   113Gi    58Gi    56Gi    51%   /Users/silencehan/OrbStack
```

OrbStack Linux（`ubuntu`）：

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       114G   58G   56G  51% /
mac             932G  906G   26G  98% /Volumes
```

## 二、逐项对照主干表

主干核对范围包括 `formal_math/Chan/Defs/Level/`、`formal_math/Chan/Proofs/`、`formal_math/ChanTest/` 与 `formal_math/Chan/Audit/` 全部相关模块（核心定义在 `SameLevel.lean`、`NoCap.lean`、`CarryNine.lean`、`Rule.lean`、`Tower.lean`、`Canonical.lean`、`SameLevelSearchLead.lean`）。

| 票面项 | 子项说明 | 状态 | 主干已有（全限定名、文件与行号、覆盖情况与差距） | 缺什么 | 形状未定 |
|---|---|---|---|---|---|
| 1a | 同级别规则满足五项接口律 `InterfaceLaws` | 已有（完全覆盖） | `Chan.Proofs.InterfaceLaws.sameLevel_interfaceLaws`（`Chan/Proofs/InterfaceLaws.lean:2006`）、`sameLevel_zero_interfaceLaws`（`:2017`）、`sameLevel_carry_interfaceLaws`（`:2023`）、`sameLevel_nocap_interfaceLaws`（`:2028`），以及五项拆条定理（`:1857`、`:1873`、`:1891`、`:1899`、`:1925`）。陈述完全覆盖五项 `InterfaceLaws`（不含 `CarryBoundedProp`）。 | 无（不重写陈述） | 无 |
| 1b | 同级别规则的单核延伸界 `CarryBoundedProp` | 缺 | 主干仅在 `Chan/Proofs/SameLevelSearchLead.lean:461` 证了并列规则 `sameLevelSearchLead_zero_carryBounded3`，对 `sameLevelRule` 本身无 `CarryBoundedProp` 定理。 | 补 `sameLevel_zero_carryBounded3`、条件版 `sameLevel_carryBounded`（要求 `3 ≤ bound` 与委托规则满足同界）、以及正深度委托 `noCapRule` 时的反面定理 `sameLevel_succ_nocap_not_carryBounded`。 | 无 |
| 2 | 同级别规则的规范塔若存在则唯一 | 已有（完全覆盖） | `Chan.Proofs.CanonicalTower.sameCuts_of_localCanonical`（`Chan/Proofs/CanonicalTowerBase.lean:423`，对任意规则成立）、`sameCuts_of_localCanonicalDecomp`（`:429`）、`localCanonicalDecomp_eq_of_sameCuts`（`:529`）；`Chan.Proofs.CanonicalTower.localCanonical_sameLevel_unique`（`Chan/Proofs/CanonicalTowerExistence.lean:237`）、`localCanonical_sameLevel_zero_unique`（`:243`）、`localCanonical_sameLevel_carry_param_unique`（`:248`）、`localCanonical_sameLevel_carry_default_unique`（`:253`）、`localCanonical_sameLevel_nocap_unique`（`:258`），及对象相等与无前件闭环版（`:275` 至 `:382`）；旧式全起点规范性亦有 `Chan.Proofs.CanonicalTower.History.legacy_sameCuts_of_local`（`Chan/Proofs/CanonicalTowerHistory.lean:95`）。主干不仅覆盖唯一性，且覆盖存在性与子类型相等。 | 无（不重写陈述） | 无 |
| 3a | 不设上限规则满足五项接口律 `InterfaceLaws` | 已有（完全覆盖） | `Chan.Proofs.InterfaceLaws.nocap_interfaceLaws`（`Chan/Proofs/InterfaceLaws.lean:1842`）及其五项拆条定理（`nocap_contracts` `:1724`、`nocap_seeded` `:1744`、`nocap_orderInvariant` `:1767`、`nocap_mirrorInvariant` `:1772`、`nocap_stable` `:1809`）。经读 `Rule.lean:141-184` 确认：主干 `InterfaceLaws` 仅含上述五项，不含延伸界 `CarryBoundedProp`；故 `nocap_interfaceLaws` 证的正是「除延伸界以外的全部五项接口律」。 | 无（不重写陈述） | 无 |
| 3b | 不设上限规则不满足延伸界（`CarryBoundedProp` 与 `BlockLengthBounded`） | 缺 | 主干仅在 `ChanTest/LevelTowerWitnesses.lean:157` 对手构测试规则 `freeExtension` 证了 `free_extension_no_uniform_bound`，对现行 `noCapRule` 本身没有任何否定 `CarryBoundedProp` 或具体反例见证。 | 补一般否定陈述 `nocap_not_carryBounded`、`nocap_not_blockLengthBounded`，及具体 12 段共端见证 `nocap_violates_carryBounded_9_and_10`（同时打破界 9 与界 10）。 | 无 |
| 4 | 永久震荡在不设上限时永不升级 | 缺 | 主干在 `Chan/Audit/Math/Fm84B37.lean` 仅有字面结构 `SubOscillation` 审计，对 `noCapRule` 与 `LevelTower` 现行声明没有任何永久震荡不升级定理或与九段进位对比的见证。 | 补同核持续延伸条件 `AllExtendInitialCore`、手给 `[0, 1]` 严格共端永久震荡族 `oscAltSeq` / `oscZigzag`，一般陈述 `nocap_allExtendInitialCore_ends_nil`、`nocap_allExtendInitialCore_unique_empty_tower`、`nocap_oscAltSeq_never_upgrades`，及 9 段进位对比见证 `osc9_nocap_empty_vs_carry_upgrade`。 | 无 |
| 5 | 三个实例在同一输入上分块不同的最小例 | 缺（主干有非最小例与按名误检项） | 1）票面点名核查的 `ChanTest.Fm2555StructureWitnesses.shortest4_all_three_distinct`（`ChanTest/Fm2555StructureWitnesses.lean:449`）经读陈述确认不是本项：它在单一规则 `ruleSeedReq` 下比较起笔、收笔、净价三种方向读数，而非三个块规则实例。2）`Chan.Audit.Separation.Fm80LevelRules.threeMainlineRules`（`Chan/Audit/Separation/Fm80LevelRules.lean:24`）虽分离三规则首块尾（10、9、3），但输入为 11 段折线，不是最小例，且未证塔级切点与最小性下界。 | 补齐三种最小口径的严格下界陈述（`three_rules_no_separation_len_le_four`、`three_rules_no_zigzag_separation_len_le_five`、`three_rules_no_all_nonempty_separation_len_le_six`）与配对最小见证（5 段一般 `AltSeq` `sep5_general_altseq_minimal`、6 段共端 `Zigzag` `sep6_zigzag_minimal`、7 段全非空最小例 `sep7_all_nonempty_minimal`）。 | 无 |
| 6a | 负面结果一：同级别规则在首段不成核输入上的规范塔（旧式无塔、现式唯一空塔） | 部分已有（有具体见证 `bS`，缺一般定理） | 主干 `Chan/Proofs/CanonicalTowerHistory.lean` 已有具体 4 段输入 `bS` 上的 `legacy_missing_sameLevel0_nocap`（`:288`）、`legacy_missing_sameLevel0_any`（`:293`）、`empty_localCanonical_sameLevel0_bS`（`:335`）、`localCanonical_not_iff_legacy`（`:756`），但缺对任意首三段不成核输入的一般结构定理。 | 补一般定理 `sameLevel_zero_unseeded_head_local_empty`（现式仅需首三段不成核即恰有唯一空塔）与 `sameLevel_zero_unseeded_head_with_later_seed_no_legacy`（旧式需首三段不成核且后续某处成核才无塔），并在见证文件加两半合写对照 `sameLevel0_unseeded_head_legacy_vs_local`。 | 无 |
| 6b | 负面结果二：不设上限规则在四段突破输入上不闭块 | 部分已有（仅有单点 `rank` 检查，缺块尾空、塔级规范性与一般定理） | 主干 `ChanTest/Closeout2320Regressions.lean:688` 的 `w13_nocap_continuous_vs_unretested` 仅检查了 `noCapRule.rank 0 w11cSteps [] 0 3 = none`，未检查全部块尾 `ends = []`、未区分现式与旧式规范塔，也未证 `length ≤ 4` 一般定理。 | 补一般定理 `nocap_rank_none_of_len_le_four` 与 `nocap_empty_canonical_of_len_le_four`（说明长度不超过 4 时不闭块且现式与旧式均恰有一座空塔），及连续突破与跳空突破两份见证（`nocap_four_seg_continuous_breakout_no_block` 附 5 段加回试立即闭块对照、`nocap_four_seg_gap_breakout_no_block` 附默认九段闭块对照）。 | 无 |
| 7a | 塔的移位：不设上限规则满足 `DepthShiftRank noCapRule noCapRule k` | 缺（主干仅有一条具体 24 段见证） | 主干 `Chan/Proofs/LevelTowerBasics.lean:25` 定义了 `DepthShiftRank`、`:31` 定义了 `DepthShiftAgreement`、`:980` 证了通用重起定理 `local_canonical_restart_cuts_iff`；`ChanTest/LevelTowerWitnesses.lean:307` 仅有具体 24 段见证 `nocap_restart_keeps_suffix_on_joined24`，无对 `noCapRule` 的一般 `DepthShiftRank` 定理。 | 补 `nocap_depthShiftRank` 与 `nocap_depthShiftAgreement`。 | 无 |
| 7b | 塔的移位：同级别规则保持绝对目标参数时不满足 | 部分已有（主干有 9 段切点变化见证，缺一般否定定理与 27 段见证） | 主干 `ChanTest/LevelTowerWitnesses.lean:287` 有 9 段例 `samelevel_unshifted_restart_changes_cuts`（`d = 0, k = 1`），未查见 27 段见证，也无否定 `DepthShiftRank` 的一般定理。 | 补一般否定定理 `sameLevel_unshifted_not_depthShiftRank`（对任意 `d, sub` 与 `0 < k` 成立），及 27 段移位前后对比见证 `sameLevel1_carry_27_unshifted_vs_shifted`。 | 无 |
| 7c | 塔的移位：同级别规则目标参数平移且委托规则匹配时满足 | 缺 | 主干无任何针对 `sameLevelRule` 的正移位定理。 | 补条件定理 `sameLevel_shifted_depthShiftRank_of_lt`（弱前提仅限 `j < d - k`）、`sameLevel_shifted_depthShiftRank`、`sameLevel_shifted_depthShiftAgreement`、`sameLevel_shifted_to_zero_depthShiftAgreement`（`k = d` 无需委托匹配）、两个标准特化（`sameLevel_shifted_nocap_depthShiftRank`、`sameLevel_shifted_carry_depthShiftRank`）、超目标深度定理 `sameLevel_past_target_depthShiftAgreement`（`d < k` 匹配 `silentRule`），以及委托不匹配与越界截断两份反例见证（`sameLevel_shift_requires_subrule_match`、`sameLevel_shift_past_target_truncation_counterexample`）。 | 无 |

## 三、`Fm23Stmts.lean` 新增陈述清单（25 条）与实算验证

命名空间：`Chan.Proofs.SameLevelNoCapBasics`。全部 25 条陈述与 5 项辅助定义（`AllExtendInitialCore`、`oscSeg`、`oscSegsFrom`、`oscAltSeq`、`oscZigzag`，辅助定义无 `sorry`）均已在主干基线通过 `lake env lean` 类型检查（日志 `fm23_stmts_typecheck.log`，零错误，除预期 `sorry` 外零警告），且所有带前提的陈述均已由 `check_premises.lean`（日志 `check_premises.log`）无 `sorry` 构造出满足全部前提的实例。

1. 对应第 1 项：`sameLevel_zero_carryBounded3`
   - 签名：`theorem sameLevel_zero_carryBounded3 (sub : BlockRule.{u}) : CarryBoundedProp (sameLevelRule 0 sub) 3`
   - 实算依据：目标深度 0 时合法块长恒为 3，任意块内起点的 `extRun` 不超过 3。
2. 对应第 1 项：`sameLevel_carryBounded`
   - 签名：`theorem sameLevel_carryBounded (d bound : Nat) (sub : BlockRule.{u}) (h3 : 3 ≤ bound) (hsub : CarryBoundedProp sub bound) : CarryBoundedProp (sameLevelRule d sub) bound`
   - 实算与前提实例：`d = 1, bound = 3, sub = sameLevelSearchLeadRule 0 noCapRule` 及 `d = 1, bound = 9, sub = cleanSplitRule.{0}` 均满足前提；若省略 `3 ≤ bound`，取 `bound = 2, sub = silentRule` 即得反例。
3. 对应第 1 项与第 3 项：`sameLevel_succ_nocap_not_carryBounded`
   - 签名：`theorem sameLevel_succ_nocap_not_carryBounded (d bound : Nat) : ¬ CarryBoundedProp (sameLevelRule (d + 1) noCapRule) bound`
   - 实算依据：深度 `0 < d + 1` 委托给 `noCapRule`，继承其无统一延伸界的性质。
4. 对应第 3 项：`nocap_not_carryBounded`
   - 签名：`theorem nocap_not_carryBounded (bound : Nat) : ¬ CarryBoundedProp noCapRule bound`
   - 实算结果（`explore_fm23.log`）：对 `bound ∈ {0, 1, 2, 3, 5, 9, 10}` 取 `m = 2 * (bound + 2)` 段 `[10, 20]` 震荡接 `[10, 30]`、`[30, 25]`，`noCapRule.ends 0 xs [] 0 = [(m + 1, 0)]`，`extRun = m + 1 > bound`，`CarryBounded = false`。
5. 对应第 3 项：`nocap_not_blockLengthBounded`
   - 签名：`theorem nocap_not_blockLengthBounded (bound : Nat) : ∃ (xs : List (Seg Nat)), BlockLengthBounded noCapRule bound 0 xs [] 0 = false`
   - 实算结果（`explore_fm23.log`）：同一输入族同时给出 `BlockLengthBounded = false`。
6. 对应第 4 项：`nocap_allExtendInitialCore_ends_nil`
   - 签名：`theorem nocap_allExtendInitialCore_ends_nil {A : Type} [LinearOrder A] {xs : List (Seg A)} (hcore : AllExtendInitialCore xs) (k : Nat) (past : List Nat) : noCapRule.ends k xs past 0 = []`
   - 实算与前提实例：`xs = (oscAltSeq 4).items` 满足 `AllExtendInitialCore`；任意前缀上 `extRun` 均等于前缀全长，故 `xs.take t` 在 `z.stop` 越界返回 `none`。
7. 对应第 4 项：`nocap_allExtendInitialCore_unique_empty_tower`
   - 签名：`theorem nocap_allExtendInitialCore_unique_empty_tower {A : Type} [LinearOrder A] (dir : CoarseDirPolicy) {base : AltSeq A} (hcore : AllExtendInitialCore base.items) : (∀ t : LevelTower noCapRule dir base, ValidDecomp t = true → t.cuts = []) ∧ (∃ a : LocalCanonicalDecomp noCapRule dir base, a.val.cuts = [] ∧ ∀ b : LocalCanonicalDecomp noCapRule dir base, b.val.cuts = [])`
   - 实算依据：起点 0 无合法块尾直接迫使全部合法塔与唯一局部规范塔皆为空塔。
8. 对应第 4 项：`nocap_oscAltSeq_never_upgrades`
   - 签名：`theorem nocap_oscAltSeq_never_upgrades (n : Nat) (dir : CoarseDirPolicy) : (∃ a : LocalCanonicalDecomp noCapRule dir (oscAltSeq n), a.val.cuts = [] ∧ ∀ b : LocalCanonicalDecomp noCapRule dir (oscAltSeq n), b.val.cuts = []) ∧ (∃ a : LegacyAllStartsDecomp noCapRule dir (oscAltSeq n), a.val.cuts = [] ∧ ∀ b : LegacyAllStartsDecomp noCapRule dir (oscAltSeq n), b.val.cuts = [])`
   - 实算结果（`explore_fm23.log` 与 `search_min_sep.log`）：对 `n ∈ {0, 1, 2, 3, 4, 8, 9, 10, 18, 27, 28, 30, 81}`，`noCapRule` 规范塔切点恒为 `[]`；同输入上默认九段规则在 `n = 9` 已有 `[[0, 9]]`（`ends = [(9, 2)]`），在 `n = 81` 升出两层塔 `[[0, 9, 18, 27, 36, 45, 54, 63, 72, 81], [0, 81]]`。
9. 对应第 5 项：`three_rules_no_separation_len_le_four`
   - 签名：`theorem three_rules_no_separation_len_le_four {A : Type} [LinearOrder A] (dir : CoarseDirPolicy) {base : AltSeq A} (hlen : base.items.length ≤ 4) (tC : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir base) (tN : LocalCanonicalDecomp noCapRule dir base) (tS : LocalCanonicalDecomp (sameLevelRule 0 noCapRule) dir base) : tC.val.cuts = tN.val.cuts ∨ tC.val.cuts = tS.val.cuts ∨ tN.val.cuts = tS.val.cuts`
   - 实算结果（`search_gap.log`）：一般 `AltSeq` 在 `len = 4`（1296 条序列）上 `anySep = none`，而在 `len = 5` 首次分离。
10. 对应第 5 项：`three_rules_no_zigzag_separation_len_le_five`
    - 签名：`theorem three_rules_no_zigzag_separation_len_le_five {A : Type} [LinearOrder A] (dir : CoarseDirPolicy) {z : Zigzag A} (hlen : z.val.items.length ≤ 5) (tC : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir z.val) (tN : LocalCanonicalDecomp noCapRule dir z.val) (tS : LocalCanonicalDecomp (sameLevelRule 0 noCapRule) dir z.val) : tC.val.cuts = tN.val.cuts ∨ tC.val.cuts = tS.val.cuts ∨ tN.val.cuts = tS.val.cuts`
    - 实算结果（`search_min_sep.log`、`search_gap.log`）：共端 `Zigzag` 在 `len = 3, 4, 5`（`len = 5, maxVal = 5` 共 2353 条折线）上 `anySep = none`，而在 `len = 6` 首次分离。
11. 对应第 5 项：`three_rules_no_all_nonempty_separation_len_le_six`
    - 签名：`theorem three_rules_no_all_nonempty_separation_len_le_six {A : Type} [LinearOrder A] (dir : CoarseDirPolicy) {base : AltSeq A} (hlen : base.items.length ≤ 6) (tC : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir base) (tN : LocalCanonicalDecomp noCapRule dir base) (hne : tN.val.cuts ≠ []) : tC.val.cuts = tN.val.cuts`
    - 实算与前提实例（`search_min_sep.log`、`search_gap.log`）：`len ≤ 6` 上 `allNonemptyCut = none`、`allNonemptyEnd = none`；主干 `bPos`（长度 6）满足全部前提且三者中 `tC` 与 `tN` 切点均为 `[[0, 5]]`；`len = 7` 首次出现全非空分离。
12. 对应第 6 项 A：`sameLevel_zero_unseeded_head_local_empty`
    - 签名：`theorem sameLevel_zero_unseeded_head_local_empty {P : Type u} [LinearOrder P] (sub : BlockRule.{u}) (dir : CoarseDirPolicy) {base : AltSeq P} (hno : Center.window? base.items 0 3 = none) : (∀ t : LevelTower (sameLevelRule 0 sub) dir base, ValidDecomp t = true → t.cuts = []) ∧ (∃ a : LocalCanonicalDecomp (sameLevelRule 0 sub) dir base, a.val.cuts = [] ∧ ∀ b : LocalCanonicalDecomp (sameLevelRule 0 sub) dir base, b.val.cuts = [])`
    - 实算与前提实例：主干 `bS` 满足 `Center.window? bS.items 0 3 = none`。
13. 对应第 6 项 A：`sameLevel_zero_unseeded_head_with_later_seed_no_legacy`
    - 签名：`theorem sameLevel_zero_unseeded_head_with_later_seed_no_legacy {P : Type u} [LinearOrder P] (sub : BlockRule.{u}) (dir : CoarseDirPolicy) {base : AltSeq P} (hno : Center.window? base.items 0 3 = none) {i : Nat} (hi : i < base.items.length) (hlater : (Center.window? base.items i (i + 3)).isSome = true) : ¬ Nonempty (LegacyAllStartsDecomp (sameLevelRule 0 sub) dir base)`
    - 实算与前提实例：主干 `bS` 与 `i = 1` 满足全部前提。
14. 对应第 6 项 B：`nocap_rank_none_of_len_le_four`
    - 签名：`theorem nocap_rank_none_of_len_le_four {A : Type} [LinearOrder A] {xs : List (Seg A)} (hlen : xs.length ≤ 4) (k : Nat) (past : List Nat) (i j : Nat) : noCapRule.rank k xs past i j = none`
    - 实算结果（`explore_fm23.log`、`verify_candidates.log`）：闭合需要 `k ≥ seed + 3` 且存在回试段 `xs[k + 1]`，故长度不超过 4 时不可能闭块。
15. 对应第 6 项 B：`nocap_empty_canonical_of_len_le_four`
    - 签名：`theorem nocap_empty_canonical_of_len_le_four {A : Type} [LinearOrder A] (dir : CoarseDirPolicy) {base : AltSeq A} (hlen : base.items.length ≤ 4) : (∀ t : LevelTower noCapRule dir base, ValidDecomp t = true → t.cuts = []) ∧ (∃ a : LocalCanonicalDecomp noCapRule dir base, a.val.cuts = [] ∧ ∀ b : LocalCanonicalDecomp noCapRule dir base, b.val.cuts = []) ∧ (∃ a : LegacyAllStartsDecomp noCapRule dir base, a.val.cuts = [] ∧ ∀ b : LegacyAllStartsDecomp noCapRule dir base, b.val.cuts = [])`
    - 实算结果：因任意起点 `i` 均无合法块尾，长度不超过 4 时现式与旧式规范性下均恰有一座空塔。
16. 对应第 7 项：`nocap_depthShiftRank`
    - 签名：`theorem nocap_depthShiftRank (k : Nat) : DepthShiftRank noCapRule noCapRule k`
    - 实算依据：`noCapRule.rank` 忽略深度参数。
17. 对应第 7 项：`nocap_depthShiftAgreement`
    - 签名：`theorem nocap_depthShiftAgreement (k : Nat) : DepthShiftAgreement noCapRule noCapRule k`
    - 实算依据：`noCapRule.rank` 与 `noCapRule.confirmed` 均忽略深度参数。
18. 对应第 7 项：`sameLevel_unshifted_not_depthShiftRank`
    - 签名：`theorem sameLevel_unshifted_not_depthShiftRank (d k : Nat) (sub : BlockRule.{u}) (hk : 0 < k) : ¬ DepthShiftRank (sameLevelRule d sub) (sameLevelRule d sub) k`
    - 实算依据：在 `j = d` 处，左侧对 3 段成核输入返回 `some 0`，右侧在深度 `k + d > d` 返回 `none`。
19. 对应第 7 项：`sameLevel_shifted_depthShiftRank_of_lt`
    - 签名：`theorem sameLevel_shifted_depthShiftRank_of_lt (d k : Nat) (hk : k ≤ d) (sub subRestart : BlockRule.{u}) (hsub : ∀ {A : Type u} [LinearOrder A] (j : Nat) (xs : List (Seg A)) (past : List Nat) (i stop : Nat), j < d - k → subRestart.rank j xs past i stop = sub.rank (k + j) xs past i stop) : DepthShiftRank (sameLevelRule d sub) (sameLevelRule (d - k) subRestart) k`
    - 实算与前提实例：`d = 2, k = 1, sub = subRestart = noCapRule` 满足全部前提。
20. 对应第 7 项：`sameLevel_shifted_depthShiftRank`
    - 签名：`theorem sameLevel_shifted_depthShiftRank (d k : Nat) (hk : k ≤ d) (sub subRestart : BlockRule.{u}) (hsub : DepthShiftRank sub subRestart k) : DepthShiftRank (sameLevelRule d sub) (sameLevelRule (d - k) subRestart) k`
    - 实算与前提实例：同上。
21. 对应第 7 项：`sameLevel_shifted_depthShiftAgreement`
    - 签名：`theorem sameLevel_shifted_depthShiftAgreement (d k : Nat) (hk : k ≤ d) (sub subRestart : BlockRule.{u}) (hsub : DepthShiftAgreement sub subRestart k) : DepthShiftAgreement (sameLevelRule d sub) (sameLevelRule (d - k) subRestart) k`
    - 实算与前提实例：同上。
22. 对应第 7 项：`sameLevel_shifted_to_zero_depthShiftAgreement`
    - 签名：`theorem sameLevel_shifted_to_zero_depthShiftAgreement (d : Nat) (sub subRestart : BlockRule.{u}) : DepthShiftAgreement (sameLevelRule d sub) (sameLevelRule 0 subRestart) d`
    - 实算依据：平移至目标深度 0 后不再调用委托子规则。
23. 对应第 7 项：`sameLevel_shifted_nocap_depthShiftRank`
    - 签名：`theorem sameLevel_shifted_nocap_depthShiftRank (d k : Nat) (hk : k ≤ d) : DepthShiftRank (sameLevelRule d noCapRule) (sameLevelRule (d - k) noCapRule) k`
    - 实算与前提实例：`d = 2, k = 1`。
24. 对应第 7 项：`sameLevel_shifted_carry_depthShiftRank`
    - 签名：`theorem sameLevel_shifted_carry_depthShiftRank (d k : Nat) (hk : k ≤ d) (p : CarryNineParams) : DepthShiftRank (sameLevelRule d (carryNineRule p)) (sameLevelRule (d - k) (carryNineRule p)) k`
    - 实算与前提实例：`d = 2, k = 1, p = CarryNineParams.default`（并由 `osc27` 见证核验）。
25. 对应第 7 项：`sameLevel_past_target_depthShiftAgreement`
    - 签名：`theorem sameLevel_past_target_depthShiftAgreement (d k : Nat) (hk : d < k) (sub : BlockRule.{u}) : DepthShiftAgreement (sameLevelRule d sub) (silentRule.{u}) k`
    - 实算与前提实例：`d = 0, k = 1`。

## 四、`Fm23Witnesses.lean` 具体见证清单（11 条）

命名空间：`ChanTest.SameLevelNoCapWitnesses`。全部 11 条见证均用 `decide` 或 `decide +kernel` 在默认配额下完整证完，零 `sorry`、零局部 `set_option`、零禁用构造；`witness_axioms.log` 确认 11 条定理仅依赖 `[propext, Quot.sound]`。

| 序号 | 定理名 | 对应项 | 见证内容摘要 |
|---|---|---|---|
| 1 | `nocap_violates_carryBounded_9_and_10` | 第 3 项 | 12 段共端折线 `[10, 20, ..., 10, 30, 25]`：`noCapRule` 闭块 `[(11, 0)]`，`extRun = 11`，同时否定 `CarryBounded`（界 9 与界 10）与 `BlockLengthBounded`（界 10）。 |
| 2 | `osc9_nocap_empty_vs_carry_upgrade` | 第 4 项 | 9 段 `[0, 1]` 震荡折线：`noCapRule` 现式与旧式均为空塔；默认九段规则给出 `[(9, 2)]`、`atCarryCap = true` 且局部规范塔 `[[0, 9]]`。 |
| 3 | `sep5_general_altseq_minimal` | 第 5 项 | 5 段非共端 `AltSeq` 最小分离例：三者规范塔切点为 `[[0, 4]]`、`[]`、`[[0, 3]]`（配 4 段下界）。 |
| 4 | `sep6_zigzag_minimal` | 第 5 项 | 6 段共端 `Zigzag` `[0, 1, 0, 3, 2, 3, 0]` 最小分离例：三者规范塔切点为 `[[0, 3]]`、`[]`、`[[0, 3, 6]]`（配 5 段 `Zigzag` 下界）。 |
| 5 | `sep7_all_nonempty_minimal` | 第 5 项 | 7 段共端 `Zigzag` `[0, 3, 2, 3, 0, 1, 0, 1]` 全非空最小分离例：首块尾依次为 `7`、`4`、`3`，规范塔切点依次为 `[[0, 7]]`、`[[0, 4]]`、`[[0, 3, 6]]`（配 6 段全非空下界，比 `Fm80LevelRules` 的 11 段短 4 段）。 |
| 6 | `sameLevel0_unseeded_head_legacy_vs_local` | 第 6 项 A | 4 段共端 `bS`：首三段不成核、第 1 至 3 段成核；`sameLevelRule 0 noCapRule` 的空塔现式 `IsLocalCanonical = true`，旧式 `IsLegacyAllStartsCanonical = false`。 |
| 7 | `nocap_four_seg_continuous_breakout_no_block` | 第 6 项 B | 4 段共端连续突破 `[20, 10, 20, 10, 35]`：`noCapRule` 不闭块，现式与旧式均为空塔（同输入上同级别切 `[(3, 0)]`）；加第 5 段回试至 25 后 `noCapRule` 立即闭块 `[[0, 4]]`。 |
| 8 | `nocap_four_seg_gap_breakout_no_block` | 第 6 项 B | 4 段跳空突破 `[10..20, 10..20, 10..20, 25..35]`：默认九段因脱核闭块 `[(3, 0)]`，`noCapRule` 仍不闭块且现式与旧式均为空塔。 |
| 9 | `sameLevel1_carry_27_unshifted_vs_shifted` | 第 7 项 | 27 段 `[0, 1]` 折线在 `sameLevelRule 1 rC` 下沿 `[0, 9, 18, 27]` 升层后（3 个粗化段）：原规则深度 1 给 `[(3, 0)]`，不平移重起深度 0 给 `[]`，平移为 `sameLevelRule 0 rC` 给 `[(3, 0)]`。 |
| 10 | `sameLevel_shift_requires_subrule_match` | 第 7 项 | `d = 2, k = 1` 嵌套规则 `sameLevelRule 2 (sameLevelRule 1 rC)`：只平移外层不平移内层时深度 0 给 `none`（原规则深度 1 为 `some 0`），内外同移才匹配。 |
| 11 | `sameLevel_shift_past_target_truncation_counterexample` | 第 7 项 | `d = 0, k = 1` 越界截断反例：`sameLevelRule (0 - 1) noCapRule` 在深度 0 给 `some 0`，与原规则深度 1 的 `none` 不等；越界处须配 `silentRule`。 |

## 五、形状未定的项

无。票面全部 7 项（拆分为 12 个子项）均已确定在现行声明上的准确陈述形状或主干已有引用。

## 六、观察

1. **按名检索排雷（第 5 项）**：票面提示核查的 `ChanTest.Fm2555StructureWitnesses.shortest4_all_three_distinct` 实际比较的是单规则下起笔、收笔、净价三种方向读数，与三块规则实例分离无关。主干仅 `Chan.Audit.Separation.Fm80LevelRules.threeMainlineRules` 做了三规则首块尾分离，但长达 11 段且未证最小性。
2. **接口律与延伸界的口径界限（第 1 项与第 3 项）**：主干 `InterfaceLaws` 固定包含五项（合约、成核、序嵌入、对偶、已确认前缀稳定），延伸界 `CarryBoundedProp` 独立于其外。因此 `nocap_interfaceLaws` 已覆盖「除延伸界以外的全部接口律」；真正缺失的是 `noCapRule` 否定任意延伸界以及 `sameLevelRule` 自身的延伸界正面与条件定理。
3. **永久震荡在 `noCapRule` 下的真实表现（第 4 项）**：经实算，在同核持续震荡输入（例如 `[0, 1]` 交替折线 `oscAltSeq n`）上，`noCapRule` 并非在深度 0 反复成块而停在深度 1，而是连深度 0 都不闭块（因全长延伸使 `xs.take t` 在 `z.stop` 处始终无下一段），唯一规范塔对任意长度皆为空塔 `[]`。这使它与默认九段规则（`n = 9` 即在深度 0 出升级块 `[[0, 9]]`，`n = 81` 升出两层塔）形成鲜明对比，准确支撑「进位前提不可省」。同时注意一般前提 `AllExtendInitialCore` 只能保证从起点 0 无块尾（足够推出全部合法塔与唯一局部规范塔为空），但若非零起点处出现更窄子核则可能在非零起点闭块；全序列同区间（如 `oscAltSeq n`）则对任意起点均不闭块，连旧全起点规范塔也唯一为空。
4. **三实例分离的三种最小长度与机理（第 5 项）**：穷举加分析表明，在 `length ≤ 6` 上只要 `noCapRule` 非空，它只能走第三类事件且块尾必等于最大延伸边界 `seed + extRun`，与默认九段规则的 `coreBroken` 完全重合，故三者全部非空分离的全局理论最小长度就是 7 段（通过 `carryNineRule` 触发途径二扩展升级实现 `7 / 4 / 3` 分离）；若允许其中一个为空塔，一般 `AltSeq` 最小为 5 段，而严格共端 `Zigzag` 因相邻共端迫使第 4 段脱核自动触发第 3 段越核与第三类事件，最小长度上升为 6 段。
5. **第 6 项两条负面结果在现式与旧式下的精确差异**：第一条（同级别首三段不成核）在现行局部规范性下恰有一座唯一空塔，仅在旧全起点规范性下且**后续存在成核位置**时才无塔；第二条（不设上限四段突破）不仅对具体突破输入成立，而且对任意长度不超过 4 的段列均成立，并且因为所有起点均无块尾，在现式与旧式规范性下都恰有一座空塔（追加第 5 段回试后立刻闭块）。
6. **第 7 项平移前提的精确边界**：同级别规则保持绝对目标参数不平移时，对任意 `d, sub` 与 `0 < k` 均不满足 `DepthShiftRank`（在 `j = d` 处直接分离）；目标参数平移为 `d - k` 时，必须同时要求 `k ≤ d`（否则 `Nat` 截断减法导致 `d - k = 0` 出错，超过目标深度 `d < k` 时真正匹配的规则是 `silentRule`）以及委托规则在严格低于 `d - k` 的局部深度上匹配（当 `k = d` 时该条件空真，对任意委托子规则成立）。主干 `LevelTowerWitnesses.lean` 只收了 9 段例，未见 27 段例，本次在 `Fm23Witnesses.lean` 补齐 27 段平移前后对照见证。

## 七、交付文件 SHA-256 与留存产物

- `Fm23Stmts.lean`：`3848319147d38f7509659808232d33b2b4d97feca168456defa9cf30439a5379`
- `Fm23Witnesses.lean`：`8caef78b456fe7be914604bb50f5c280b7ed7d48603dae5dbb0fdc28de640f2f`
- 留存脚本与日志（均在 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm23/`）：
  - `explore_fm23.lean` 与 `explore_fm23.log`（第 3、4、5、6、7 项初次实算）
  - `search_min_sep.lean` 与 `search_min_sep.log`（`Zigzag` 长度 3 至 7 穷举与 81 段永久震荡对照）
  - `search_gap.lean` 与 `search_gap.log`（一般 `AltSeq` 长度 4、5、6 穷举与 `Zigzag` 长度 5 扩域复核）
  - `verify_candidates.lean` 与 `verify_candidates.log`（候选见证实算）
  - `check_premises.lean` 与 `check_premises.log`（全部带前提陈述的可满足性验证）
  - `fm23_stmts_typecheck.log`（`Fm23Stmts.lean` 单文件类型检查日志）
  - `fm23_witnesses_typecheck.log`（`Fm23Witnesses.lean` 单文件内核校验日志）
  - `witness_axioms.log`（`Fm23Witnesses.lean` 全部 11 条见证的 `#print axioms` 输出）
