# FM-23（#2668）陈述草稿非作者反例先行核验报告

结论：可冻结 25 条，须改 0 条，须删 0 条，建议追加 0 条。

- 对应票号：Newchanlun/NewChanlun#2668（FM-23，M8 同级别与不设上限对照实例）
- 主干基线提交：`93e86d558563463f1765b880ae1eb91b454ee6b6`
- 任务书：`pack/w4-stmts/briefs/CEX-FM-23.md`（提交 `b8291e00041b9046d6a7c9da360f40afb1f83f92`，SHA-256 `beeab842499c44b0114d2d8401ca7d18d13c88ca6cacb9fc51b2cd216301aed0`，已核一致）
- 待核草稿（提交 `69f16c539018ef27675d27e45916ea967ff6f81a`）：
  - `pack/w4-stmts/draft/Fm23Stmts.lean`（SHA-256 `3848319147d38f7509659808232d33b2b4d97feca168456defa9cf30439a5379`，已核一致，25 条陈述与 5 个辅助定义）
  - `pack/w4-stmts/draft/Fm23Witnesses.lean`（SHA-256 `8caef78b456fe7be914604bb50f5c280b7ed7d48603dae5dbb0fdc28de640f2f`，已核一致，11 条具体见证）
- 起草报告：`pre-research/fm-pre-w4-draft-fm23/REPORT.md`（分支 `wip/fm-pre-research-mirror`，提交 `3c64a937c96fee5e147e5f09234fde6837d6f20f`，SHA-256 `2514141885e165e4d9e1059d1c3c466cea7d37e66eef458274a7c13de71bc444`）
- 核验工具链：`Lean (version 4.36.0, aarch64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`，OrbStack Ubuntu arm64，只读 bind 挂载金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`（未触碰金源写权限，未重编 Mathlib）

## 一、环境磁盘基线（`df -h`）

macOS 宿主（`logs/df_host.txt`）：

```text
Filesystem            Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s1s1       926Gi    15Gi    58Gi    21%    459k  611M    0%   /
/dev/disk3s5         926Gi   823Gi    58Gi    94%     16M  611M    0%   /System/Volumes/Data
/dev/disk7s1         931Gi   906Gi    26Gi    98%     13M  269M    5%   /Volumes/AgentStorage
OrbStack:/OrbStack   113Gi    58Gi    55Gi    52%       0     0     -   /Users/silencehan/OrbStack
```

OrbStack Linux（`ubuntu`，`logs/df_orb.txt`）：

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       114G   58G   56G  52% /
tmpfs            13G  4.0K   13G   1% /tmp
mac             927G  869G   59G  94% /mnt/mac
```

## 二、「主干已有」各行核对（任务书第 1 项）

经直接读取主干 `93e86d558563463f1765b880ae1eb91b454ee6b6` 源码与运行 `lake env lean` 核验签名（`logs/trunk_signatures.log`），起草方标为「主干已有」或「按名误检」的四处判断全部属实，无不属实项。

| 核对对象 | 起草方判断 | 独立核对结论 | 主干源码与签名依据 |
|---|---|---|---|
| `Chan.Defs.Level.InterfaceLaws` 口径 | 仅含五项接口律，不含延伸界 `CarryBoundedProp` | 属实 | `Chan/Defs/Level/Rule.lean:111-145`：`checkStageInterfaceLaws` 仅合取 `contracts`、`seeded`、`orderInvariant`、`mirrorInvariant`、`stable` 五项；`CarryBoundedProp` 独立定义于同文件 `:177`，`DeterministicRule` 独立定义于 `:201`。 |
| 第 1a 项（同级别规则五项接口律） | 主干已完整覆盖 | 属实 | `Chan/Proofs/InterfaceLaws.lean` 已证 `sameLevel_interfaceLaws`（`:2006`，宇宙多态 `BlockRule.{u}`）、`sameLevel_zero_interfaceLaws`（`:2017`）、`sameLevel_carry_interfaceLaws`（`:2023`）、`sameLevel_nocap_interfaceLaws`（`:2028`）及五条分拆律（`:1857, :1873, :1891, :1899, :1925`）。 |
| 第 2 项（同级别规则规范塔若存在则唯一） | 主干已完整覆盖 | 属实 | `Chan/Proofs/CanonicalTowerBase.lean` 的 `sameCuts_of_localCanonical`（`:423`）、`sameCuts_of_localCanonicalDecomp`（`:429`）、`localCanonicalDecomp_eq_of_sameCuts`（`:529`）与 `CanonicalTowerHistory.lean:95` 的 `legacy_sameCuts_of_local` 均对任意 `BlockRule.{u}` 无前件成立；`CanonicalTowerExistence.lean:237-382` 进一步证出 `localCanonical_sameLevel_*_unique`、对象相等与闭环存在唯一性。 |
| 第 3a 项（不设上限规则除延伸界外的接口律） | 主干已完整覆盖 | 属实 | `Chan/Proofs/InterfaceLaws.lean:1842` 的 `nocap_interfaceLaws : InterfaceLaws noCapRule` 及五条拆条（`:1724, :1744, :1767, :1772, :1809`）完整覆盖 `noCapRule : BlockRule.{0}` 除 `CarryBoundedProp` 外的全部接口律（且 `CanonicalTowerBase.lean:681` 已证 `nocap_det`）。 |
| 第 5 项按名检索对象 `shortest4_all_three_distinct` | 不是第 5 项要的东西 | 属实 | `ChanTest/Fm2555StructureWitnesses.lean:437-455` 仅在单一规则 `ruleSeedReq` 的 4 段塔 `[5, 20, 12, 18, 5]` 上比较第 0 粗段的起笔（`.up`）、收笔（`.down`）、净价（`none`）三种方向读数，与三块规则分块分离无关。 |

另核第 7 项主干现状：票面第 7 项括号称 FM-21 已有 9 段与 27 段的见证，全仓检索 `formal_math/ChanTest/` 确认主干 `LevelTowerWitnesses.lean:287` 仅收了 9 段见证 `samelevel_unshifted_restart_changes_cuts`，确无 27 段移位见证，草稿在 `Fm23Witnesses.lean` 补齐 27 段见证属必要补充。

## 三、25 条陈述逐条核验表（`Fm23Stmts.lean`）

全文件在基线 `93e86d558563463f1765b880ae1eb91b454ee6b6` 上经 `lake env lean` 类型检查零错误（仅预期 25 条 `sorry` 警告，5 个辅助定义无 `sorry`，零禁用构造，见 `logs/typecheck_stmts.log`）。

| 编号 | 定理名 | 票面项 | 前提可满足与恰当性 | 读数缺省与空洞核查 | 独立穷举与实算结果 | 6 项平凡探针 | 判定 |
|---:|---|---|---|---|---|---|---|
| 1 | `sameLevel_zero_carryBounded3` | 1b | 无显式前提（任意 `sub`） | `k=0` 成核段 `ends` 非空，非空表空真 | Python 187,992 次（7 怪异 `sub`、含退化与越界）；Lean 1,555 例；反例 0 | 全 FAIL | 可冻结 |
| 2 | `sameLevel_carryBounded` | 1b | 可满足（`silentRule` 与 `sameLevelSearchLeadRule`）；`d≥1` 时 `h3` 与 `hsub` 均不可省；`d=0` 时 `hsub` 多余（已由第 1 条独立无前件覆盖） | `k=d` 处真检 3 段块，`k<d` 委托 `sub`，非空洞 | Python 288,000 次，反例 0；另在 Lean 证 `bound=2` 失败（`sameLevel_bound_lt3_fails`）及 Python 证省 `hsub` 失败 | 全 FAIL | 可冻结 |
| 3 | `sameLevel_succ_nocap_not_carryBounded` | 1b/3b | 无显式前提（任意 `d, bound`） | 否定 `CarryBoundedProp`，无空真风险 | `bound=0..15` 在 `d+1=1, 3` 均由 12+ 段构造族证伪，反例 0 | 全 FAIL | 可冻结 |
| 4 | `nocap_not_carryBounded` | 3b | 无显式前提（任意 `bound`） | 否定 `CarryBoundedProp`，无空真风险 | `bound=0..15` 全部由构造族打破 `CarryBounded`，反例 0 | 全 FAIL | 可冻结 |
| 5 | `nocap_not_blockLengthBounded` | 3b | 无显式前提（任意 `bound`） | 存在 `xs` 使布尔读数 `= false`，无空真风险 | `bound=0..15` 同一构造族均得 `BlockLengthBounded = false`，反例 0 | 全 FAIL | 可冻结 |
| 6 | `nocap_allExtendInitialCore_ends_nil` | 4 | 可满足（独立构造非等幅喇叭口 `flare5Base` 经 Lean 证 `prem_6_7_flare`） | 前提强约束 `xs.length ≥ 3` 且首三段成核，起点 0 不越界，非越界空表 | Python `len=3..6, V=0..2` 命中 8,128 例，多 `k`/多 `past` 反例 0 | 全 FAIL | 可冻结 |
| 7 | `nocap_allExtendInitialCore_unique_empty_tower` | 4 | 可满足（同上 `flare5Base`）；仅断现式局部规范塔，精确避开非零起点破核致旧式无塔陷阱 | 与同输入上默认九段升级对照，非退化空洞 | Python 8,128 例全部 `cuts = []`，反例 0；另 Lean 证 8 段 `subCore8Base` 满足前提但旧式无塔 | 全 FAIL | 可冻结 |
| 8 | `nocap_oscAltSeq_never_upgrades` | 4 | 无显式前提（任意 `n, dir`） | `n=0..4` 亦唯一空塔；`n≥9` 与九段升级形成鲜明对照，现式旧式皆空 | Python `n=0..30` 与 `n=81` 全部现式旧式唯一空塔，反例 0 | 全 FAIL | 可冻结 |
| 9 | `three_rules_no_separation_len_le_four` | 5 | 可满足（主干存在性保证三塔必存在，Lean `prem_9_10_11` 已证） | 紧下界：5 段 `sep5Base` 即分离，非空洞 | Python `len≤4, V=0..5`（204,205 例）+ Lean `V=0..2`（1,555 例）+ 严格纸面证明，反例 0 | 全 FAIL | 可冻结 |
| 10 | `three_rules_no_zigzag_separation_len_le_five` | 5 | 可满足（Lean `prem_9_10_11` 以 5 段 `break5Zig` 证） | 紧下界：6 段 `sep6Zig` 即分离，含退化平段仍成立 | Python `len≤5, V=0..len` 全序型完备（7,179 例）+ Lean `len=5, V=0..3`（707 例）+ 严格纸面证明，反例 0 | 全 FAIL | 可冻结 |
| 11 | `three_rules_no_all_nonempty_separation_len_le_six` | 5 | 可满足（Lean `prem_9_10_11` 以 5 段 `break5Alt` 证 `tN.val.cuts ≠ []`） | 紧下界：7 段 `sep7Base` 全非空分离，结论直接给 `tC=tN` 更强 | Python `Zigzag len=5..6` 全序型完备 78,707 例（非空 21,864）+ 一般 `AltSeq` 296,656 例（非空 29,803）+ Lean `Zigzag len=6` 2,037 例（非空 549）+ 严格纸面证明，反例 0 | 全 FAIL | 可冻结 |
| 12 | `sameLevel_zero_unseeded_head_local_empty` | 6a | 可满足（`bS` 及独立 `noSeed4Base`） | 长度 `< 3` 时 `window? = none` 亦自然成空塔，长度 `≥ 3` 如 `bS` 真验首三段不成核 | Python 命中 3,634 例（含空与单元素），反例 0 | 全 FAIL | 可冻结 |
| 13 | `sameLevel_zero_unseeded_head_with_later_seed_no_legacy` | 6a | 可满足（`bS, i=1`）；`hlater` 必不可少（Lean `missing_hlater_has_legacy_empty` 证省之有反例）；**`hi : i < base.items.length` 为多余前提**（Lean `hi_implied_by_hlater` 证可由 `hlater` 推出，不属封闭阻断） | `hlater` 要求 `isSome = true`，绝不因越界缺省成立 | Python 命中 1,548 例，反例 0 | 全 FAIL | 可冻结 |
| 14 | `nocap_rank_none_of_len_le_four` | 6b | 可满足（`bS`、`break4Base`、`gapBreak4Base`） | 越界返回 `none`，合法内点（如 4 段突破 `[0, 3)` 与 `[0, 4)`）亦因缺回试段返回 `none`，确与票面第 6 项后件一致 | Python 3,109 条段列全下标共 632,256 求值点，反例 0 | 全 FAIL | 可冻结 |
| 15 | `nocap_empty_canonical_of_len_le_four` | 6b | 可满足（同上） | 5 段加回试 `break5Base` 即闭块 `[[0, 4]]`，界 4 严格紧，现式旧式皆唯一空塔 | Python 1,597 条 `AltSeq` + Lean 1,555 例，反例 0 | 全 FAIL | 可冻结 |
| 16 | `nocap_depthShiftRank` | 7a | 无显式前提（任意 `k`） | `noCapRule.rank` 忽略深度，直接对接 `local_canonical_restart_cuts_iff` | Python 覆盖 `k=0..4, j=0..3` 多段列全下标，反例 0 | 全 FAIL | 可冻结 |
| 17 | `nocap_depthShiftAgreement` | 7a | 无显式前提（任意 `k`） | 同时覆盖 `rank` 与 `confirmed`，无空洞 | Python 同上，反例 0 | 全 FAIL | 可冻结 |
| 18 | `sameLevel_unshifted_not_depthShiftRank` | 7b | 可满足（`k=1`）；`0 < k` 必不可少（Lean `sameLevel_unshifted_k0_holds` 证 `k=0` 时为真）；对 `d=0`、`sub=silentRule` 及任意怪异 `sub`、任意宇宙 `u` 均成立 | 否定谓词，在 `j=d` 与 3 段成核输入上以 `some 0 ≠ none` 分离，非空洞 | Python `d=0..4, k=1..4` × 7 种 `sub` 全部分离，反例 0 | 全 FAIL | 可冻结 |
| 19 | `sameLevel_shifted_depthShiftRank_of_lt` | 7c | 可满足且严格弱于第 20 条（Lean `prem_19_strictly_weaker_than_20` 以 `d=2, k=1, sub=sameLevelRule 2 noCapRule, subRestart=noCapRule` 证） | 显式要求 `k ≤ d`，避免 `Nat` 减法截断空洞 | Python 覆盖 `k≤d` 与弱匹配分歧实例，反例 0 | 全 FAIL | 可冻结 |
| 20 | `sameLevel_shifted_depthShiftRank` | 7c | 可满足（`d=2, k=1, noCapRule` 与 `silentRule`）；`k ≤ d` 与 `hsub` 均不可省 | 显式要求 `k ≤ d`，无截断漏洞 | Python `d=0..4, k≤d` × 5 组匹配规则，反例 0 | 全 FAIL | 可冻结 |
| 21 | `sameLevel_shifted_depthShiftAgreement` | 7c | 可满足（Lean `prem_20_21_25` 证） | 显式要求 `k ≤ d`，同时保 `rank` 与 `confirmed` | Python 同上，反例 0 | 全 FAIL | 可冻结 |
| 22 | `sameLevel_shifted_to_zero_depthShiftAgreement` | 7c | 无显式前提（任意 `d, sub, subRestart`） | `k=d` 时 `d-d=0` 不调用 `subRestart`，任意失配委托亦成立 | Python `d=0..4` × 7×7=49 对任意 `sub/subRestart`，反例 0 | 全 FAIL | 可冻结 |
| 23 | `sameLevel_shifted_nocap_depthShiftRank` | 7c | 可满足（`d=2, k=1` 与 `d=0, k=0`） | 显式要求 `k ≤ d` | Python `d=0..4, k≤d`，反例 0 | 全 FAIL | 可冻结 |
| 24 | `sameLevel_shifted_carry_depthShiftRank` | 7c | 可满足（`d=2, k=1, CarryNineParams.default`） | 显式要求 `k ≤ d` | Python `d=0..4, k≤d`，反例 0 | 全 FAIL | 可冻结 |
| 25 | `sameLevel_past_target_depthShiftAgreement` | 7c | 可满足（`d=0, k=1`） | 精确处理 `d < k` 越界情形（匹配 `silentRule` 恒 `none/false`），无截断空洞 | Python `d=0..4, d<k≤5` × 7 种 `sub`，反例 0 | 全 FAIL | 可冻结 |

## 四、平凡战术探针总表（任务书第 8 项）

通过 `scripts/run_tactic_probes.py`（日志 `logs/tactic_probes.log`）对全部 25 条陈述依次单独尝试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`，并通过 `scripts/run_lean_verify.sh`（日志 `logs/run_lean_verify_all.log`）核验全部 6 种战术在当前环境均已加载且报真实战术失败（无 `unknown tactic` 或语法错误）。

- 汇总结果：25 × 6 = 150 格全部为 `FAIL`，**0 条陈述被任意单个平凡战术一步证完**。
- 原因核查：即使是定义直出型的 `nocap_depthShiftRank` 与 `nocap_depthShiftAgreement`，因 `DepthShiftRank`、`DepthShiftAgreement` 为 `def`（未标 `@[simp]` 且非 `abbrev`），单个 `rfl`、`simp`、`grind`、`aesop` 均不会自动展开定义并引入全称量词，全部 25 条均无空洞通过现象。

## 五、有界穷举域、界与实例数汇总

采用独立双轨交叉验证：
1. **Python 独立实现主干定义**（`scripts/exhaust_fm23.py`，日志 `logs/exhaust_fm23.log`），严格按主干 `Chan/Defs/Level/` 与 `Chan/Defs/Center/Center.lean` 逐行翻译，故意包含退化区间（`lo = hi`）、非共端与跳空、非交替段列、乱填 `entry`/`exit`/`source`、乱填 `past`、空输入、单元素输入、越界下标（`i, j > len`）与 7 种委托规则（含单段非法块 `badLen1`、`past` 依赖 `pastDep`、深度依赖 `depthMod2`）：
   - 延伸界（陈述 1 至 5）：基础样本 3,109 条段列；陈述 1 共 187,992 次求值、陈述 2 共 288,000 次求值、陈述 3 至 5 实测 `bound = 0..15`；总反例 0。
   - 永久震荡（陈述 6 至 8）：`len = 3..6, V = 0..2` 命中 `AllExtendInitialCore` 8,128 例；`oscAltSeq` 实测 `n = 0..30` 与 `n = 81` 共 32 档；总反例 0。
   - 三实例分块下界（陈述 9 至 11）：
     - 一般 `AltSeq` `len ≤ 4`（`V = 0..5`，21 种闭区间含退化段）：全穷举 204,205 例，反例 0。
     - 共端 `Zigzag` `len ≤ 5`（`V = 0..len`，含退化平段，由三规则的序嵌入不变与镜像对称知该域对任意 `LinearOrder A` 100% 序型完备）：全穷举 7,179 例，反例 0。
     - 全非空 `len ≤ 6`：共端 `Zigzag` `len = 5..6`（`V = 0..len`，含退化平段，100% 序型完备）全穷举 78,707 例（其中 `noCapRule` 非空 21,864 例），反例 0；一般非共端 `AltSeq` 覆盖 `len = 5, V = 0..3` 全穷举 100,000 例 + `len = 6, V = 0..2` 全穷举 46,656 例 + `len = 6, V = 0..11` 随机采样 150,000 例 = 296,656 例（其中 `noCapRule` 非空 29,803 例），反例 0；另补全跨任意线性序 `A` 的分情况纸面证明（`len ≤ 6` 时 `hasExpansionAfter` 与 `earlyTimingPullback` 均需 `≥ 7` 段而恒假，`noCapRule` 仅能走第三类事件闭合唯一块尾 `seed + extRun`，与默认九段 `.coreBroken` 完全重合，且剩余长度 `≤ 3` 均不再成第二块）。
   - 第 6 项两条负面结果（陈述 12 至 15）：首三段不成核命中 3,634 例（含后续成核 1,548 例）；`len ≤ 4` 的 `noCapRule.rank` 共 632,256 求值点、1,597 条 `AltSeq` 塔检查；总反例 0。
   - 第 7 项塔的移位（陈述 16 至 25）：覆盖 `d = 0..4`、`k = 0..5`（`k = 0`、`0 < k < d`、`k = d`、`d < k`）、7 种委托规则与多组边界下标；总反例 0。
2. **Lean 4.36.0 原生真实定义交叉验证**（`scripts/lean_cex_verify.lean`、`scripts/check_premises_indep.lean`，日志 `logs/lean_cex_verify.log`、`logs/check_premises_indep.log`）：
   - 一般 `AltSeq` `len ≤ 4, V = 0..2`（含退化段、非共端、乱填 `entry`/`exit`/`source`、`past = [99, 1]`、越界 `i`）：1,555 例，三规则分离反例 0、`noCapRule` 非空反例 0、`CarryBounded 3` 反例 0。
   - 共端 `Zigzag` `len = 5, V = 0..3`（含退化平段）：707 例，三规则分离反例 0、非空分歧反例 0。
   - 共端 `Zigzag` `len = 6, V = 0..3`（含退化平段）：2,037 例（`tN` 非空 549 例），`tC ≠ tN` 反例 0。
   - 独立内核定理证明了全部带前提陈述的前提可满足性、陈述 13 中 `hi` 多余而 `hlater` 不可省、陈述 19 严格弱于陈述 20、`AllExtendInitialCore` 非零起点破核致旧式无塔以及带前导段永久震荡例。

## 六、见证文件核验表（`Fm23Witnesses.lean`，11 条，任务书第 9 项）

在基线 `93e86d558563463f1765b880ae1eb91b454ee6b6` 上重跑 `lake env lean`（`logs/typecheck_witnesses.log`）与 `#print axioms`（`logs/witness_axioms.log`）：零错误、零警告、零 `sorry`、零禁用构造，全部 11 条见证的公理依赖均为 `[propext, Quot.sound]`（无 `sorryAx`，无 `Lean.ofReduceBool` 或 `Lean.trustCompiler`）。

| 序号 | 见证定理名 | 内核重跑与公理 | 陈述与名字/文档串核对 | 手给输入标注核对 |
|---:|---|---|---|---|
| 1 | `nocap_violates_carryBounded_9_and_10` | 通过，`[propext, Quot.sound]` | 陈述完整核验长度 12、`ends = [(11, 0)]`、`extRun = 11` 及打破界 9/10 与块长界 10，与文档串一致；同文件另证 `nocapBreak12Zig : Zigzag Nat` | 未显式写明「手给」 |
| 2 | `osc9_nocap_empty_vs_carry_upgrade` | 通过，`[propext, Quot.sound]` | 9 项合取与文档串逐一对应，未超陈述范围 | 未显式写明「手给」 |
| 3 | `sep5_general_altseq_minimal` | 通过，`[propext, Quot.sound]` | 证三塔切点为 `[[0, 4]]`、`[]`、`[[0, 3]]`；文档串括注明写最小性由配对下界定理给出，未虚夸 | 未显式写明「手给」 |
| 4 | `sep6_zigzag_minimal` | 通过，`[propext, Quot.sound]` | 证三塔切点为 `[[0, 3]]`、`[]`、`[[0, 3, 6]]`；同文件另证 `sep6Zig : Zigzag Nat`；括注明写配对下界 | 未显式写明「手给」 |
| 5 | `sep7_all_nonempty_minimal` | 通过，`[propext, Quot.sound]` | 完整核验三规则首块尾（7、4、3）、占优性与三座非空局部规范塔切点；同文件另证 `sep7Zig : Zigzag Nat` | 未显式写明「手给」 |
| 6 | `sameLevel0_unseeded_head_legacy_vs_local` | 通过，`[propext, Quot.sound]` | 完整核验 `bS` 长度、首段不成核、第 1 至 3 段成核及空塔在现式真、旧式假；括注指明唯一性与无旧塔对应主干 | 已写明「使用主干 4 段共端折线 `bS`」 |
| 7 | `nocap_four_seg_continuous_breakout_no_block` | 通过，`[propext, Quot.sound]` | 完整核验 4 段不闭块与现式旧式空塔、同级别切 `[(3, 0)]`，以及加第 5 段回试后闭块 `[[0, 4]]` | 未显式写明「手给」 |
| 8 | `nocap_four_seg_gap_breakout_no_block` | 通过，`[propext, Quot.sound]` | 完整核验 4 段跳空上默认九段切 `[(3, 0)]` 而 `noCapRule` 不闭块且现式旧式空塔 | 未显式写明「手给」 |
| 9 | `sameLevel1_carry_27_unshifted_vs_shifted` | 通过，`[propext, Quot.sound]` | 核验沿 `[0, 9, 18, 27]` 上升至第 1 层 3 段后的 `ends` 分歧（深度 1 给 `[(3, 0)]`、不平移深度 0 给 `[]`、平移深度 0 给 `[(3, 0)]`）。文档串括号提到「丢失顶层块 `[0, 27]`」，但陈述未显式核验 `[0, 9, 18, 27]` 为第 0 层规范切点行（已独立在 `lean_cex_verify.lean` 证 `DeterministicBlocks rSL1C 0 osc27Base.items [0, 9, 18, 27] = true`） | 未显式写明「手给」 |
| 10 | `sameLevel_shift_requires_subrule_match` | 通过，`[propext, Quot.sound]` | 完整核验 `d = 2, k = 1` 嵌套规则单移外层失配、内外同移匹配，与文档串一致 | 未显式写明「手给」 |
| 11 | `sameLevel_shift_past_target_truncation_counterexample` | 通过，`[propext, Quot.sound]` | 完整核验 `d = 0, k = 1` 时 `0 - 1 = 0` 截断失配及 `silentRule` 匹配单点读数（文档串括注「恒返回 `none`」指向定义本身，与一般定理 25 呼应） | 未显式写明「手给」 |

## 七、阻断与替换签名

无阻断项（0 条须改，0 条须删），故未修改 `Fm23Stmts.lean` 与 `Fm23Witnesses.lean`，不生成修订版文件。

## 八、建议追加的签名

无（0 条建议追加）。第 1 项核对确认主干已有各行全部属实，无「缺陈述」需补签。

## 九、观察

1. **第 4 项「永久震荡」陈述形状的合理性与边界**：`AllExtendInitialCore` 是面向任意线性序 `P` 与任意长度段列的一般结构谓词，覆盖等幅震荡、喇叭口扩张震荡（如独立构造的 `flare5Base`）及单点触核震荡，并非窄到只剩一族手构输入；在 `noCapRule` 下连深度 0 都不闭块（唯一局部规范塔为空塔），配 `oscAltSeq n` 与默认九段 `n = 9` 升级、`n = 81` 两层塔对照，是现行有限序列声明下对票面第 4 项的合理读法。需要注意两处精确边界：一是 `AllExtendInitialCore` 仅覆盖首三段即成核（`seed = 0`）的无前导段情形，带前导段后才开始永久震荡的输入（如独立验证的 10 段 `leadOsc10Base`，`seed = 1`）不在其内，但 `noCapRule` 同样得唯一空塔；二是 `AllExtendInitialCore` 确实不能推出旧全起点规范塔（独立证得 8 段 `subCore8Base` 在非零起点 `i = 3` 出现更窄子核并破核，现式空塔为真、旧式空塔为假），草稿第 7 条仅断现式、第 8 条才在全段同区间 `oscAltSeq` 上并断旧式，边界把控准确。
2. **陈述 13 存在可省略的多余前提**：`sameLevel_zero_unseeded_head_with_later_seed_no_legacy` 中的 `{i : Nat} (hi : i < base.items.length)` 可直接由 `hlater : (Center.window? base.items i (i + 3)).isSome = true` 推出（已在 `scripts/lean_cex_verify.lean` 证 `hi_implied_by_hlater`）。因不触犯封闭阻断清单，不判为须改；而 `hlater` 本身严格不可省（已证 `missing_hlater_has_legacy_empty` 给出反例）。
3. **辅助定义 `oscZigzag` 未被定理引用**：`Fm23Stmts.lean:64` 定义了 `oscZigzag (n : Nat) : Zigzag Nat`（无 `sorry`），说明 `oscAltSeq n` 具备共端性，但该文件 25 条定理均未引用 `oscZigzag`。不影响类型检查与正确性。
4. **见证文档串的显式度与表述边界**：`Fm23Witnesses.lean` 全部 11 条见证内核校验干净，但有两处非阻断的文档打磨点建议入库时顺手收紧：其一，除第 6 条（用主干 `bS`）外，其余 10 条使用新构具体输入的见证文档串均未显式标注「手给」（对照主干 `LevelTowerWitnesses.lean` 均写明「在手给 N 段……」）；其二，见证 9（`sameLevel1_carry_27_unshifted_vs_shifted`）文档串提到「丢失顶层块 `[0, 27]`」，而陈述体仅检第 1 层 `ends` 分歧，未显式检第 0 层 `DeterministicBlocks rSL1Carry 0 osc27Base.items [0, 9, 18, 27] = true`（已独立核实该事实为真）。
5. **陈述 19 的弱前提非冗余性与陈述 23、24 的对称性**：已独立在 Lean 中证得 `prem_19_strictly_weaker_than_20`，确认第 19 条仅限 `j < d - k` 的弱前提严格弱于第 20 条的 `DepthShiftRank`；第 23、24 条仅特化 `DepthShiftRank` 而未另写 `DepthShiftAgreement`，与票面第 7 项点名 `DepthShiftRank` 对齐，不构成缺漏。

## 十、留存脚本与日志清单

均位于 `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-cex-fm23/`：

- `inputs/`：`CEX-FM-23.md`、`Fm23Stmts.lean`、`Fm23Witnesses.lean`、`DRAFT_REPORT.md`、`issue_2668.json`
- `scripts/`：
  - `fetch_inputs.sh`（拉取输入并核验 SHA-256）
  - `setup_orb.sh`（OrbStack 无 blob 稀疏克隆与只读 bind 挂载金源）
  - `build_base.sh`（编译 `Chan.Proofs.LevelTowerBasics`）
  - `check_drafts.sh`（草稿类型检查、禁用构造扫描、见证 `#print axioms` 与主干签名核查）
  - `run_tactic_probes.py`（25 条陈述 × 6 项平凡战术探针）
  - `exhaust_fm23.py`（Python 独立全量有界穷举脚本）
  - `lean_cex_verify.lean` 与 `run_lean_verify.sh`（Lean 原生小模型穷举、边界定理与探针可用性复核）
  - `check_premises_indep.lean` 与 `run_premises_indep.sh`（全量带前提陈述的独立无 `sorry` 前提可满足性验证）
- `logs/`：`df_host.txt`、`df_orb.txt`、`setup_orb.log`、`build_base.log`、`typecheck_stmts.log`、`typecheck_witnesses.log`、`trunk_signatures.log`、`witness_axioms.log`、`check_drafts_all.log`、`tactic_probes.log`、`exhaust_fm23.log`、`lean_cex_verify.log`、`run_lean_verify_all.log`、`check_premises_indep.log`、`run_premises_indep_all.log`
