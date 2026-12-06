VERDICT: PASS

# 票 #2487 结论草稿第二版闭合核对报告

核对人：`gemini-4-neon`（非结论草稿作者）
核对对象：`/Volumes/AgentStorage/fm/tmp/fm-pre-2487-check/RULING-V2.md`
参照基线：第一轮核对报告 `CHECK.md`（镜像提交 `4f95b954303e1c086978b037b70fe56d0388e357`）、独审 `pre-research/fm-pre-2487-audit/`（镜像提交 `221c85320a21e611a3d3254a8513c50537963dc1`）、研究 `pre-research/fm-pre-2487-leading/`（镜像提交 `124526e0f9aed3c00ee22780882218117dd0e990`）、研究基线主干 `76b852ba9d1aff378247fbde25e6d690de0356e9`、落地试编主干 `dd54bef2deb01520609515d5bbfe3bcec53b15b4`。

## 一、第二版全文存盘与校验

- 存盘路径：`/Volumes/AgentStorage/fm/tmp/fm-pre-2487-check/RULING-V2.md`（末尾恰好一个换行）。
- 实测字节数：`13792` 字节（与主控本机 `13792` 字节完全一致）。
- 实测 SHA-256：`8da4f079ef79915db062a6e66e84f4e1a348c2599a4fad12efc159f830b07d86`（与主控给出的校验和逐位一致）。
- 结论：本次核对文本与主控拟贴票文本完全同一。

## 二、第一轮 12 处替换落地核对与 G7 九段见证独立重算

对第一轮 `CHECK.md` 中全部 12 处替换文字在 `RULING-V2.md` 中做逐字比对，结果如下：

| 编号 | 条目 | 落地情况 | 说明 |
|---|---|---|---|
| 1 | G1 | 已逐字落地 | 明确区分目标深度 0 规则、全层对照规则与非现行 `LevelTower` 后缀关系 D。 |
| 2 | G2 | 已逐字落地 | 区分带目标深度规则（`d > 0` 的充分前提）与全层规则（无条件成立），非空充要条件对象范围准确。 |
| 3 | G6 | 已逐字落地 | 精确区分 `017:52`、`017:58`、`017:38` 的约束对象与本包建模约定，并明注避开 `025:40` 行末括号编注。 |
| 4 | G7 | 前半段逐字落地，末句由主控收紧改写 | 见下方独立重算与真假判定：改后更准确，为真。 |
| 5 | G9 | 已逐字落地 | 准确区分 `LevelTower.anchored`、`DeterministicBlocks` 直接拒绝与 `IsLocalCanonical` 塔顶条款导致空塔并存破坏唯一性的机制。 |
| 6 | G10 | 已逐字落地 | 补足「吸收奇数长前导且该块为非末块」前提，并补足 `cleanSplitRule` 的 `fresh` 状态限定。 |
| 7 | 裁定 2 | 已逐字落地 | 将 `017:52` 含枢要求与 `017:58` 三段下界拆开表述，第二条补注窗内无第二个本级中枢可走 `020:44`。 |
| 8 | 裁定 3 | 已逐字落地 | 补明 B 族内选取 B1 入库的结构与工程理由，并明示 A 与 B 并列保留、不替原文择一。 |
| 9 | 裁定 4 | 已逐字落地 | 精确化 D 的原坐标系表述与外置适配器 `DRows`，并如实对齐 #2493 结论第 5 条既有未决问题。 |
| 10 | 裁定 5 | 已逐字落地 | 第一轮唯一 `BLOCK` 项（事实归属错误）已彻底修正，研究报告 5 项纠偏（带准确行号）与票 #2487 票面 `EntryPolicy` 归属分开写清。 |
| 11 | 落地 1 | 已逐字落地 | 补齐复用 `CarryNine.firstSeedFrom`、`formal_math/statement-lock.json`、`formal_math/formalization.yaml`、`formal_math/HISTORY.md` 与按 #2528 先例刷新 `.github/devskim-reviewed-1488.json` 摘要绑定。 |
| 12 | 生产侧出入 2 | 已逐字落地 | 补齐 `center.rs` 两函数行号与 #321 裁定检查代码，写清 #2476 在 `zhongshu.md` §1.3、§4.7 层面已登记。 |

### G7 末句改写与九段见证独立重算

- 第二版原文：`段数超过 5 时两者可以分歧（独审见证：九段 0,1 交替点列上，carryNineRule 这两格都得 [[0,9]]，A0、B1 得 [[0,3,6,9]]）。`
- 独立重算（直接依据研究基线 `76b852ba9d` 上 `CarryNine.lean` 与 `SameLevel.lean` 定义用独立 Python 脚本计算，同时对照 `Audit2487/Witnesses.lean:89-93`）：
  - 输入为 10 点 9 段 `0,1` 交替点列 `[0,1,0,1,0,1,0,1,0,1]`，每段区间均为 `[0,1]`，方向上下交替。
  - 固定 `timing = .seeded`、`restart = .afterNine`、`entry = .mayIncludeFirst`：
    - `searchLead = false` 与 `searchLead = true` 在 `i = 0` 处均得 `seed = 0`。
    - 候选块尾有 `j = 3`（`carryClass = some 0`，`carryScore = some 0`）与 `j = 9`（九段均与核 `[0,1]` 相交，三凸包 `[0,1]` 有公共交，`nineAt = true`，`carryClass = some 1`，且无更早的升级候选，故 `carryScore = some 2`）。
    - 最大优先分在 `j = 9`，故底行切 `[0, 9]`；升层后仅 1 段（不足 3 段），上层停止。两格规范塔切点表均为 `[[0, 9]]`。
  - 目标深度 0 的 `A0`（`sameLevelRule 0 sub`）与 `B1`（`ruleB1 0 sub`）：在 `k = 0` 依次切 `[0, 3]`、`[3, 6]`、`[6, 9]`，底行切 `[0, 3, 6, 9]`；在 `k = 1 > 0` 不再出块，规范塔切点表均为 `[[0, 3, 6, 9]]`。
  - 另独立重算 6 段 `0,1` 交替点列 `[0,1,0,1,0,1,0]`：无脱核离开（不触发途径二 `earlyTimingPullback`）且不足 9 段（不触发九段封顶），底行均切 `[0, 3, 6]`，升层后仅 2 段均停层，`carryNineRule` 两格与目标深度 0 的 A0、B1 同得 `[[0, 3, 6]]`，确实不分歧。
- 判定：主控将第一轮的全称表述「会分歧」收紧为「可以分歧」并附九段见证，消除了缺乏定理支持的全称断言，改后句子完全为真。

## 三、第一轮判「为真」条目逐条复查

逐条对照 `RULING-V2.md` 与第一轮核对要点，以下 8 项在第二版中文字与前提保持不变且仍然全部为真：

1. **G3（为真）**：目标深度 0 与同一基底、方向策略前提完整；`t` 定义、`a0_eq_b1_zero_iff` 充要式、段数不超过 3 一致与 4 段票例见证、B1 与 B2 任意交替段列一致（合法分解范围不同）、B1 与 B3 共端交替折线一致及一般交替段列段数不超过 4 一致与 5 段分歧见证全部为真。
2. **G4（为真）**：`zigzag_seed_or_next_seed`、`zigzag_firstSeedFrom_le_succ`、去共端与去交替内核反例、一般上层段列不在定理范围内及独审 B4 升层上层首核下标为 2 的内核见证均准确，未将任意长文字构造写成定理。
3. **G5（为真）**：`skip_nonseeded_lead_incompatible_with_LawSeeded`、C1a/C1b/C1c 违反 `LawSeeded` 与 `MinThree` 反例、C1c 违反确认后延拓稳定反例、`Audit2487.cAllNonemptyInput` 均与 Lean 证明陈述一致。
4. **G8（为真）**：`1,0,3,2,3,0,5,4,5` 上 `C1aAll`、`C1bAll` 规范塔 `[[0,1,4,5,8],[0,5]]`，上层首窗为「前导、中枢块、前导」，三凸包有公共交 `[0,1]`，其中两项为本级无中枢残段，全部为真。
5. **裁定 1（为真）**：限定「所核原文」不能在 A、B、带类型的 C、D 中唯一择一，与 G6 严格对应。
6. **落地 2（为真）**：`proof` 所需移入的定理与见证清单与 K4 试编通过的模块内容一致。
7. **落地 3（为真）**：不改 `sameLevelRule`、`carryNineRule`、`noCapRule`、`cleanSplitRule` 与 `LevelTower`，经 K4 试编证实可行。
8. **生产侧出入 1（为真）**：`.chanlun/definitions/fenjie.md:41` 所记行号与研究基线 `76b852ba9d` 上 `recursive_tower.rs` 实际位置（入口 `:517`，循环 `:536` 至 `:607`）不符，核实属实。

## 四、标题行、「证据」行与新增第五节「落地试编」核对

### 1. 标题行与「证据」行

- 标题行：`## 结论草稿第二版（主控 Claude Fable 5.2 起草；已按第一轮核对给出的替换文字修订）` 属实（第一轮 12 处均已修订，其中 G7 末句主控进一步收紧为更严谨的「可以分歧」并附独审九段见证）。
- 「证据」行逐项在主仓库与镜像仓库 `/Volumes/AgentStorage/fm/tmp/pre-research-mirror-git` 中实查：
  - 研究 `pre-research/fm-pre-2487-leading/`：镜像提交 `124526e0f9`（完整 `124526e0f9aed3c00ee22780882218117dd0e990`）存在对应 `REPORT.md`，执行人 `gemini-4-neon`，属实。
  - 独审 `pre-research/fm-pre-2487-audit/`：镜像提交 `221c85320a`（完整 `221c85320a21e611a3d3254a8513c50537963dc1`）存在对应 `AUDIT.md` 及补证 `Audit2487`，独审人 `gpt-6.2-astra`，属实。
  - 第一轮核对 `pre-research/fm-pre-2487-check/`：镜像提交 `4f95b95430`（完整 `4f95b954303e1c086978b037b70fe56d0388e357`）存在对应 `CHECK.md`，核对人 `gemini-4-neon`，属实。
  - 研究基线主干 `76b852ba9d`（完整 `76b852ba9d1aff378247fbde25e6d690de0356e9`）存在且为 `#2529` 提交，属实。
  - 记号 `K(i)`、`S(i)`、`n`、`d` 与正文各节用法一致，属实。

### 2. 第五节「落地试编」逐句核对（对照 `CHECK.md` K4 与实跑日志 `k4_fm_audit_green.log`）

1. 节标题「第一轮核对人在主干 `dd54bef2de` 副本上的实测，供落地票使用」：主干 `dd54bef2deb01520609515d5bbfe3bcec53b15b4` 核实一致。
2. 第一条：新增三个模块名 `Chan/Defs/Level/SameLevelSearchLead.lean`（规则 `sameLevelSearchLeadRule`）、`Chan/Proofs/SameLevelSearchLead.lean`、`ChanTest/SameLevelSearchLeadWitnesses.lean`，零告警编过、不改主干既有文件、不导入 `ChanExplore` 或研究命名空间，以及 `fm_audit` 的 `headers`、`shape-plan`、`shape`、`env` 四步均绿，与 `k4_build_trial11.log`、`k4_fm_audit_green.log` 及 `CHECK.md` 完全一致。
3. 第二条：语句锁差分「既有 3560 键不变，新增 `Chan.Defs.Level.sameLevelSearchLeadRule` 与 `Chan.Defs.Level.sameLevelSearchLeadRule.match_1` 两键，删改为 0」，与 `k4_fm_audit_green.log`（`orig=3560 actual=3562 unchanged=3560 added=2 changed=0 removed=0`）完全一致。
4. 第三条：聚合入口 `Chan.lean`、`lakefile.toml`、`ChanTest/Probe.lean` 都不需要改，与 `CHECK.md` K4.3 核查结果一致。
5. 第四条：「这是 macOS 上的试编与审计程序实跑，不等于 Linux 七步门禁通过；七步由落地 PR 各自跑」，客观如实，未将本地试编夸大为 CI 全门禁通过。

## 五、全文通读真假审查

通读 `RULING-V2.md` 全文并逐处核查强量词与边界条件：
- 不存在不为真的句子。
- 不存在把充分条件写成必要条件的句子（G2 明确写「存在唯一的充分前提」，G10 明确写「充分条件，要求有首行并成功升层」，G3 与 G9 的充要表述均对应已证 `↔` 定理）。
- 不存在把本包约定写成原文要求的句子（G6 明确把「有评分塔块对应完成走势类型」标为本包建模约定，裁定 2 明确把确认后延拓稳定标为本包接口要求）。
- 不存在把见证写成定律的句子（G4 的上层首核下标 2、G7 的九段分歧、G8 的九点无类型升层、G10 的 7 段与 10 段均明确标为见证，G7 的规范塔同切点亦明确标为独审报告 R8 文字推论、未单立 Lean 定理）。
- 另复核主干 `Rule.lean:26-31`，`CoarseDirPolicy` 仅有单一构造子 `firstSegment`（恒取块首段方向），故 G10 中「交替底列上，当吸收的前导为奇数长且该块为非末块时，会产生偶数长的非末块，使上一层相邻两段起笔同向」在现行接口下不缺方向策略限定，成立。

结论：无需修改，准予放行（`VERDICT: PASS`）。
