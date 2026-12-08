# #2634 第三段乙（证明阶梯第一级）：自动出题候选证明与入库报告

将第三段甲自动出题并约简得到的 87 条共端折线候选规律做平移去重，得到 68 条独立候选，全部完成 Lean 4 形式化证明并以研究库格式入库。0 条被否证，0 条未证出。

## 交付与环境基线

* 仓库：`Newchanlun/NewChanlun`
* 分支：`lab/mined-2634-b1`（已推送至 `origin`，未开 PR，未改动任何 issue 或 PR）
* 基线 SHA：`113bd30e96032e0ad3807e6ccd12e4f3c018a13a`（当前 `origin/main` 头）
* 最终头 SHA：`ecb68b5045ce0136286518abc1fd635f9acdcb38`
* 输入来源：`wip/fm-pre-research-mirror` 提交 `4bba9025dc0dc0579474cc66f1476fb65f4af1e2` 的 `pre-research/fm-pre-2634-mine-s3a-r2/`
* 入库模块（5 个主题文件，位于 `formal_lab/ChanLab/Proved/Mined2634/`）：
  * `Seeding.lean`：8 条候选 + 5 条共享基础辅助引理
  * `LeavingAndGap.lean`：17 条候选
  * `Extension.lean`：11 条候选
  * `Containment.lean`：11 条候选
  * `AdjacentCenters.lean`：21 条候选
* 辅助引理（5 条，均位于 `Seeding.lean`）：`zigzag_adj`、`zigzag_window3_props`、`zigzag_canSeed_iff_overlaps`、`extRun_ge_iff`、`zigzag_not_separated`。
* 台账条目总数：原有 69 行逐字节保留，新增 73 行（68 条候选 + 5 条辅助引理），合计 142 条。

### 开工磁盘余量（`df -h`）

* Mac 系统数据卷 `/System/Volumes/Data`：总量 926Gi，已用 836Gi，可用 46Gi（95%）
* Mac 外置卷 `/Volumes/AgentStorage`：总量 931Gi，已用 905Gi，可用 26Gi（98%）
* OrbStack Linux 原生卷 `/`（`/var/tmp` 所在）：总量 115G，已用 72G，可用 44G（63%）
* 金源缓存 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`：7.3G，已完整复制到 Orb 原生目录 `/var/tmp/fm-pre-2634-prove-b1/packages` 作独占副本，未修改金源，未重编 Mathlib。

## 各状态条数汇总

| 指标 | 条数 |
| :--- | ---: |
| 原候选总数（`Candidates.lean`） | 87 |
| 平移副本去重条数 | 19 |
| 去重后独立候选数 | 68 |
| 已证 | 68 |
| 已否证 | 0 |
| 未证出 | 0 |
| 其中主干已有（含 1 条 `exact?` 直接命中与 4 条主干等价包装） | 5 |
| 共享辅助引理 | 5 |
| `lab.py admit` 核验台账总条目数 | 142 |

## 平移去重清单（87 减 19 得 68）

严格按整体平移定义去重：若候选 B 的所有原子偏移及窗口长界均等于候选 A 整体加正整数偏移 `k`，则 B 是 A 取 `i + k` 的实例，仅保留偏移最小的 A，B 记为其实例不入库。全部 19 条平移副本分属 7 组：

| 保留基准候选名 | 逻辑形式 | 省略的平移副本（及偏移量） |
| :--- | :--- | :--- |
| `sm_iff_pSeed_p0_to_pWindow3_p0` | `Seed+0 ↔ Window3+0` | `sm_iff_pSeed_p1_to_pWindow3_p1` (+1)，`sm_iff_pSeed_p2_to_pWindow3_p2` (+2)，`sm_iff_pSeed_p3_to_pWindow3_p3` (+3) |
| `sm_iff_pSeed_p0_to_pTriple_p0` | `Seed+0 ↔ Triple+0` | `sm_iff_pSeed_p1_to_pTriple_p1` (+1)，`sm_iff_pSeed_p2_to_pTriple_p2` (+2)，`sm_iff_pSeed_p3_to_pTriple_p3` (+3) |
| `sm_iff_pSeed_p0_to_pEndOverlap_p0` | `Seed+0 ↔ EndOverlap+0` | `sm_iff_pSeed_p1_to_pEndOverlap_p1` (+1)，`sm_iff_pSeed_p2_to_pEndOverlap_p2` (+2)，`sm_iff_pSeed_p3_to_pEndOverlap_p3` (+3) |
| `sm_iff_pSeed_p0_to_pExtRunGe3_p0` | `Seed+0 ↔ ExtRunGe3+0` | `sm_iff_pSeed_p1_to_pExtRunGe3_p1` (+1)，`sm_iff_pSeed_p2_to_pExtRunGe3_p2` (+2)，`sm_iff_pSeed_p3_to_pExtRunGe3_p3` (+3) |
| `sm_iff_pExtendsWith_p0_to_pExtRunGe4_p0` | `ExtendsWith+0 ↔ ExtRunGe4+0` | `sm_iff_pExtendsWith_p1_to_pExtRunGe4_p1` (+1)，`sm_iff_pExtendsWith_p2_to_pExtRunGe4_p2` (+2)，`sm_iff_pExtendsWith_p3_to_pExtRunGe4_p3` (+3) |
| `sm_iff_pLeavesDown_p0_to_pGapDown2_p1` | `LeavesDown+0 ↔ GapDown2+1` | `sm_iff_pLeavesDown_p1_to_pGapDown2_p2` (+1)，`sm_iff_pLeavesDown_p2_to_pGapDown2_p3` (+2) |
| `sm_iff_pLeavesUp_p0_to_pGapUp2_p1` | `LeavesUp+0 ↔ GapUp2+1` | `sm_iff_pLeavesUp_p1_to_pGapUp2_p2` (+1)，`sm_iff_pLeavesUp_p2_to_pGapUp2_p3` (+2) |

注：全部 51 条单前件与双前件蕴含以及 10 条其余等价式的最小偏移均为 0，没有整体平移副本。其中 6 条 `!SeparatedDown+0 ↔ !GapDown1+{1,2,3}` 与 `!SeparatedDown+0 ↔ !GapUp1+{1,2,3}` 左侧固定在偏移 `+0`，不是 `+0` 条目取 `i + k` 的平移实例，因此全部保留并逐条证明入库。

## 逐条结果表（去重后 68 条）

| 序号 | 候选名 | 逻辑形式 | 入库文件 | 状态 | 主干是否已有及定理名 | 证明行数 | 轮次 |
| ---: | :--- | :--- | :--- | :--- | :--- | ---: | ---: |
| 1 | `sm_iff_pSeed_p0_to_pWindow3_p0` | `Seed+0 ↔ Window3+0` | `Seeding.lean` | 已证 | 是（exact? 直接命中：`Chan.Proofs.CenterBasics.canSeedCenter_iff_window3`） | 3 | 第 1 轮 |
| 2 | `sm_iff_pSeed_p0_to_pTriple_p0` | `Seed+0 ↔ Triple+0` | `Seeding.lean` | 已证 | 否 | 18 | 第 1 轮 |
| 3 | `sm_iff_pSeed_p0_to_pEndOverlap_p0` | `Seed+0 ↔ EndOverlap+0` | `Seeding.lean` | 已证 | 是（包装形态：`Chan.Proofs.AltBasics.zigzag_triple_overlaps_iff`） | 7 | 第 1 轮 |
| 4 | `sm_iff_pSeed_p0_to_pExtRunGe3_p0` | `Seed+0 ↔ ExtRunGe3+0` | `Seeding.lean` | 已证 | 否 | 7 | 第 1 轮 |
| 5 | `sm_iff_pExtendsWith_p0_to_pExtRunGe4_p0` | `ExtendsWith+0 ↔ ExtRunGe4+0` | `Extension.lean` | 已证 | 否 | 19 | 第 1 轮 |
| 6 | `sm_iff_pCoresOverlap_p0_to_pExtRunGe6_p0` | `CoresOverlap+0 ↔ ExtRunGe6+0` | `Extension.lean` | 已证 | 否 | 63 | 第 1 轮 |
| 7 | `sm_iff_pLeavesDown_p0_to_pGapDown2_p1` | `LeavesDown+0 ↔ GapDown2+1` | `LeavingAndGap.lean` | 已证 | 否 | 67 | 第 1 轮 |
| 8 | `sm_iff_pLeavesUp_p0_to_pGapUp2_p1` | `LeavesUp+0 ↔ GapUp2+1` | `LeavingAndGap.lean` | 已证 | 否 | 67 | 第 1 轮 |
| 9 | `sm_iff_nSeparatedDown_p0_to_nSeparatedUp_p0` | `!SeparatedDown+0 ↔ !SeparatedUp+0` | `LeavingAndGap.lean` | 已证 | 否 | 6 | 第 1 轮 |
| 10 | `sm_iff_nSeparatedDown_p0_to_nGapDown1_p0` | `!SeparatedDown+0 ↔ !GapDown1+0` | `LeavingAndGap.lean` | 已证 | 否 | 10 | 第 1 轮 |
| 11 | `sm_iff_nSeparatedDown_p0_to_nGapUp1_p0` | `!SeparatedDown+0 ↔ !GapUp1+0` | `LeavingAndGap.lean` | 已证 | 否 | 10 | 第 1 轮 |
| 12 | `sm_iff_nSeparatedDown_p0_to_nGapDown1_p1` | `!SeparatedDown+0 ↔ !GapDown1+1` | `LeavingAndGap.lean` | 已证 | 否 | 10 | 第 1 轮 |
| 13 | `sm_iff_nSeparatedDown_p0_to_nGapUp1_p1` | `!SeparatedDown+0 ↔ !GapUp1+1` | `LeavingAndGap.lean` | 已证 | 否 | 10 | 第 1 轮 |
| 14 | `sm_iff_nSeparatedDown_p0_to_nGapDown1_p2` | `!SeparatedDown+0 ↔ !GapDown1+2` | `LeavingAndGap.lean` | 已证 | 否 | 10 | 第 1 轮 |
| 15 | `sm_iff_nSeparatedDown_p0_to_nGapUp1_p2` | `!SeparatedDown+0 ↔ !GapUp1+2` | `LeavingAndGap.lean` | 已证 | 否 | 10 | 第 1 轮 |
| 16 | `sm_iff_nSeparatedDown_p0_to_nGapDown1_p3` | `!SeparatedDown+0 ↔ !GapDown1+3` | `LeavingAndGap.lean` | 已证 | 否 | 10 | 第 1 轮 |
| 17 | `sm_iff_nSeparatedDown_p0_to_nGapUp1_p3` | `!SeparatedDown+0 ↔ !GapUp1+3` | `LeavingAndGap.lean` | 已证 | 否 | 10 | 第 1 轮 |
| 18 | `sm_implies_pGapDown2_p0_to_nSeed_p0` | `GapDown2+0 → !Seed+0` | `Seeding.lean` | 已证 | 否 | 9 | 第 1 轮 |
| 19 | `sm_implies_nSeed_p0_to_nExtendsWith_p0` | `!Seed+0 → !ExtendsWith+0` | `Extension.lean` | 已证 | 否 | 10 | 第 1 轮 |
| 20 | `sm_implies_nSeed_p1_to_nExtendsWith_p0` | `!Seed+1 → !ExtendsWith+0` | `Extension.lean` | 已证 | 否 | 18 | 第 1 轮 |
| 21 | `sm_implies_pExtendsWith_p0_to_nLeavesDown_p0` | `ExtendsWith+0 → !LeavesDown+0` | `LeavingAndGap.lean` | 已证 | 是（包装形态：`Chan.Proofs.CenterBasics.not_extendsWith_iff`） | 14 | 第 1 轮 |
| 22 | `sm_implies_nSeed_p0_to_nContains1_p0` | `!Seed+0 → !Contains1+0` | `Containment.lean` | 已证 | 否 | 15 | 第 1 轮 |
| 23 | `sm_implies_nExtendsWith_p0_to_nExtRunGe5_p0` | `!ExtendsWith+0 → !ExtRunGe5+0` | `Extension.lean` | 已证 | 否 | 6 | 第 1 轮 |
| 24 | `sm_implies_nExtendsWith_p1_to_nExtRunGe5_p0` | `!ExtendsWith+1 → !ExtRunGe5+0` | `Extension.lean` | 已证 | 否 | 29 | 第 1 轮 |
| 25 | `sm_implies_nContains1_p1_to_pSeed_p0` | `!Contains1+1 → Seed+0` | `Containment.lean` | 已证 | 否 | 28 | 第 1 轮 |
| 26 | `sm_implies_nExtRunGe5_p0_to_nCoresOverlap_p0` | `!ExtRunGe5+0 → !CoresOverlap+0` | `Extension.lean` | 已证 | 否 | 7 | 第 1 轮 |
| 27 | `sm_implies_nExtendsWith_p2_to_nCoresOverlap_p0` | `!ExtendsWith+2 → !CoresOverlap+0` | `Extension.lean` | 已证 | 否 | 30 | 第 1 轮 |
| 28 | `sm_implies_pCoresOverlap_p0_to_nExpansionDown_p0` | `CoresOverlap+0 → !ExpansionDown+0` | `AdjacentCenters.lean` | 已证 | 否 | 15 | 第 1 轮 |
| 29 | `sm_implies_nContains1_p0_to_nContains2_p0` | `!Contains1+0 → !Contains2+0` | `Containment.lean` | 已证 | 否 | 21 | 第 1 轮 |
| 30 | `sm_implies_nContains1_p1_to_nContains2_p0` | `!Contains1+1 → !Contains2+0` | `Containment.lean` | 已证 | 否 | 21 | 第 1 轮 |
| 31 | `sm_implies_nExtendsWith_p0_to_nContains2_p0` | `!ExtendsWith+0 → !Contains2+0` | `Containment.lean` | 已证 | 否 | 23 | 第 1 轮 |
| 32 | `sm_implies_nCoresOverlap_p0_to_nExtRunGe7_p0` | `!CoresOverlap+0 → !ExtRunGe7+0` | `Extension.lean` | 已证 | 否 | 6 | 第 1 轮 |
| 33 | `sm_implies_nSeed_p0_to_nExpansionDown_p0` | `!Seed+0 → !ExpansionDown+0` | `AdjacentCenters.lean` | 已证 | 否 | 10 | 第 1 轮 |
| 34 | `sm_implies_nSeed_p3_to_nExpansionDown_p0` | `!Seed+3 → !ExpansionDown+0` | `AdjacentCenters.lean` | 已证 | 否 | 12 | 第 1 轮 |
| 35 | `sm_implies_pExpansionDown_p0_to_nExpansionUp_p0` | `ExpansionDown+0 → !ExpansionUp+0` | `AdjacentCenters.lean` | 已证 | 否 | 15 | 第 1 轮 |
| 36 | `sm_implies_pExpansionDown_p0_to_nLeavesUp_p0` | `ExpansionDown+0 → !LeavesUp+0` | `AdjacentCenters.lean` | 已证 | 否 | 23 | 第 1 轮 |
| 37 | `sm_implies_pExpansionDown_p0_to_nLeavesUp_p1` | `ExpansionDown+0 → !LeavesUp+1` | `AdjacentCenters.lean` | 已证 | 否 | 29 | 第 1 轮 |
| 38 | `sm_implies_nUp_p0_to_nGapDown2_p0` | `!Up+0 → !GapDown2+0` | `Seeding.lean` | 已证 | 否 | 17 | 第 1 轮 |
| 39 | `sm_implies_nSeed_p0_to_nLeavesDown_p0` | `!Seed+0 → !LeavesDown+0` | `LeavingAndGap.lean` | 已证 | 否 | 10 | 第 1 轮 |
| 40 | `sm_implies_pLeavesDown_p0_to_nLeavesUp_p0` | `LeavesDown+0 → !LeavesUp+0` | `LeavingAndGap.lean` | 已证 | 是（包装形态：`Chan.Proofs.CenterBasics.leavesUp_not_leavesDown`） | 14 | 第 1 轮 |
| 41 | `sm_implies_nUp_p0_to_nLeavesUp_p2` | `!Up+0 → !LeavesUp+2` | `LeavingAndGap.lean` | 已证 | 否 | 23 | 第 1 轮 |
| 42 | `sm_implies_nGapDown2_p0_and_nGapUp2_p0_to_pSeed_p0` | `!GapDown2+0 ∧ !GapUp2+0 → Seed+0` | `Seeding.lean` | 已证 | 否 | 10 | 第 1 轮 |
| 43 | `sm_implies_nExtendsWith_p0_and_pSeed_p0_to_nSeed_p1` | `!ExtendsWith+0 ∧ Seed+0 → !Seed+1` | `Seeding.lean` | 已证 | 否 | 38 | 第 1 轮 |
| 44 | `sm_implies_nExpansionDown_p0_and_nGapDown2_p0_to_nLeavesDown_p1` | `!ExpansionDown+0 ∧ !GapDown2+0 → !LeavesDown+1` | `AdjacentCenters.lean` | 已证 | 否 | 63 | 第 1 轮 |
| 45 | `sm_implies_nExpansionDown_p0_and_nLeavesDown_p2_to_nLeavesDown_p0` | `!ExpansionDown+0 ∧ !LeavesDown+2 → !LeavesDown+0` | `AdjacentCenters.lean` | 已证 | 否 | 63 | 第 1 轮 |
| 46 | `sm_implies_nExtRunGe5_p0_and_pContains1_p0_to_nExtendsWith_p1` | `!ExtRunGe5+0 ∧ Contains1+0 → !ExtendsWith+1` | `Containment.lean` | 已证 | 否 | 47 | 第 1 轮 |
| 47 | `sm_implies_nContains2_p0_and_pContains1_p0_to_nContains1_p1` | `!Contains2+0 ∧ Contains1+0 → !Contains1+1` | `Containment.lean` | 已证 | 是（逆否形态：`Chan.Proofs.OrderIntervals.contains_trans`） | 13 | 第 1 轮 |
| 48 | `sm_implies_pContains2_p0_and_pExpansionDown_p0_to_nSeed_p2` | `Contains2+0 ∧ ExpansionDown+0 → !Seed+2` | `AdjacentCenters.lean` | 已证 | 否 | 43 | 第 1 轮 |
| 49 | `sm_implies_nCoresOverlap_p0_and_pContains2_p0_to_nExtendsWith_p2` | `!CoresOverlap+0 ∧ Contains2+0 → !ExtendsWith+2` | `Containment.lean` | 已证 | 否 | 47 | 第 1 轮 |
| 50 | `sm_implies_nContains1_p3_and_nUp_p0_to_nExpansionUp_p0` | `!Contains1+3 ∧ !Up+0 → !ExpansionUp+0` | `AdjacentCenters.lean` | 已证 | 否 | 39 | 第 1 轮 |
| 51 | `sm_implies_nExtRunGe5_p0_and_pContains1_p2_to_nContains2_p0` | `!ExtRunGe5+0 ∧ Contains1+2 → !Contains2+0` | `Containment.lean` | 已证 | 否 | 33 | 第 1 轮 |
| 52 | `sm_implies_nExtendsWith_p0_and_nGapDown2_p0_to_nLeavesDown_p1` | `!ExtendsWith+0 ∧ !GapDown2+0 → !LeavesDown+1` | `LeavingAndGap.lean` | 已证 | 否 | 48 | 第 1 轮 |
| 53 | `sm_implies_nExtendsWith_p1_and_nLeavesDown_p1_to_nGapDown2_p0` | `!ExtendsWith+1 ∧ !LeavesDown+1 → !GapDown2+0` | `LeavingAndGap.lean` | 已证 | 否 | 40 | 第 1 轮 |
| 54 | `sm_implies_nContains1_p3_and_nExtRunGe5_p0_to_nContains2_p0` | `!Contains1+3 ∧ !ExtRunGe5+0 → !Contains2+0` | `Containment.lean` | 已证 | 否 | 10 | 第 1 轮 |
| 55 | `sm_implies_nContains1_p3_and_nExtRunGe5_p0_to_nExtendsWith_p0` | `!Contains1+3 ∧ !ExtRunGe5+0 → !ExtendsWith+0` | `Containment.lean` | 已证 | 否 | 37 | 第 1 轮 |
| 56 | `sm_implies_nExtendsWith_p0_and_nLeavesDown_p0_to_nExpansionDown_p0` | `!ExtendsWith+0 ∧ !LeavesDown+0 → !ExpansionDown+0` | `AdjacentCenters.lean` | 已证 | 否 | 16 | 第 1 轮 |
| 57 | `sm_implies_nExtendsWith_p2_and_nLeavesDown_p1_to_nExpansionDown_p0` | `!ExtendsWith+2 ∧ !LeavesDown+1 → !ExpansionDown+0` | `AdjacentCenters.lean` | 已证 | 否 | 99 | 第 1 轮 |
| 58 | `sm_implies_pExpansionDown_p0_and_pExtendsWith_p0_to_nLeavesUp_p3` | `ExpansionDown+0 ∧ ExtendsWith+0 → !LeavesUp+3` | `AdjacentCenters.lean` | 已证 | 否 | 47 | 第 1 轮 |
| 59 | `sm_implies_nContains1_p3_and_pContains1_p1_to_nExpansionDown_p0` | `!Contains1+3 ∧ Contains1+1 → !ExpansionDown+0` | `AdjacentCenters.lean` | 已证 | 否 | 38 | 第 1 轮 |
| 60 | `sm_implies_nUp_p0_and_pContains1_p1_to_nExpansionDown_p0` | `!Up+0 ∧ Contains1+1 → !ExpansionDown+0` | `AdjacentCenters.lean` | 已证 | 否 | 34 | 第 1 轮 |
| 61 | `sm_implies_pContains1_p1_and_pExpansionDown_p0_to_nExtRunGe5_p0` | `Contains1+1 ∧ ExpansionDown+0 → !ExtRunGe5+0` | `AdjacentCenters.lean` | 已证 | 否 | 34 | 第 1 轮 |
| 62 | `sm_implies_nContains1_p2_and_nExtendsWith_p3_to_nExtRunGe7_p0` | `!Contains1+2 ∧ !ExtendsWith+3 → !ExtRunGe7+0` | `Extension.lean` | 已证 | 否 | 43 | 第 1 轮 |
| 63 | `sm_implies_nExtendsWith_p0_and_nExtendsWith_p2_to_nExpansionDown_p0` | `!ExtendsWith+0 ∧ !ExtendsWith+2 → !ExpansionDown+0` | `AdjacentCenters.lean` | 已证 | 否 | 41 | 第 1 轮 |
| 64 | `sm_implies_nExpansionDown_p0_and_nSeed_p1_to_nLeavesUp_p3` | `!ExpansionDown+0 ∧ !Seed+1 → !LeavesUp+3` | `AdjacentCenters.lean` | 已证 | 否 | 67 | 第 1 轮 |
| 65 | `sm_implies_nCoresOverlap_p0_and_pExtRunGe5_p0_to_nLeavesDown_p3` | `!CoresOverlap+0 ∧ ExtRunGe5+0 → !LeavesDown+3` | `Extension.lean` | 已证 | 否 | 45 | 第 1 轮 |
| 66 | `sm_implies_nUp_p0_and_pExpansionUp_p0_to_nExtRunGe5_p0` | `!Up+0 ∧ ExpansionUp+0 → !ExtRunGe5+0` | `AdjacentCenters.lean` | 已证 | 否 | 34 | 第 1 轮 |
| 67 | `sm_implies_nLeavesDown_p1_and_pContains2_p0_to_nExpansionDown_p0` | `!LeavesDown+1 ∧ Contains2+0 → !ExpansionDown+0` | `AdjacentCenters.lean` | 已证 | 否 | 14 | 第 1 轮 |
| 68 | `sm_implies_nExtendsWith_p3_and_pExpansionDown_p0_to_nExtRunGe5_p0` | `!ExtendsWith+3 ∧ ExpansionDown+0 → !ExtRunGe5+0` | `AdjacentCenters.lean` | 已证 | 否 | 61 | 第 1 轮 |

## 不可证报告

无。去重后的 68 条候选全部在第 1 轮内证出，无未决条目，也无已否证条目。

## 值得人看一眼的非显然规律

以下 6 条规律并非定义展开的直接同义反复，而是共端折线几何结构的实质性质：

1. `sm_iff_pCoresOverlap_p0_to_pExtRunGe6_p0`（`CoresOverlap+0 ↔ ExtRunGe6+0`）：紧邻两个三段中枢的核发生重叠，等价于从前枢起点开始的同核延伸段数至少达到 6 段。左推右来自后枢核含于后三段；右推左依赖前枢核含于第 2 段、第 2 段与第 3 段共端，从而前核同时触及第 3、4、5 段时自动迫使第 3 与第 5 段重叠并使两核相交。
2. `sm_iff_pLeavesDown_p0_to_pGapDown2_p1` 与 `sm_iff_pLeavesUp_p0_to_pGapUp2_p1`（`LeavesDown+0 ↔ GapDown2+1` 及上侧对偶）：第 4 段整体低于前三个段构成的中枢核，竟与「第 2 段与第 4 段之间存在向下缺口」完全等价，而且不需要把「前三段成核」写成额外前提。原因在于首段向上时两端皆恒假，首段向下时第 2 与第 4 段的向下缺口自动迫使第 0 与第 2 段重叠成核并令第 4 段低于核下沿。
3. `sm_implies_nExtendsWith_p0_and_nExtendsWith_p2_to_nExpansionDown_p0`（`!ExtendsWith+0 ∧ !ExtendsWith+2 → !ExpansionDown+0`）：当第 0 窗与第 2 窗均不被各自下一段延伸时，相邻两三段中枢不可能构成向下扩展。原因是下扩展分别与两处不延伸合推，会同时迫使第 0 窗与第 1 窗都向下离开，而共端折线上连续两个窗口的起笔方向必然相反，不可能同时满足向下离开的方向条件。
4. `sm_implies_nContains1_p2_and_nExtendsWith_p3_to_nExtRunGe7_p0`（`!Contains1+2 ∧ !ExtendsWith+3 → !ExtRunGe7+0`）：若第 2 段不包含第 3 段且后枢不被第 7 段延伸，则前枢的同核延伸段数不可能达到 7 段。几何上，共端相邻两段不构成包含关系等价于后段反向包住前段，从而第 3 段完全包住第 2 段，进而包住前核；于是第 7 段若触及前核就必然触及第 3 段与后核。
5. `sm_implies_nCoresOverlap_p0_and_pExtRunGe5_p0_to_nLeavesDown_p3`（`!CoresOverlap+0 ∧ ExtRunGe5+0 → !LeavesDown+3`）：若前枢至少延伸到 5 段而相邻两枢核不重叠，则后枢的下一段不会向下离开后核。一旦第 3 窗向下离开，第 4 段与第 6 段产生向下缺口，迫使第 5 段完全包住第 4 段，于是触及第 4 段的前核必定触及第 5 段，从而延伸满 6 段并导致两核重叠。
6. `sm_implies_nExpansionDown_p0_and_nSeed_p1_to_nLeavesUp_p3`（`!ExpansionDown+0 ∧ !Seed+1 → !LeavesUp+3`）：若相邻两枢不构成下扩展且第 1 窗不成核，则后枢之后不会向上离开。后枢向上离开先固定第 3 段向上，配合第 1 窗不成核迫使第 3 段与第 1 段出现向下缺口，立即触发第 0 窗向下离开并使后核整体落于前核之下，构成下扩展。

## 自查命令与退出码

| 命令 | 结果摘要 | 退出码 |
| :--- | :--- | ---: |
| `cd formal_lab && LEAN_NUM_THREADS=4 lake build --wfail ChanLab` | `Build completed successfully (1897 jobs).` 零警告 | 0 |
| `python3 -I formal_lab/tools/lab.py admit` | `LAB GREEN OK 142` | 0 |
| `python3 -I formal_lab/tools/lab.py admit --check` | `LAB GREEN OK 142` | 0 |
| `cd formal_math && LEAN_NUM_THREADS=4 lake build --wfail` | `Replayed Chan.Smoke`，`Build completed successfully (3952 jobs).` 无模块重编 | 0 |
| `python3 -I formal_math/verification/precheck/precheck.py "$PWD" 113bd30e96032e0ad3807e6ccd12e4f3c018a13a ecb68b5045ce0136286518abc1fd635f9acdcb38 lab/mined-2634-b1` | `PRECHECK GREEN OK ecb68b5045ce0136286518abc1fd635f9acdcb38 role=-` | 0 |
| 逐字节陈述核对脚本（`verify_and_ledger.py`） | 68 条 `def sm_* : Prop` 命题体与 `Candidates.lean` 逐字节完全一致 | 0 |
| `git --no-pager diff --numstat formal_lab/ledger.jsonl` | `73 0 formal_lab/ledger.jsonl`（原有 69 行零改动，纯新增 73 行） | 0 |

## 观察

* **去重条数为 68 而非预估的 55 至 60 条**：严格按平移副本定义（整条候选同时加偏移 `+k` 且窗口长界同加 `+k`），87 条中有 19 条平移副本，剩 68 条。有 6 条等价式（`!SeparatedDown+0 ↔ !GapDown1+{1,2,3}` 与 `!SeparatedDown+0 ↔ !GapUp1+{1,2,3}`）左侧停留在 `+0` 而右侧变化，并非 `+0` 条目的平移实例，所以全部保留并入库。
* **平段退化情形同样无反例**：第三段甲的小模型枚举空间仅包含相邻严格升降交替的折线，而主线 `Chan.Defs.Alt.Zigzag P` 允许平段（`range.lo = range.hi`）。动笔证明前，我们先在允许平段的弱折线空间上做了穷举与 30 万条随机抽样，68 条全部 0 反例；随后的形式化证明均未假定严格不等式，在任意线性序价格类型及含平段折线上普遍成立。
* **共享辅助引理取舍**：全批 68 条定理拆成 5 个主题文件后，如果每个文件各自写 `private theorem` 会复制多份结构引理。我们将 5 条最基础的折线与延伸引理放在 `Seeding.lean` 的 `public section` 供 5 个文件共用，总计仅增加 5 条辅助引理台账行（`note` 均标为「辅助引理」），所有 68 条候选的公理闭包均仅落入 `{propext, Classical.choice, Quot.sound}`。
* **台账 `pure` 标记说明**：经 `lab.py admit` 审计，68 条候选的 `refs_unlocked` 均为空（所有主线依赖均已受锁）；其中含 `match` 的陈述会被 Lean 编译器自动生成局部匹配辅助常量（`.match_1` 等），因而 `Audit.lean` 将这些条目的 `refs_local` 记入对应 `.match_*` 并置 `pure: false`。这源于原样保留 `Candidates.lean` 命题体中的 `match` 写法，未引入任何自定义局部定义。
* **Orb 推送通道**：在 OrbStack 内直接通过 HTTPS 推送 `origin` 时无交互凭据，沿用前序工位做法在 Mac 侧对 Orb 隔离克隆目录通过仓库既有远端凭据完成推送，并经 `ls-remote` 核实远端 `refs/heads/lab/mined-2634-b1` 指向 `ecb68b5045ce0136286518abc1fd635f9acdcb38`。全程未在共享主检出 `/Users/silencehan/Projects/NewChanlun` 做任何写操作。
