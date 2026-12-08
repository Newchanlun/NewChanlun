# #2634 第三段甲：按折线和相对位置自动出题

穷举 3 至 8 段后保留 3,564 条候选，其中 3,564 条未被平凡探针证掉，三条校准全部找回。候选仍须由证明工位证明。

基线：`58fc938d3b64fa594bfb9ec24610e4efcb6a9f79`。分支：`infra/fm-lab-mine`，头 `1b8ff79eeef8ad4353f776e3ae94536eeec2d9ad`。远端分支已推送并[读回](remote.txt)，未开 PR。发布时远端主干为 `285b25acc9be0e057989f286ebf264c93dfa3ba5`；本段所有结果固定在开工基线。

最终输入：`python3 -I formal_lab/tools/sm.py mine --len 3..8 --out ../len8`，默认前件最多 2 个文字、支持至少 20 个对象且覆盖至少两种段数。结果：[`candidates-01.jsonl.txt`](candidates-01.jsonl.txt)、[`candidates-02.jsonl.txt`](candidates-02.jsonl.txt)、[`candidates-03.jsonl.txt`](candidates-03.jsonl.txt)；Lean：[`Candidates-01.lean`](Candidates-01.lean)、[`Candidates-02.lean`](Candidates-02.lean)；[恒真文字](always.json)；[机器读数](calibration.json)。

## 一、校准

下表支持来自 3 至 8 段。三条关系在 3 至 5 段也全部出现。

* 三段公共交等价于首末段重叠。`sm_iff_pEndOverlap_p0_to_pTriple_p0`，支持 1,369,160。主线：Chan.Proofs.AltBasics.zigzag_triple_overlaps_iff。

* 三段窗口存在推出成核，同一批对象也支持反向。`sm_iff_pSeed_p0_to_pWindow3_p0`，支持 1,369,160。主线：Chan.Proofs.InterfaceLaws.canSeedCenter_of_window3；Chan.Proofs.CenterBasics.canSeedCenter_iff_window3。

* 当前位置不成核推出下一位置成核。`sm_implies_nSeed_p0_to_pSeed_p1`，支持 75,190。主线：Chan.Proofs.SameLevelSearchLead.zigzag_seed_or_next_seed 写成两处至少一处成核，与 #2493 第 3 项相符。

## 二、读数与耗时

词汇表 78 个正属性、156 个文字，50 个正属性有背书。窗口内相同真值行按重数累计，不改变支持数。恒真文字另列，没有适用对象的文字不算恒真。

| 段数 | 序型数 | 对象数 |
| :--- | ---: | ---: |
| 3 | 22 | 66 |
| 4 | 102 | 408 |
| 5 | 562 | 2,810 |
| 6 | 3,618 | 21,708 |
| 7 | 26,586 | 186,102 |
| 8 | 219,798 | 1,758,384 |
| 合计 | 250,688 | 1,969,478 |

| 搜索范围 | 对象数 | 表大小 | 建表与读取（秒） | 挖掘（秒） | 探针（秒） | 候选 | 等价 | 蕴含 | 平凡 | exact? 命中主线 | 全背书 | 含探针超时 | 恒真文字 |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3..5 | 3,284 | 79,507 B | 1.748 | 0.412 | 62.619 | 510 | 29 | 481 | 0 | 0 | 146 | 510 | 8 |
| 3..6 | 24,992 | 613,890 B | 2.874 | 0.562 | 171.562 | 1,367 | 42 | 1,325 | 0 | 0 | 483 | 1,367 | 10 |
| 3..7 | 211,094 | 5,251,938 B | 14.158 | 0.576 | 372.080 | 3,139 | 56 | 3,083 | 0 | 0 | 1,271 | 3,139 | 10 |
| 3..8 | 1,969,478 | 49,478,043 B | 128.468 | 0.642 | 415.630 | 3,564 | 57 | 3,507 | 0 | 0 | 1,566 | 3,564 | 10 |

8 段探针超时次数按步骤为 `decide` 0、`simp` 3,564、`intro_simp_all` 2,458、`exact?` 714。平凡数反映本次短限额，不能据此判定命题难度。

建表计时包含 Lean 求值、磁盘写表和 Python 读取，不含工具预构建。不同长度完整重跑，不把前一范围的探针耗时摊给后一范围。没有另跑 9 段，因此 `Nine` 和阈值 9 在本次搜索中不适用。

## 三、非平凡候选清单

按支持数降序，再按前件、后件文本序。共 3,564 条，下面列前 200 条；完整清单见候选文件。

| 前件 | 后件 | 支持数 | Lean 陈述名 |
| :--- | :--- | ---: | :--- |
| `!GapDown2+0 ∧ !GapUp2+0` | → `Seed+0` | 1,369,160 | `sm_implies_nGapDown2_p0_and_nGapUp2_p0_to_pSeed_p0` |
| `!GapDown2+0 ∧ !GapUp2+0` | → `Triple+0` | 1,369,160 | `sm_implies_nGapDown2_p0_and_nGapUp2_p0_to_pTriple_p0` |
| `!GapDown2+0 ∧ !GapUp2+0` | → `Window3+0` | 1,369,160 | `sm_implies_nGapDown2_p0_and_nGapUp2_p0_to_pWindow3_p0` |
| `EndOverlap+0` | → `!GapDown2+0` | 1,369,160 | `sm_implies_pEndOverlap_p0_to_nGapDown2_p0` |
| `EndOverlap+0` | → `!GapUp2+0` | 1,369,160 | `sm_implies_pEndOverlap_p0_to_nGapUp2_p0` |
| `EndOverlap+0` | ↔ `ExtRunGe3+0` | 1,369,160 | `sm_iff_pEndOverlap_p0_to_pExtRunGe3_p0` |
| `EndOverlap+0` | ↔ `Seed+0` | 1,369,160 | `sm_iff_pEndOverlap_p0_to_pSeed_p0` |
| `EndOverlap+0` | ↔ `Triple+0` | 1,369,160 | `sm_iff_pEndOverlap_p0_to_pTriple_p0` |
| `EndOverlap+0` | ↔ `Window3+0` | 1,369,160 | `sm_iff_pEndOverlap_p0_to_pWindow3_p0` |
| `ExtRunGe3+0` | → `!GapDown2+0` | 1,369,160 | `sm_implies_pExtRunGe3_p0_to_nGapDown2_p0` |
| `ExtRunGe3+0` | → `!GapUp2+0` | 1,369,160 | `sm_implies_pExtRunGe3_p0_to_nGapUp2_p0` |
| `ExtRunGe3+0` | ↔ `Seed+0` | 1,369,160 | `sm_iff_pExtRunGe3_p0_to_pSeed_p0` |
| `ExtRunGe3+0` | ↔ `Triple+0` | 1,369,160 | `sm_iff_pExtRunGe3_p0_to_pTriple_p0` |
| `ExtRunGe3+0` | ↔ `Window3+0` | 1,369,160 | `sm_iff_pExtRunGe3_p0_to_pWindow3_p0` |
| `Seed+0` | ↔ `Triple+0` | 1,369,160 | `sm_iff_pSeed_p0_to_pTriple_p0` |
| `Seed+0` | ↔ `Window3+0` | 1,369,160 | `sm_iff_pSeed_p0_to_pWindow3_p0` |
| `Triple+0` | ↔ `Window3+0` | 1,369,160 | `sm_iff_pTriple_p0_to_pWindow3_p0` |
| `!GapDown2+1 ∧ !GapUp2+1` | → `Seed+1` | 1,142,224 | `sm_implies_nGapDown2_p1_and_nGapUp2_p1_to_pSeed_p1` |
| `!GapDown2+1 ∧ !GapUp2+1` | → `Triple+1` | 1,142,224 | `sm_implies_nGapDown2_p1_and_nGapUp2_p1_to_pTriple_p1` |
| `!GapDown2+1 ∧ !GapUp2+1` | → `Window3+1` | 1,142,224 | `sm_implies_nGapDown2_p1_and_nGapUp2_p1_to_pWindow3_p1` |
| `!GapDown2+1 ∧ !LeavesUp+0` | → `Seed+1` | 1,142,224 | `sm_implies_nGapDown2_p1_and_nLeavesUp_p0_to_pSeed_p1` |
| `!GapDown2+1 ∧ !LeavesUp+0` | → `Triple+1` | 1,142,224 | `sm_implies_nGapDown2_p1_and_nLeavesUp_p0_to_pTriple_p1` |
| `!GapDown2+1 ∧ !LeavesUp+0` | → `Window3+1` | 1,142,224 | `sm_implies_nGapDown2_p1_and_nLeavesUp_p0_to_pWindow3_p1` |
| `!GapUp2+1 ∧ !LeavesDown+0` | → `Seed+1` | 1,142,224 | `sm_implies_nGapUp2_p1_and_nLeavesDown_p0_to_pSeed_p1` |
| `!GapUp2+1 ∧ !LeavesDown+0` | → `Triple+1` | 1,142,224 | `sm_implies_nGapUp2_p1_and_nLeavesDown_p0_to_pTriple_p1` |
| `!GapUp2+1 ∧ !LeavesDown+0` | → `Window3+1` | 1,142,224 | `sm_implies_nGapUp2_p1_and_nLeavesDown_p0_to_pWindow3_p1` |
| `!LeavesDown+0 ∧ !LeavesUp+0` | → `Seed+1` | 1,142,224 | `sm_implies_nLeavesDown_p0_and_nLeavesUp_p0_to_pSeed_p1` |
| `!LeavesDown+0 ∧ !LeavesUp+0` | → `Triple+1` | 1,142,224 | `sm_implies_nLeavesDown_p0_and_nLeavesUp_p0_to_pTriple_p1` |
| `!LeavesDown+0 ∧ !LeavesUp+0` | → `Window3+1` | 1,142,224 | `sm_implies_nLeavesDown_p0_and_nLeavesUp_p0_to_pWindow3_p1` |
| `EndOverlap+1` | → `!GapDown2+1` | 1,142,224 | `sm_implies_pEndOverlap_p1_to_nGapDown2_p1` |
| `EndOverlap+1` | → `!GapUp2+1` | 1,142,224 | `sm_implies_pEndOverlap_p1_to_nGapUp2_p1` |
| `EndOverlap+1` | → `!LeavesDown+0` | 1,142,224 | `sm_implies_pEndOverlap_p1_to_nLeavesDown_p0` |
| `EndOverlap+1` | → `!LeavesUp+0` | 1,142,224 | `sm_implies_pEndOverlap_p1_to_nLeavesUp_p0` |
| `EndOverlap+1` | ↔ `ExtRunGe3+1` | 1,142,224 | `sm_iff_pEndOverlap_p1_to_pExtRunGe3_p1` |
| `EndOverlap+1` | ↔ `Seed+1` | 1,142,224 | `sm_iff_pEndOverlap_p1_to_pSeed_p1` |
| `EndOverlap+1` | ↔ `Triple+1` | 1,142,224 | `sm_iff_pEndOverlap_p1_to_pTriple_p1` |
| `EndOverlap+1` | ↔ `Window3+1` | 1,142,224 | `sm_iff_pEndOverlap_p1_to_pWindow3_p1` |
| `ExtRunGe3+1` | → `!GapDown2+1` | 1,142,224 | `sm_implies_pExtRunGe3_p1_to_nGapDown2_p1` |
| `ExtRunGe3+1` | → `!GapUp2+1` | 1,142,224 | `sm_implies_pExtRunGe3_p1_to_nGapUp2_p1` |
| `ExtRunGe3+1` | → `!LeavesDown+0` | 1,142,224 | `sm_implies_pExtRunGe3_p1_to_nLeavesDown_p0` |
| `ExtRunGe3+1` | → `!LeavesUp+0` | 1,142,224 | `sm_implies_pExtRunGe3_p1_to_nLeavesUp_p0` |
| `ExtRunGe3+1` | ↔ `Seed+1` | 1,142,224 | `sm_iff_pExtRunGe3_p1_to_pSeed_p1` |
| `ExtRunGe3+1` | ↔ `Triple+1` | 1,142,224 | `sm_iff_pExtRunGe3_p1_to_pTriple_p1` |
| `ExtRunGe3+1` | ↔ `Window3+1` | 1,142,224 | `sm_iff_pExtRunGe3_p1_to_pWindow3_p1` |
| `Seed+1` | ↔ `Triple+1` | 1,142,224 | `sm_iff_pSeed_p1_to_pTriple_p1` |
| `Seed+1` | ↔ `Window3+1` | 1,142,224 | `sm_iff_pSeed_p1_to_pWindow3_p1` |
| `Triple+1` | ↔ `Window3+1` | 1,142,224 | `sm_iff_pTriple_p1_to_pWindow3_p1` |
| `EndOverlap+0 ∧ EndOverlap+1` | → `ExtRunGe4+0` | 1,067,034 | `sm_implies_pEndOverlap_p0_and_pEndOverlap_p1_to_pExtRunGe4_p0` |
| `EndOverlap+0 ∧ EndOverlap+1` | → `ExtendsWith+0` | 1,067,034 | `sm_implies_pEndOverlap_p0_and_pEndOverlap_p1_to_pExtendsWith_p0` |
| `EndOverlap+0 ∧ ExtRunGe3+1` | → `ExtRunGe4+0` | 1,067,034 | `sm_implies_pEndOverlap_p0_and_pExtRunGe3_p1_to_pExtRunGe4_p0` |
| `EndOverlap+0 ∧ ExtRunGe3+1` | → `ExtendsWith+0` | 1,067,034 | `sm_implies_pEndOverlap_p0_and_pExtRunGe3_p1_to_pExtendsWith_p0` |
| `EndOverlap+0 ∧ Seed+1` | → `ExtRunGe4+0` | 1,067,034 | `sm_implies_pEndOverlap_p0_and_pSeed_p1_to_pExtRunGe4_p0` |
| `EndOverlap+0 ∧ Seed+1` | → `ExtendsWith+0` | 1,067,034 | `sm_implies_pEndOverlap_p0_and_pSeed_p1_to_pExtendsWith_p0` |
| `EndOverlap+0 ∧ Triple+1` | → `ExtRunGe4+0` | 1,067,034 | `sm_implies_pEndOverlap_p0_and_pTriple_p1_to_pExtRunGe4_p0` |
| `EndOverlap+0 ∧ Triple+1` | → `ExtendsWith+0` | 1,067,034 | `sm_implies_pEndOverlap_p0_and_pTriple_p1_to_pExtendsWith_p0` |
| `EndOverlap+0 ∧ Window3+1` | → `ExtRunGe4+0` | 1,067,034 | `sm_implies_pEndOverlap_p0_and_pWindow3_p1_to_pExtRunGe4_p0` |
| `EndOverlap+0 ∧ Window3+1` | → `ExtendsWith+0` | 1,067,034 | `sm_implies_pEndOverlap_p0_and_pWindow3_p1_to_pExtendsWith_p0` |
| `EndOverlap+1 ∧ ExtRunGe3+0` | → `ExtRunGe4+0` | 1,067,034 | `sm_implies_pEndOverlap_p1_and_pExtRunGe3_p0_to_pExtRunGe4_p0` |
| `EndOverlap+1 ∧ ExtRunGe3+0` | → `ExtendsWith+0` | 1,067,034 | `sm_implies_pEndOverlap_p1_and_pExtRunGe3_p0_to_pExtendsWith_p0` |
| `EndOverlap+1 ∧ Seed+0` | → `ExtRunGe4+0` | 1,067,034 | `sm_implies_pEndOverlap_p1_and_pSeed_p0_to_pExtRunGe4_p0` |
| `EndOverlap+1 ∧ Seed+0` | → `ExtendsWith+0` | 1,067,034 | `sm_implies_pEndOverlap_p1_and_pSeed_p0_to_pExtendsWith_p0` |
| `EndOverlap+1 ∧ Triple+0` | → `ExtRunGe4+0` | 1,067,034 | `sm_implies_pEndOverlap_p1_and_pTriple_p0_to_pExtRunGe4_p0` |
| `EndOverlap+1 ∧ Triple+0` | → `ExtendsWith+0` | 1,067,034 | `sm_implies_pEndOverlap_p1_and_pTriple_p0_to_pExtendsWith_p0` |
| `EndOverlap+1 ∧ Window3+0` | → `ExtRunGe4+0` | 1,067,034 | `sm_implies_pEndOverlap_p1_and_pWindow3_p0_to_pExtRunGe4_p0` |
| `EndOverlap+1 ∧ Window3+0` | → `ExtendsWith+0` | 1,067,034 | `sm_implies_pEndOverlap_p1_and_pWindow3_p0_to_pExtendsWith_p0` |
| `ExtRunGe3+0 ∧ ExtRunGe3+1` | → `ExtRunGe4+0` | 1,067,034 | `sm_implies_pExtRunGe3_p0_and_pExtRunGe3_p1_to_pExtRunGe4_p0` |
| `ExtRunGe3+0 ∧ ExtRunGe3+1` | → `ExtendsWith+0` | 1,067,034 | `sm_implies_pExtRunGe3_p0_and_pExtRunGe3_p1_to_pExtendsWith_p0` |
| `ExtRunGe3+0 ∧ Seed+1` | → `ExtRunGe4+0` | 1,067,034 | `sm_implies_pExtRunGe3_p0_and_pSeed_p1_to_pExtRunGe4_p0` |
| `ExtRunGe3+0 ∧ Seed+1` | → `ExtendsWith+0` | 1,067,034 | `sm_implies_pExtRunGe3_p0_and_pSeed_p1_to_pExtendsWith_p0` |
| `ExtRunGe3+0 ∧ Triple+1` | → `ExtRunGe4+0` | 1,067,034 | `sm_implies_pExtRunGe3_p0_and_pTriple_p1_to_pExtRunGe4_p0` |
| `ExtRunGe3+0 ∧ Triple+1` | → `ExtendsWith+0` | 1,067,034 | `sm_implies_pExtRunGe3_p0_and_pTriple_p1_to_pExtendsWith_p0` |
| `ExtRunGe3+0 ∧ Window3+1` | → `ExtRunGe4+0` | 1,067,034 | `sm_implies_pExtRunGe3_p0_and_pWindow3_p1_to_pExtRunGe4_p0` |
| `ExtRunGe3+0 ∧ Window3+1` | → `ExtendsWith+0` | 1,067,034 | `sm_implies_pExtRunGe3_p0_and_pWindow3_p1_to_pExtendsWith_p0` |
| `ExtRunGe3+1 ∧ Seed+0` | → `ExtRunGe4+0` | 1,067,034 | `sm_implies_pExtRunGe3_p1_and_pSeed_p0_to_pExtRunGe4_p0` |
| `ExtRunGe3+1 ∧ Seed+0` | → `ExtendsWith+0` | 1,067,034 | `sm_implies_pExtRunGe3_p1_and_pSeed_p0_to_pExtendsWith_p0` |
| `ExtRunGe3+1 ∧ Triple+0` | → `ExtRunGe4+0` | 1,067,034 | `sm_implies_pExtRunGe3_p1_and_pTriple_p0_to_pExtRunGe4_p0` |
| `ExtRunGe3+1 ∧ Triple+0` | → `ExtendsWith+0` | 1,067,034 | `sm_implies_pExtRunGe3_p1_and_pTriple_p0_to_pExtendsWith_p0` |
| `ExtRunGe3+1 ∧ Window3+0` | → `ExtRunGe4+0` | 1,067,034 | `sm_implies_pExtRunGe3_p1_and_pWindow3_p0_to_pExtRunGe4_p0` |
| `ExtRunGe3+1 ∧ Window3+0` | → `ExtendsWith+0` | 1,067,034 | `sm_implies_pExtRunGe3_p1_and_pWindow3_p0_to_pExtendsWith_p0` |
| `ExtRunGe4+0` | → `!GapDown2+0` | 1,067,034 | `sm_implies_pExtRunGe4_p0_to_nGapDown2_p0` |
| `ExtRunGe4+0` | → `!GapDown2+1` | 1,067,034 | `sm_implies_pExtRunGe4_p0_to_nGapDown2_p1` |
| `ExtRunGe4+0` | → `!GapUp2+0` | 1,067,034 | `sm_implies_pExtRunGe4_p0_to_nGapUp2_p0` |
| `ExtRunGe4+0` | → `!GapUp2+1` | 1,067,034 | `sm_implies_pExtRunGe4_p0_to_nGapUp2_p1` |
| `ExtRunGe4+0` | → `!LeavesDown+0` | 1,067,034 | `sm_implies_pExtRunGe4_p0_to_nLeavesDown_p0` |
| `ExtRunGe4+0` | → `!LeavesUp+0` | 1,067,034 | `sm_implies_pExtRunGe4_p0_to_nLeavesUp_p0` |
| `ExtRunGe4+0` | → `EndOverlap+0` | 1,067,034 | `sm_implies_pExtRunGe4_p0_to_pEndOverlap_p0` |
| `ExtRunGe4+0` | → `EndOverlap+1` | 1,067,034 | `sm_implies_pExtRunGe4_p0_to_pEndOverlap_p1` |
| `ExtRunGe4+0` | → `ExtRunGe3+0` | 1,067,034 | `sm_implies_pExtRunGe4_p0_to_pExtRunGe3_p0` |
| `ExtRunGe4+0` | → `ExtRunGe3+1` | 1,067,034 | `sm_implies_pExtRunGe4_p0_to_pExtRunGe3_p1` |
| `ExtRunGe4+0` | ↔ `ExtendsWith+0` | 1,067,034 | `sm_iff_pExtRunGe4_p0_to_pExtendsWith_p0` |
| `ExtRunGe4+0` | → `Seed+0` | 1,067,034 | `sm_implies_pExtRunGe4_p0_to_pSeed_p0` |
| `ExtRunGe4+0` | → `Seed+1` | 1,067,034 | `sm_implies_pExtRunGe4_p0_to_pSeed_p1` |
| `ExtRunGe4+0` | → `Triple+0` | 1,067,034 | `sm_implies_pExtRunGe4_p0_to_pTriple_p0` |
| `ExtRunGe4+0` | → `Triple+1` | 1,067,034 | `sm_implies_pExtRunGe4_p0_to_pTriple_p1` |
| `ExtRunGe4+0` | → `Window3+0` | 1,067,034 | `sm_implies_pExtRunGe4_p0_to_pWindow3_p0` |
| `ExtRunGe4+0` | → `Window3+1` | 1,067,034 | `sm_implies_pExtRunGe4_p0_to_pWindow3_p1` |
| `ExtendsWith+0` | → `!GapDown2+0` | 1,067,034 | `sm_implies_pExtendsWith_p0_to_nGapDown2_p0` |
| `ExtendsWith+0` | → `!GapDown2+1` | 1,067,034 | `sm_implies_pExtendsWith_p0_to_nGapDown2_p1` |
| `ExtendsWith+0` | → `!GapUp2+0` | 1,067,034 | `sm_implies_pExtendsWith_p0_to_nGapUp2_p0` |
| `ExtendsWith+0` | → `!GapUp2+1` | 1,067,034 | `sm_implies_pExtendsWith_p0_to_nGapUp2_p1` |
| `ExtendsWith+0` | → `!LeavesDown+0` | 1,067,034 | `sm_implies_pExtendsWith_p0_to_nLeavesDown_p0` |
| `ExtendsWith+0` | → `!LeavesUp+0` | 1,067,034 | `sm_implies_pExtendsWith_p0_to_nLeavesUp_p0` |
| `ExtendsWith+0` | → `EndOverlap+0` | 1,067,034 | `sm_implies_pExtendsWith_p0_to_pEndOverlap_p0` |
| `ExtendsWith+0` | → `EndOverlap+1` | 1,067,034 | `sm_implies_pExtendsWith_p0_to_pEndOverlap_p1` |
| `ExtendsWith+0` | → `ExtRunGe3+0` | 1,067,034 | `sm_implies_pExtendsWith_p0_to_pExtRunGe3_p0` |
| `ExtendsWith+0` | → `ExtRunGe3+1` | 1,067,034 | `sm_implies_pExtendsWith_p0_to_pExtRunGe3_p1` |
| `ExtendsWith+0` | → `Seed+0` | 1,067,034 | `sm_implies_pExtendsWith_p0_to_pSeed_p0` |
| `ExtendsWith+0` | → `Seed+1` | 1,067,034 | `sm_implies_pExtendsWith_p0_to_pSeed_p1` |
| `ExtendsWith+0` | → `Triple+0` | 1,067,034 | `sm_implies_pExtendsWith_p0_to_pTriple_p0` |
| `ExtendsWith+0` | → `Triple+1` | 1,067,034 | `sm_implies_pExtendsWith_p0_to_pTriple_p1` |
| `ExtendsWith+0` | → `Window3+0` | 1,067,034 | `sm_implies_pExtendsWith_p0_to_pWindow3_p0` |
| `ExtendsWith+0` | → `Window3+1` | 1,067,034 | `sm_implies_pExtendsWith_p0_to_pWindow3_p1` |
| `Seed+0 ∧ Seed+1` | → `ExtRunGe4+0` | 1,067,034 | `sm_implies_pSeed_p0_and_pSeed_p1_to_pExtRunGe4_p0` |
| `Seed+0 ∧ Seed+1` | → `ExtendsWith+0` | 1,067,034 | `sm_implies_pSeed_p0_and_pSeed_p1_to_pExtendsWith_p0` |
| `Seed+0 ∧ Triple+1` | → `ExtRunGe4+0` | 1,067,034 | `sm_implies_pSeed_p0_and_pTriple_p1_to_pExtRunGe4_p0` |
| `Seed+0 ∧ Triple+1` | → `ExtendsWith+0` | 1,067,034 | `sm_implies_pSeed_p0_and_pTriple_p1_to_pExtendsWith_p0` |
| `Seed+0 ∧ Window3+1` | → `ExtRunGe4+0` | 1,067,034 | `sm_implies_pSeed_p0_and_pWindow3_p1_to_pExtRunGe4_p0` |
| `Seed+0 ∧ Window3+1` | → `ExtendsWith+0` | 1,067,034 | `sm_implies_pSeed_p0_and_pWindow3_p1_to_pExtendsWith_p0` |
| `Seed+1 ∧ Triple+0` | → `ExtRunGe4+0` | 1,067,034 | `sm_implies_pSeed_p1_and_pTriple_p0_to_pExtRunGe4_p0` |
| `Seed+1 ∧ Triple+0` | → `ExtendsWith+0` | 1,067,034 | `sm_implies_pSeed_p1_and_pTriple_p0_to_pExtendsWith_p0` |
| `Seed+1 ∧ Window3+0` | → `ExtRunGe4+0` | 1,067,034 | `sm_implies_pSeed_p1_and_pWindow3_p0_to_pExtRunGe4_p0` |
| `Seed+1 ∧ Window3+0` | → `ExtendsWith+0` | 1,067,034 | `sm_implies_pSeed_p1_and_pWindow3_p0_to_pExtendsWith_p0` |
| `Triple+0 ∧ Triple+1` | → `ExtRunGe4+0` | 1,067,034 | `sm_implies_pTriple_p0_and_pTriple_p1_to_pExtRunGe4_p0` |
| `Triple+0 ∧ Triple+1` | → `ExtendsWith+0` | 1,067,034 | `sm_implies_pTriple_p0_and_pTriple_p1_to_pExtendsWith_p0` |
| `Triple+0 ∧ Window3+1` | → `ExtRunGe4+0` | 1,067,034 | `sm_implies_pTriple_p0_and_pWindow3_p1_to_pExtRunGe4_p0` |
| `Triple+0 ∧ Window3+1` | → `ExtendsWith+0` | 1,067,034 | `sm_implies_pTriple_p0_and_pWindow3_p1_to_pExtendsWith_p0` |
| `Triple+1 ∧ Window3+0` | → `ExtRunGe4+0` | 1,067,034 | `sm_implies_pTriple_p1_and_pWindow3_p0_to_pExtRunGe4_p0` |
| `Triple+1 ∧ Window3+0` | → `ExtendsWith+0` | 1,067,034 | `sm_implies_pTriple_p1_and_pWindow3_p0_to_pExtendsWith_p0` |
| `Window3+0 ∧ Window3+1` | → `ExtRunGe4+0` | 1,067,034 | `sm_implies_pWindow3_p0_and_pWindow3_p1_to_pExtRunGe4_p0` |
| `Window3+0 ∧ Window3+1` | → `ExtendsWith+0` | 1,067,034 | `sm_implies_pWindow3_p0_and_pWindow3_p1_to_pExtendsWith_p0` |
| `!GapDown2+2 ∧ !GapUp2+2` | → `Seed+2` | 903,528 | `sm_implies_nGapDown2_p2_and_nGapUp2_p2_to_pSeed_p2` |
| `!GapDown2+2 ∧ !GapUp2+2` | → `Triple+2` | 903,528 | `sm_implies_nGapDown2_p2_and_nGapUp2_p2_to_pTriple_p2` |
| `!GapDown2+2 ∧ !GapUp2+2` | → `Window3+2` | 903,528 | `sm_implies_nGapDown2_p2_and_nGapUp2_p2_to_pWindow3_p2` |
| `!GapDown2+2 ∧ !LeavesUp+1` | → `Seed+2` | 903,528 | `sm_implies_nGapDown2_p2_and_nLeavesUp_p1_to_pSeed_p2` |
| `!GapDown2+2 ∧ !LeavesUp+1` | → `Triple+2` | 903,528 | `sm_implies_nGapDown2_p2_and_nLeavesUp_p1_to_pTriple_p2` |
| `!GapDown2+2 ∧ !LeavesUp+1` | → `Window3+2` | 903,528 | `sm_implies_nGapDown2_p2_and_nLeavesUp_p1_to_pWindow3_p2` |
| `!GapUp2+2 ∧ !LeavesDown+1` | → `Seed+2` | 903,528 | `sm_implies_nGapUp2_p2_and_nLeavesDown_p1_to_pSeed_p2` |
| `!GapUp2+2 ∧ !LeavesDown+1` | → `Triple+2` | 903,528 | `sm_implies_nGapUp2_p2_and_nLeavesDown_p1_to_pTriple_p2` |
| `!GapUp2+2 ∧ !LeavesDown+1` | → `Window3+2` | 903,528 | `sm_implies_nGapUp2_p2_and_nLeavesDown_p1_to_pWindow3_p2` |
| `!LeavesDown+1 ∧ !LeavesUp+1` | → `Seed+2` | 903,528 | `sm_implies_nLeavesDown_p1_and_nLeavesUp_p1_to_pSeed_p2` |
| `!LeavesDown+1 ∧ !LeavesUp+1` | → `Triple+2` | 903,528 | `sm_implies_nLeavesDown_p1_and_nLeavesUp_p1_to_pTriple_p2` |
| `!LeavesDown+1 ∧ !LeavesUp+1` | → `Window3+2` | 903,528 | `sm_implies_nLeavesDown_p1_and_nLeavesUp_p1_to_pWindow3_p2` |
| `EndOverlap+2` | → `!GapDown2+2` | 903,528 | `sm_implies_pEndOverlap_p2_to_nGapDown2_p2` |
| `EndOverlap+2` | → `!GapUp2+2` | 903,528 | `sm_implies_pEndOverlap_p2_to_nGapUp2_p2` |
| `EndOverlap+2` | → `!LeavesDown+1` | 903,528 | `sm_implies_pEndOverlap_p2_to_nLeavesDown_p1` |
| `EndOverlap+2` | → `!LeavesUp+1` | 903,528 | `sm_implies_pEndOverlap_p2_to_nLeavesUp_p1` |
| `EndOverlap+2` | ↔ `ExtRunGe3+2` | 903,528 | `sm_iff_pEndOverlap_p2_to_pExtRunGe3_p2` |
| `EndOverlap+2` | ↔ `Seed+2` | 903,528 | `sm_iff_pEndOverlap_p2_to_pSeed_p2` |
| `EndOverlap+2` | ↔ `Triple+2` | 903,528 | `sm_iff_pEndOverlap_p2_to_pTriple_p2` |
| `EndOverlap+2` | ↔ `Window3+2` | 903,528 | `sm_iff_pEndOverlap_p2_to_pWindow3_p2` |
| `ExtRunGe3+2` | → `!GapDown2+2` | 903,528 | `sm_implies_pExtRunGe3_p2_to_nGapDown2_p2` |
| `ExtRunGe3+2` | → `!GapUp2+2` | 903,528 | `sm_implies_pExtRunGe3_p2_to_nGapUp2_p2` |
| `ExtRunGe3+2` | → `!LeavesDown+1` | 903,528 | `sm_implies_pExtRunGe3_p2_to_nLeavesDown_p1` |
| `ExtRunGe3+2` | → `!LeavesUp+1` | 903,528 | `sm_implies_pExtRunGe3_p2_to_nLeavesUp_p1` |
| `ExtRunGe3+2` | ↔ `Seed+2` | 903,528 | `sm_iff_pExtRunGe3_p2_to_pSeed_p2` |
| `ExtRunGe3+2` | ↔ `Triple+2` | 903,528 | `sm_iff_pExtRunGe3_p2_to_pTriple_p2` |
| `ExtRunGe3+2` | ↔ `Window3+2` | 903,528 | `sm_iff_pExtRunGe3_p2_to_pWindow3_p2` |
| `Seed+2` | ↔ `Triple+2` | 903,528 | `sm_iff_pSeed_p2_to_pTriple_p2` |
| `Seed+2` | ↔ `Window3+2` | 903,528 | `sm_iff_pSeed_p2_to_pWindow3_p2` |
| `Triple+2` | ↔ `Window3+2` | 903,528 | `sm_iff_pTriple_p2_to_pWindow3_p2` |
| `Up+0` | ↔ `!Up+1` | 859,395 | `sm_iff_pUp_p0_to_nUp_p1` |
| `EndOverlap+1 ∧ EndOverlap+2` | → `ExtRunGe4+1` | 852,088 | `sm_implies_pEndOverlap_p1_and_pEndOverlap_p2_to_pExtRunGe4_p1` |
| `EndOverlap+1 ∧ EndOverlap+2` | → `ExtendsWith+1` | 852,088 | `sm_implies_pEndOverlap_p1_and_pEndOverlap_p2_to_pExtendsWith_p1` |
| `EndOverlap+1 ∧ ExtRunGe3+2` | → `ExtRunGe4+1` | 852,088 | `sm_implies_pEndOverlap_p1_and_pExtRunGe3_p2_to_pExtRunGe4_p1` |
| `EndOverlap+1 ∧ ExtRunGe3+2` | → `ExtendsWith+1` | 852,088 | `sm_implies_pEndOverlap_p1_and_pExtRunGe3_p2_to_pExtendsWith_p1` |
| `EndOverlap+1 ∧ Seed+2` | → `ExtRunGe4+1` | 852,088 | `sm_implies_pEndOverlap_p1_and_pSeed_p2_to_pExtRunGe4_p1` |
| `EndOverlap+1 ∧ Seed+2` | → `ExtendsWith+1` | 852,088 | `sm_implies_pEndOverlap_p1_and_pSeed_p2_to_pExtendsWith_p1` |
| `EndOverlap+1 ∧ Triple+2` | → `ExtRunGe4+1` | 852,088 | `sm_implies_pEndOverlap_p1_and_pTriple_p2_to_pExtRunGe4_p1` |
| `EndOverlap+1 ∧ Triple+2` | → `ExtendsWith+1` | 852,088 | `sm_implies_pEndOverlap_p1_and_pTriple_p2_to_pExtendsWith_p1` |
| `EndOverlap+1 ∧ Window3+2` | → `ExtRunGe4+1` | 852,088 | `sm_implies_pEndOverlap_p1_and_pWindow3_p2_to_pExtRunGe4_p1` |
| `EndOverlap+1 ∧ Window3+2` | → `ExtendsWith+1` | 852,088 | `sm_implies_pEndOverlap_p1_and_pWindow3_p2_to_pExtendsWith_p1` |
| `EndOverlap+2 ∧ ExtRunGe3+1` | → `ExtRunGe4+1` | 852,088 | `sm_implies_pEndOverlap_p2_and_pExtRunGe3_p1_to_pExtRunGe4_p1` |
| `EndOverlap+2 ∧ ExtRunGe3+1` | → `ExtendsWith+1` | 852,088 | `sm_implies_pEndOverlap_p2_and_pExtRunGe3_p1_to_pExtendsWith_p1` |
| `EndOverlap+2 ∧ Seed+1` | → `ExtRunGe4+1` | 852,088 | `sm_implies_pEndOverlap_p2_and_pSeed_p1_to_pExtRunGe4_p1` |
| `EndOverlap+2 ∧ Seed+1` | → `ExtendsWith+1` | 852,088 | `sm_implies_pEndOverlap_p2_and_pSeed_p1_to_pExtendsWith_p1` |
| `EndOverlap+2 ∧ Triple+1` | → `ExtRunGe4+1` | 852,088 | `sm_implies_pEndOverlap_p2_and_pTriple_p1_to_pExtRunGe4_p1` |
| `EndOverlap+2 ∧ Triple+1` | → `ExtendsWith+1` | 852,088 | `sm_implies_pEndOverlap_p2_and_pTriple_p1_to_pExtendsWith_p1` |
| `EndOverlap+2 ∧ Window3+1` | → `ExtRunGe4+1` | 852,088 | `sm_implies_pEndOverlap_p2_and_pWindow3_p1_to_pExtRunGe4_p1` |
| `EndOverlap+2 ∧ Window3+1` | → `ExtendsWith+1` | 852,088 | `sm_implies_pEndOverlap_p2_and_pWindow3_p1_to_pExtendsWith_p1` |
| `ExtRunGe3+1 ∧ ExtRunGe3+2` | → `ExtRunGe4+1` | 852,088 | `sm_implies_pExtRunGe3_p1_and_pExtRunGe3_p2_to_pExtRunGe4_p1` |
| `ExtRunGe3+1 ∧ ExtRunGe3+2` | → `ExtendsWith+1` | 852,088 | `sm_implies_pExtRunGe3_p1_and_pExtRunGe3_p2_to_pExtendsWith_p1` |
| `ExtRunGe3+1 ∧ Seed+2` | → `ExtRunGe4+1` | 852,088 | `sm_implies_pExtRunGe3_p1_and_pSeed_p2_to_pExtRunGe4_p1` |
| `ExtRunGe3+1 ∧ Seed+2` | → `ExtendsWith+1` | 852,088 | `sm_implies_pExtRunGe3_p1_and_pSeed_p2_to_pExtendsWith_p1` |
| `ExtRunGe3+1 ∧ Triple+2` | → `ExtRunGe4+1` | 852,088 | `sm_implies_pExtRunGe3_p1_and_pTriple_p2_to_pExtRunGe4_p1` |
| `ExtRunGe3+1 ∧ Triple+2` | → `ExtendsWith+1` | 852,088 | `sm_implies_pExtRunGe3_p1_and_pTriple_p2_to_pExtendsWith_p1` |
| `ExtRunGe3+1 ∧ Window3+2` | → `ExtRunGe4+1` | 852,088 | `sm_implies_pExtRunGe3_p1_and_pWindow3_p2_to_pExtRunGe4_p1` |
| `ExtRunGe3+1 ∧ Window3+2` | → `ExtendsWith+1` | 852,088 | `sm_implies_pExtRunGe3_p1_and_pWindow3_p2_to_pExtendsWith_p1` |
| `ExtRunGe3+2 ∧ Seed+1` | → `ExtRunGe4+1` | 852,088 | `sm_implies_pExtRunGe3_p2_and_pSeed_p1_to_pExtRunGe4_p1` |
| `ExtRunGe3+2 ∧ Seed+1` | → `ExtendsWith+1` | 852,088 | `sm_implies_pExtRunGe3_p2_and_pSeed_p1_to_pExtendsWith_p1` |
| `ExtRunGe3+2 ∧ Triple+1` | → `ExtRunGe4+1` | 852,088 | `sm_implies_pExtRunGe3_p2_and_pTriple_p1_to_pExtRunGe4_p1` |
| `ExtRunGe3+2 ∧ Triple+1` | → `ExtendsWith+1` | 852,088 | `sm_implies_pExtRunGe3_p2_and_pTriple_p1_to_pExtendsWith_p1` |
| `ExtRunGe3+2 ∧ Window3+1` | → `ExtRunGe4+1` | 852,088 | `sm_implies_pExtRunGe3_p2_and_pWindow3_p1_to_pExtRunGe4_p1` |
| `ExtRunGe3+2 ∧ Window3+1` | → `ExtendsWith+1` | 852,088 | `sm_implies_pExtRunGe3_p2_and_pWindow3_p1_to_pExtendsWith_p1` |
| `ExtRunGe4+1` | → `!GapDown2+1` | 852,088 | `sm_implies_pExtRunGe4_p1_to_nGapDown2_p1` |
| `ExtRunGe4+1` | → `!GapDown2+2` | 852,088 | `sm_implies_pExtRunGe4_p1_to_nGapDown2_p2` |
| `ExtRunGe4+1` | → `!GapUp2+1` | 852,088 | `sm_implies_pExtRunGe4_p1_to_nGapUp2_p1` |
| `ExtRunGe4+1` | → `!GapUp2+2` | 852,088 | `sm_implies_pExtRunGe4_p1_to_nGapUp2_p2` |
| `ExtRunGe4+1` | → `!LeavesDown+0` | 852,088 | `sm_implies_pExtRunGe4_p1_to_nLeavesDown_p0` |
| `ExtRunGe4+1` | → `!LeavesDown+1` | 852,088 | `sm_implies_pExtRunGe4_p1_to_nLeavesDown_p1` |
| `ExtRunGe4+1` | → `!LeavesUp+0` | 852,088 | `sm_implies_pExtRunGe4_p1_to_nLeavesUp_p0` |

## 四、加长后变动

按稳定陈述 ID 比较。对消失的候选在加长的对象表上检查反例，等价式双向检查。没有反例却消失与重排、去重、等价合并等有关，不能算否证。

| 范围变化 | 保留 | 新出现 | 消失 | 有反例 | 消失但无反例 |
| :--- | ---: | ---: | ---: | ---: | ---: |
| 3..6 → 3..7 | 1237 | 1902 | 130 | 0 | 130 |
| 3..7 → 3..8 | 3139 | 425 | 0 | 0 | 0 |

3..7 新出现的候选中，1902 条在 3..6 的支持不够；3..8 新出现的候选中，425 条在 3..7 的支持不够。其余是输出筛法改变的表示。

对本批局部属性，加长往往让较宽窗口第一次在两个长度上适用。没有观测到消失且有反例的候选，与这个取样结构相符；结论只来自这三次穷举。

## 五、推送前自查

| 命令 | 退出码 | 结果 |
| :--- | ---: | :--- |
| `python3 -I formal_lab/tools/lab.py admit --check` | 0 | [LAB GREEN OK 69](admit.log) |
| `python3 -I formal_lab/tools/lab.py selftest` | 0 | [LAB SELFTEST GREEN 29/29](lab-selftest.log) |
| `python3 -I formal_lab/tools/sm.py selftest` | 0 | [含手造表筛法、三条校准、确定性、Lean 陈述类型检查](sm-selftest.log) |
| `python3 -I formal_lab/tools/sm.py table --space zigzag --len 6 --out ../table6.jsonl` | 0 | [3,618 行，全列有背书](table.log) |
| `cd formal_math && lake build --wfail` | 0 | [无重编](final-build.log) |
| `cd formal_lab && lake env lean ../../len8/Candidates.lean` | 0 | [独立检查最终产物](candidate-check.log) |
| `python3 -I formal_math/verification/precheck/precheck.py "$PWD" 58fc938d3b64fa594bfb9ec24610e4efcb6a9f79 1b8ff79eeef8ad4353f776e3ae94536eeec2d9ad infra/fm-lab-mine` | 0 | [PRECHECK GREEN OK](precheck.log) |

## 环境、口径与观察

* 开工 `df -h`：Mac 系统卷可用 60 GiB，AgentStorage 可用 19 GiB，OrbStack 当时可用 57 GiB；Orb 原生 `/var/tmp` 开工读数 114 G 总量、58 G 已用、57 G 可用。独占依赖副本约 7.3 G，工具链 Lean 4.36.0，`LEAN_NUM_THREADS=4`。预热仅重编项目，未编 Mathlib 源码；最终构建未重编。

* HTTPS 克隆先因 TLS 握手失败；以 GitHub REST 和 Git 引用核对当前主干后，从现有独立部分克隆只读复制 Git 对象到本任务新建仓库，再由 origin 补取稀疏检出需要的 blob。新仓保留完整历史、无共享对象目录，未写共享主检出。门禁工作流通过 `git cat-file blob` 取用，没有检出 `.github/`。推送改用 GitHub 官方 SSH 443 通道，在临时文件中固定 GitHub 公布的主机密钥；再用 GitHub REST 读回远端。

* 逆否统一成同一析取式，保留全正前件，有多条同档时取前件、后件文本字典序最小；双向蕴含先合成等价式，再合并双否定的表示。等价式计共同为真的对象，适用域是两边窗口的交集。比较极小性时使用真子集自身的适用域，不用最小支持门槛。

* 偏移 0 至 3 均有属性。为保留 78 个正属性的上限，五类两枢相对位置只放偏移 0，完整的 3 至 9 阈值也只放偏移 0，其他三个偏移各用阈值 3、4。延伸阈值窗口指判定实际依赖的最短前缀，`extRun` 自身仍读完整后缀。

* 自定义属性的布尔项采用 `fun xs i => decide (命题)` 这一个形状，让求值和输出复用同一个 Prop。对主线本来返回 Bool 的定义，仅用 `= true` 升为命题。未找到完整保序背书的缺口、包含和段方向列保留为空。背书声明名存在与几何适用仍是两件事。

* 命题的价格类型用 `Type u`。探针顺序为 `decide`、`simp`、引入价格类型和实例再引入 `z i h; simp_all`、`exact?`。各尝试独立用 2,000、3,000、3,000、10,000 个 Lean 心跳限额。超时记在本行，探针未证掉不等于难证。同一导入环境的 [阳性对照](probe-control.log) 判给 `simp`。探针证明项没有写进研究库。

* 本次只提交工具、词汇与 README。台账、研究结果与主线文件未改。候选、真值对象表和探针结果不纳入实现分支；对象表可用同一命令重建。
