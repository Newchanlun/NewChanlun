# #2634 第二批：重跑出题并证明新基入研究库报告

## 一、基线、分支与磁盘读数

- 仓库：`Newchanlun/NewChanlun`
- 分支：`lab/mined-2634-b2`
- 出题时 `origin/main` 基线：`b05f70278e2e1afe508620018a7a15783fcc2e8e`
- 推送前追平 `origin/main` 后基线：`c5edd1da13a58932c78adb0fca6781171224bede`（该提交仅修改 `.github/` 与 `rust/`，`formal_math/` 树哈希 `a7c1a20dd711915efb854765a2e85b43693e20cc` 与 `formal_lab/` 树哈希 `452fd12acf6df7cdeef19d4c85caa07f25afd11f` 与出题基线逐字节相同）
- 提交头 SHA：`0d69c9c69b407d7f9a2eb91fc92493d8f68b5121`
- 变更文件（共 4 个）：`formal_lab/ChanLab/Proved/Mined2634b/BreakCore.lean`、`formal_lab/ChanLab/Proved/Mined2634b/BreakLeavingAndContainment.lean`、`formal_lab/ChanLab/Proved/Mined2634b/BreakAdjacentCenters.lean`、`formal_lab/ledger.jsonl`

### 起始磁盘余量（`df -h`）

Mac 宿主机：
```text
/dev/disk3s5         926Gi    824Gi    58Gi    94%   /System/Volumes/Data
/dev/disk7s1         931Gi    910Gi    21Gi    98%   /Volumes/AgentStorage
OrbStack:/OrbStack   113Gi     58Gi    55Gi    52%   /Users/silencehan/OrbStack
```

OrbStack Linux（ubuntu）：
```text
/dev/vdb1            113G      59G     55G     52%   /
mac                  932G     911G     21G     98%   /Volumes
```

## 二、重跑出题读数（`sm.py mine --len 3..8`）

- 命令：`python3 -I formal_lab/tools/sm.py mine --len 3..8 --out /var/tmp/fm-pre-2634-prove-b2/mine-out`（`LEAN_NUM_THREADS=4`，内置并发上限 4）
- 序型总数（3..8 段）：`22 + 102 + 562 + 3618 + 26586 + 219798 = 250,688`
- 对象总数（3..8 段）：`66 + 408 + 2810 + 21708 + 186102 + 1758384 = 1,969,478`
- 属性数：86（其中已背书 58），文字数：172
- 候选总数：4735（蕴含 4678，等价 57；其中已背书候选 2155，探针 `exact?` 命中 4 条）
- 等价类数：32
- 规范形数：规范蕴含 490，规范规则 517
- 基总数：106，分列：等价式 27，单前件蕴含 44，双前件蕴含 35
- 耗时：对象建表 228.132 s，挖矿约简 1.937 s，探针 60.455 s

### `always.json` 读数

- 总计 12 条，其中 `qualified = true` 共 12 条，`qualified = false` 共 0 条：
  - 相邻段无缺口（未背书，8 条）：`!GapUp1+0..3`、`!GapDown1+0..3`
  - 相邻三段窗口不发生分离（已背书，2 条）：`!SeparatedUp+0`、`!SeparatedDown+0`
  - 三段中枢不会被紧接一段直接破坏（已背书，2 条）：`!Break3Up+0`、`!Break3Down+0`

## 三、挑选清单与去重说明

1. **去重比对方式**：提取第一批 `formal_lab/ChanLab/Proved/Mined2634/*.lean` 中全部 68 条 `sm_*` 命题定义体（`:=` 之后折叠空白），与本批 `Candidates.lean` 中 106 条基的定义体逐字比对（同时复核名字完全一一对应）。
2. **挑选前后条数**：
   - 原始基：106 条（等价式 27，单前件 44，双前件 35）
   - 去掉已在 `Mined2634` 中的：48 条（等价式 8，单前件 24，双前件 16）
   - 去掉平移副本（偏移 +1 至 +3，只留最小偏移 +0）：19 条（全部为等价式，最小偏移 +0 版本均已在 `Mined2634` 中）
   - **本批挑出待证**：39 条（等价式 0，单前件 20，双前件 19，无 `shift_only` 条目）

### 去掉的 19 条平移副本清单

| 去掉的平移副本 | 偏移 | 对应最小偏移条目（已在 Mined2634） |
|---|---|---|
| `sm_iff_pSeed_p1_to_pWindow3_p1` | +1 | `sm_iff_pSeed_p0_to_pWindow3_p0` |
| `sm_iff_pSeed_p1_to_pTriple_p1` | +1 | `sm_iff_pSeed_p0_to_pTriple_p0` |
| `sm_iff_pSeed_p1_to_pEndOverlap_p1` | +1 | `sm_iff_pSeed_p0_to_pEndOverlap_p0` |
| `sm_iff_pSeed_p1_to_pExtRunGe3_p1` | +1 | `sm_iff_pSeed_p0_to_pExtRunGe3_p0` |
| `sm_iff_pSeed_p2_to_pWindow3_p2` | +2 | `sm_iff_pSeed_p0_to_pWindow3_p0` |
| `sm_iff_pSeed_p2_to_pTriple_p2` | +2 | `sm_iff_pSeed_p0_to_pTriple_p0` |
| `sm_iff_pSeed_p2_to_pEndOverlap_p2` | +2 | `sm_iff_pSeed_p0_to_pEndOverlap_p0` |
| `sm_iff_pSeed_p2_to_pExtRunGe3_p2` | +2 | `sm_iff_pSeed_p0_to_pExtRunGe3_p0` |
| `sm_iff_pSeed_p3_to_pWindow3_p3` | +3 | `sm_iff_pSeed_p0_to_pWindow3_p0` |
| `sm_iff_pSeed_p3_to_pTriple_p3` | +3 | `sm_iff_pSeed_p0_to_pTriple_p0` |
| `sm_iff_pSeed_p3_to_pEndOverlap_p3` | +3 | `sm_iff_pSeed_p0_to_pEndOverlap_p0` |
| `sm_iff_pSeed_p3_to_pExtRunGe3_p3` | +3 | `sm_iff_pSeed_p0_to_pExtRunGe3_p0` |
| `sm_iff_pExtendsWith_p1_to_pExtRunGe4_p1` | +1 | `sm_iff_pExtendsWith_p0_to_pExtRunGe4_p0` |
| `sm_iff_pExtendsWith_p2_to_pExtRunGe4_p2` | +2 | `sm_iff_pExtendsWith_p0_to_pExtRunGe4_p0` |
| `sm_iff_pExtendsWith_p3_to_pExtRunGe4_p3` | +3 | `sm_iff_pExtendsWith_p0_to_pExtRunGe4_p0` |
| `sm_iff_pLeavesDown_p1_to_pGapDown2_p2` | +1 | `sm_iff_pLeavesDown_p0_to_pGapDown2_p1` |
| `sm_iff_pLeavesUp_p1_to_pGapUp2_p2` | +1 | `sm_iff_pLeavesUp_p0_to_pGapUp2_p1` |
| `sm_iff_pLeavesDown_p2_to_pGapDown2_p3` | +2 | `sm_iff_pLeavesDown_p0_to_pGapDown2_p1` |
| `sm_iff_pLeavesUp_p2_to_pGapUp2_p3` | +2 | `sm_iff_pLeavesUp_p0_to_pGapUp2_p1` |

## 四、各状态汇总与逐条结果表

- 挑出待证：39 条
- 已证：39 条（全部第一轮证出）
- 已否证：0 条
- 未证出：0 条
- 其中主干已有：1 条（`sm_implies_pBreakW7Down_p0_to_nBreakW7Up_p0`，对应 `Chan.Proofs.CenterBasics.departureIndex?_up_down_exclusive`）
- 其中研究库已有：0 条
- 共享公开辅助引理：14 条（与 39 条候选合计新增台账 53 行，研究库台账由 176 行增至 229 行）

### 39 条待证候选逐条结果

| 序号 | 候选名 | 入库文件 | 结果 | 主干或研究库是否已有 | 证明约几行 | 第几轮 |
|---:|---|---|---|---|---:|---:|
| 1 | `sm_implies_nExtendsWith_p0_to_nBreakW7Down_p0` | `BreakCore.lean` | 已证 | 否 | 9 | 1 |
| 2 | `sm_implies_pBreakW7Down_p0_to_nBreakW7Up_p0` | `BreakCore.lean` | 已证 | 主干已有：`Chan.Proofs.CenterBasics.departureIndex?_up_down_exclusive` | 10 | 1 |
| 3 | `sm_implies_pBreakW7Down_p0_to_nExpansionUp_p0` | `BreakAdjacentCenters.lean` | 已证 | 否 | 36 | 1 |
| 4 | `sm_implies_pBreakW7Down_p0_to_nExtRunGe7_p0` | `BreakCore.lean` | 已证 | 否 | 13 | 1 |
| 5 | `sm_implies_pBreakW7Down_p0_to_nLeavesUp_p1` | `BreakLeavingAndContainment.lean` | 已证 | 否 | 21 | 1 |
| 6 | `sm_implies_pBreakW7Down_p0_to_nLeavesUp_p2` | `BreakLeavingAndContainment.lean` | 已证 | 否 | 28 | 1 |
| 7 | `sm_implies_pBreakW7Down_p0_to_nLeavesUp_p3` | `BreakLeavingAndContainment.lean` | 已证 | 否 | 17 | 1 |
| 8 | `sm_implies_nContains1_p3_to_nBreak4Down_p0` | `BreakLeavingAndContainment.lean` | 已证 | 否 | 16 | 1 |
| 9 | `sm_implies_nExtendsWith_p0_to_nBreak4Down_p0` | `BreakCore.lean` | 已证 | 否 | 9 | 1 |
| 10 | `sm_implies_nUp_p0_to_nBreak4Down_p0` | `BreakCore.lean` | 已证 | 否 | 17 | 1 |
| 11 | `sm_implies_pBreak4Down_p0_to_nExtRunGe5_p0` | `BreakCore.lean` | 已证 | 否 | 10 | 1 |
| 12 | `sm_implies_nExpansionDown_p0_to_nBreak4Down_p0` | `BreakAdjacentCenters.lean` | 已证 | 否 | 22 | 1 |
| 13 | `sm_implies_pBreak4Down_p0_to_nBreak5Down_p0` | `BreakCore.lean` | 已证 | 否 | 9 | 1 |
| 14 | `sm_implies_pBreak4Down_p0_to_nBreak5Up_p0` | `BreakCore.lean` | 已证 | 否 | 9 | 1 |
| 15 | `sm_implies_nExtRunGe5_p0_to_nBreak5Down_p0` | `BreakCore.lean` | 已证 | 否 | 12 | 1 |
| 16 | `sm_implies_nUp_p0_to_nBreak5Up_p0` | `BreakCore.lean` | 已证 | 否 | 18 | 1 |
| 17 | `sm_implies_pBreak5Down_p0_to_nCoresOverlap_p0` | `BreakAdjacentCenters.lean` | 已证 | 否 | 11 | 1 |
| 18 | `sm_implies_pBreak5Down_p0_to_nExpansionUp_p0` | `BreakAdjacentCenters.lean` | 已证 | 否 | 23 | 1 |
| 19 | `sm_implies_nBreakW7Down_p0_to_nBreak4Down_p0` | `BreakCore.lean` | 已证 | 否 | 7 | 1 |
| 20 | `sm_implies_nBreakW7Down_p0_to_nBreak5Down_p0` | `BreakCore.lean` | 已证 | 否 | 7 | 1 |
| 21 | `sm_implies_nBreak4Down_p0_and_nGapDown2_p0_to_nLeavesDown_p1` | `BreakLeavingAndContainment.lean` | 已证 | 否 | 39 | 1 |
| 22 | `sm_implies_nExpansionDown_p0_and_nLeavesDown_p2_to_nBreak5Down_p0` | `BreakAdjacentCenters.lean` | 已证 | 否 | 47 | 1 |
| 23 | `sm_implies_nBreakW7Down_p0_and_nLeavesDown_p0_to_nExpansionDown_p0` | `BreakAdjacentCenters.lean` | 已证 | 否 | 53 | 1 |
| 24 | `sm_implies_nBreak4Down_p0_and_nUp_p1_to_nExpansionDown_p0` | `BreakAdjacentCenters.lean` | 已证 | 否 | 45 | 1 |
| 25 | `sm_implies_nBreak5Down_p0_and_nUp_p0_to_nBreakW7Down_p0` | `BreakCore.lean` | 已证 | 否 | 22 | 1 |
| 26 | `sm_implies_nExtendsWith_p1_and_nLeavesDown_p1_to_nBreak4Down_p0` | `BreakLeavingAndContainment.lean` | 已证 | 否 | 22 | 1 |
| 27 | `sm_implies_nBreak4Down_p0_and_nExtRunGe5_p0_to_nBreakW7Down_p0` | `BreakCore.lean` | 已证 | 否 | 19 | 1 |
| 28 | `sm_implies_nBreak4Down_p0_and_nExtendsWith_p2_to_nExpansionDown_p0` | `BreakAdjacentCenters.lean` | 已证 | 否 | 51 | 1 |
| 29 | `sm_implies_nExtendsWith_p2_and_nLeavesDown_p1_to_nBreak4Down_p0` | `BreakLeavingAndContainment.lean` | 已证 | 否 | 42 | 1 |
| 30 | `sm_implies_nExtendsWith_p2_and_nLeavesDown_p2_to_nBreak5Down_p0` | `BreakLeavingAndContainment.lean` | 已证 | 否 | 26 | 1 |
| 31 | `sm_implies_nExtendsWith_p1_and_nLeavesDown_p0_to_nLeavesDown_p2` | `BreakLeavingAndContainment.lean` | 已证 | 否 | 36 | 1 |
| 32 | `sm_implies_nExtendsWith_p3_and_nLeavesDown_p2_to_nBreak5Down_p0` | `BreakLeavingAndContainment.lean` | 已证 | 否 | 40 | 1 |
| 33 | `sm_implies_nExtendsWith_p3_and_nLeavesDown_p3_to_nBreak4Down_p0` | `BreakLeavingAndContainment.lean` | 已证 | 否 | 20 | 1 |
| 34 | `sm_implies_nBreak4Down_p0_and_pContains1_p1_to_nExpansionDown_p0` | `BreakAdjacentCenters.lean` | 已证 | 否 | 15 | 1 |
| 35 | `sm_implies_nBreak5Down_p0_and_pExtRunGe5_p0_to_nLeavesDown_p2` | `BreakLeavingAndContainment.lean` | 已证 | 否 | 9 | 1 |
| 36 | `sm_implies_nBreak5Down_p0_and_pExtendsWith_p0_to_nLeavesDown_p2` | `BreakLeavingAndContainment.lean` | 已证 | 否 | 30 | 1 |
| 37 | `sm_implies_nBreak5Down_p0_and_nSeed_p3_to_nBreakW7Down_p0` | `BreakCore.lean` | 已证 | 否 | 24 | 1 |
| 38 | `sm_implies_nBreak5Down_p0_and_pExpansionDown_p0_to_nExtRunGe5_p0` | `BreakAdjacentCenters.lean` | 已证 | 否 | 42 | 1 |
| 39 | `sm_implies_nContains2_p3_and_pBreak5Down_p0_to_nContains1_p3` | `BreakLeavingAndContainment.lean` | 已证 | 否 | 18 | 1 |

### 14 条公开辅助引理清单

| 辅助引理全名 | 所在文件 | 作用 |
|---|---|---|
| `ChanLab.Mined2634b.window?_take_eq` | `BreakCore.lean` | 截断不越过右端点时中枢窗口不变 |
| `ChanLab.Mined2634b.window?_core_eq_window3` | `BreakCore.lean` | 同起点延伸窗口与三段成核窗口同核 |
| `ChanLab.Mined2634b.window?_eq_some_of_extRun_le` | `BreakCore.lean` | 固定长度延伸窗口存在等价于前若干段依次触核 |
| `ChanLab.Mined2634b.zigzag_not_thirdShapeAt_stop` | `BreakCore.lean` | 共端折线上第三类事件离开段不会落在跳空位 c.stop |
| `ChanLab.Mined2634b.zigzag_departure_down_iff` | `BreakCore.lean` | 共端折线上中枢向下破坏的充要刻画 |
| `ChanLab.Mined2634b.zigzag_departure_up_iff` | `BreakCore.lean` | 共端折线上中枢向上破坏的充要刻画 |
| `ChanLab.Mined2634b.break5Up_iff` | `BreakCore.lean` | 5 段中枢向上破坏的等价刻画 |
| `ChanLab.Mined2634b.break4Down_iff` | `BreakCore.lean` | 4 段中枢向下破坏的等价刻画 |
| `ChanLab.Mined2634b.break5Down_iff` | `BreakCore.lean` | 5 段中枢向下破坏的等价刻画 |
| `ChanLab.Mined2634b.breakW7Down_iff` | `BreakCore.lean` | 7 段窗口最大同核中枢向下破坏的三分等价刻画 |
| `ChanLab.Mined2634b.break4Down_imp_seed3` | `BreakCore.lean` | 4 段中枢向下破坏必推出偏移 +3 处成核 |
| `ChanLab.Mined2634b.leavesUp_props` | `BreakLeavingAndContainment.lean` | 三段枢向上离开推出第二段向下与间隔向上缺口 |
| `ChanLab.Mined2634b.leavesDown_props` | `BreakLeavingAndContainment.lean` | 三段枢向下离开推出第二段向上与间隔向下缺口 |
| `ChanLab.Mined2634b.not_leavesDown_imp_le` | `BreakLeavingAndContainment.lean` | 三段枢不向下离开推出间隔两段无向下缺口 |

## 五、不可证报告

无。本批 39 条候选在第一轮内全部证出，无已否证条目，无未决条目。

## 六、值得人看的不显然规律（缠论含义与固定窗口影响）

1. **7 段窗口破坏的三分完备性与奇偶/成核约束**（`sm_implies_nBreak5Down_p0_and_nUp_p0_to_nBreakW7Down_p0`、`sm_implies_nBreak5Down_p0_and_nSeed_p3_to_nBreakW7Down_p0` 及辅助引理 `zigzag_not_thirdShapeAt_stop`）：在共端交替折线上，第三类事件的离开段只能是中枢的末覆盖段，不可能落在紧随其后的跳空位，因此 7 段内的向下破坏严格等价于 4 段、5 段或 6 段破坏三者之一；进一步若首段向下则只能是 5 段破坏，若偏移 +3 不成核则 4 段与 6 段破坏都不可发生。这组结论只涉及同一中枢的延伸与破坏，**不受「固定窗口」影响**。
2. **前枢无缺口叠加后一位向下离开必已触发 4 段破坏**（`sm_implies_nBreak4Down_p0_and_nGapDown2_p0_to_nLeavesDown_p1`）：只要第 0 段与第 2 段没有向下缺口，且偏移 +1 的三段枢在第 4 段向下离开，那么从第 0 段起必然成核、第 3 段必回触该核且第 4 段构成原中枢的 4 段向下第三类卖点。该规律刻画了相邻位移处离开事件与原中枢破坏的联动，**不受「固定窗口」影响**。
3. **前枢延伸叠加后两位向下离开必触发 5 段破坏**（`sm_implies_nBreak5Down_p0_and_pExtendsWith_p0_to_nLeavesDown_p2`）：只要前 3 段成核并由第 3 段触核延伸，同时偏移 +2 的三段枢在第 5 段向下离开，则第 4 段被迫触及原核，第 5 段直接构成原中枢的 5 段向下破坏。这说明在共端交替下无需单独验证第 4 段触核即可锁定 5 段破坏，**不受「固定窗口」影响**。
4. **不含破坏属性的纯几何链路规律**（`sm_implies_nExtendsWith_p1_and_nLeavesDown_p0_to_nLeavesDown_p2`）：若第 3 段未相对前枢向下离开，而偏移 +2 的三段枢在第 5 段向下离开，则中间偏移 +1 的三段枢必能成核并由第 4 段触核延伸。它在局部离开与延伸之间建立了跨两位的桥接约束，**不受「固定窗口」影响**。
5. **固定窗口下向下扩展与中枢破坏的双向绑定**（`sm_implies_nExpansionDown_p0_to_nBreak4Down_p0` 与 `sm_implies_nBreakW7Down_p0_and_nLeavesDown_p0_to_nExpansionDown_p0`）：前一条说明 4 段向下破坏必推出相邻两枢构成向下扩展，后一条说明在连接段（第 3 段）未先向下离开时，相邻两枢构成向下扩展也必在 7 段内发生向下破坏（4 段或 5 段破坏）。**受「固定窗口」影响**：属性表里的后枢机械地从位置 i+3 起切三段，把连接用的离开段吞入后枢，不符合缠论规范走势分解，因此「扩展而不分离」以及扩展与破坏的紧绑定部分来自该切片方式，不可当作缠论规范分解下的两枢关系定理。

## 七、自查命令与退出码

| 自查项 | 命令 | 关键输出 | 退出码 |
|---|---|---|---:|
| 逐字核对陈述体 | `python3 -I /var/tmp/fm-pre-2634-prove-b2/verify_defs.py` | `VERBATIM_CHECK_OK`（39 条折叠空白后与 `Candidates.lean` 逐字相同） | 0 |
| 入库写回台账 | `python3 -I formal_lab/tools/lab.py admit` | `LAB GREEN OK 229` | 0 |
| 原台账 176 行无改动核对 | 自写比对脚本（见下文） | `LEDGER_CHECK_OK`（176 行逐字节不变，新增 53 行全部 `pure=True`，公理仅含标准三条） | 0 |
| 入库复查（提交后头 `0d69c9c6`） | `python3 -I formal_lab/tools/lab.py admit --check` | `LAB GREEN OK 229` | 0 |
| 研究库夹具自测 | `python3 -I formal_lab/tools/lab.py selftest` | `LAB SELFTEST GREEN 45/45` | 0 |
| 主线严格构建（无重编） | `cd formal_math && LEAN_NUM_THREADS=4 MATHLIB_NO_CACHE_ON_UPDATE=1 lake build --wfail` | `Build completed successfully (3966 jobs)`（Replayed 无重编） | 0 |
| 预检（追平基线 `c5edd1da` 至头 `0d69c9c6`） | `python3 -I formal_math/verification/precheck/precheck.py "$PWD" c5edd1da13a58932c78adb0fca6781171224bede 0d69c9c69b407d7f9a2eb91fc92493d8f68b5121 lab/mined-2634-b2` | `PRECHECK GREEN OK 0d69c9c69b407d7f9a2eb91fc92493d8f68b5121 role=-` | 0 |

## 八、出题产物与分片清单

产物保存在 `/Volumes/AgentStorage/fm/tmp/fm-pre-2634-prove-b2/mine-out/`（所有文件均不超过 1 MiB）：
- `summary.json`（767 B）、`always.json`（1,820 B）、`classes.json`（6,034 B）、`Candidates.lean`（46,089 B）
- `basis.txt`（由 `basis.jsonl` 改扩展名，91,670 B）
- `candidates_part01.txt` 至 `candidates_part06.txt`（由 4.6 MiB 的 `candidates.jsonl` 按行分片为 6 片，每片不超过 900 KiB）
- `objects_tsv.sha256`（51 MiB 的 `objects.tsv` 体积超限且非镜像扩展名，改为记录 SHA-256 与字节数）

## 九、观察

1. **第一批与第二批基的变化**：第一批 68 条中有 48 条留在第二批 106 条基里，其余 20 条未进入新基。其中 9 条是恒真等价式（`!SeparatedDown+0` 与相邻段无缺口一族），因 #2665 工具卫生修复被移入 `always.json`；另外 11 条在加入中枢破坏属性后被新基里更基础的破坏规律推出（例如 `sm_implies_nExpansionDown_p0_and_nGapDown2_p0_to_nLeavesDown_p1` 现可由 `sm_implies_nBreak4Down_p0_and_nGapDown2_p0_to_nLeavesDown_p1` 与 `sm_implies_nExpansionDown_p0_to_nBreak4Down_p0` 推出）。
2. **为何本批 39 条全部为真且无反例**：这 39 条的最大声明窗口为 7 段（不超过 8 段穷举界），且所涉全部谓词在共端折线上仅依赖窗口内的段方向与端点相对序，天然保序不变；因此 3..8 段全序型空间无反例等价于对任意长度和任意线性序皆成立。
3. **`Break3Up` / `Break3Down` 恒假的统一解释**：`always.json` 里新出现的 `!Break3Up+0` 与 `!Break3Down+0` 和本批证明中核心引理 `zigzag_not_thirdShapeAt_stop` 同源。在共端交替折线上，离开段不能落在跳空位 `c.stop`，只能是末覆盖段 `c.stop - 1`，而三段中枢的末覆盖段不满足离开段下标不少于 `start + 3` 的时序门，故恒假。
4. **`lab.py admit` 对顶层 `private theorem` 的处理**：首次运行 `admit` 发现工具会检查模块环境中的顶层 `_private.*` 声明并报 `LEDGER_MISSING`。据此将本批所有模块级辅助引理改为 `public section` 下的公开定理（共 14 条，全部 `pure: true`）并按规范登记进台账，避免 `_private.*` 名字污染台账。
5. **推送前主干追平**：提交前 `origin/main` 新增了仅改动 `.github/` 与 `rust/` 的提交 `c5edd1da13a58932c78adb0fca6781171224bede`。核验 `formal_math/` 与 `formal_lab/` 树哈希与 `b05f70278e2e1afe508620018a7a15783fcc2e8e` 完全一致后，将分支直接基于 `c5edd1da13a58932c78adb0fca6781171224bede` 线性提交并重跑了 `admit --check` 与 `precheck.py`。
