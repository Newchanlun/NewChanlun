Refs #2558

本 PR 完成票 #2558「做法」的第一步，将 `formalization.yaml` 中目标审核状态为已否证的七组（B-2、B-3、B-9、B-23、B-36、B-38、B-42）对应的十一个 `Chan.Audit.Literal` 字面命题的否定证明入库。

## 放置位置与角色依据

选定路径：`formal_math/Chan/Audit/Math/LiteralRefutations.lean`，角色：`audit`（分支前缀 `audit/`）。依据如下：

1. 静态预检路径规则（`formal_math/verification/precheck/precheck.py:36-37`）：`ROLES[b"audit"]` 明确允许改动 `Chan/Audit/Math/`、`Chan/Audit/Separation/`、`Chan/Audit/Cases/` 与 `ChanTest/`。
2. 声明锁范围（`formal_math/verification/auditor/Auditor/EnvGates.lean:32-33`）：`lockedMod` 覆盖 `Chan.Defs`、`Chan.Hypotheses`、`Chan.Audit.Literal` 与 `ChanChallenge`，不含 `Chan.Audit.Math`，因此在 `Chan/Audit/Math/` 新增文件对 `statement-lock.json` 零差分。
3. 导入边规则（`formal_math/verification/runner/run.py:2496-2540`）：`Chan.Audit.Math.*` 归属 `AUDIT_LANES` 内的 `Chan.Audit` 道，允许导入 `Chan.Audit.Literal.*`，同时受锁模块不得反向导入未受锁模块。
4. 构建注册方式（`formal_math/lakefile.toml`）：`Chan` 库使用 `globs = ["Chan.*"]`，无需改动 `Chan.lean` 或 `lakefile.toml`。
5. 主干先例：PR #2455（提交 `8c4a89464e`）以 `audit` 角色新增 `formal_math/Chan/Audit/Separation/CenterChoice.lean`，采用 `module` 头、`public import` 与 `@[expose] public section`，本文件沿用相同结构。

## 十一条否定定理清单

| 字面命题（前缀 `Chan.Audit.Literal.`） | 台账组 | 主干路径与定理名 | 见证满足的前提与违反的结论 | 公理 |
| :--- | :--- | :--- | :--- | :--- |
| `b2_reply019ConnectedThreeAlwaysOverlapLiteral` | B-2 | `formal_math/Chan/Audit/Math/LiteralRefutations.lean` / `Chan.Audit.Math.LiteralRefutations.refute_b2_reply019ConnectedThreeAlwaysOverlapLiteral` | 见证 `10 -> 20 -> 0 -> 5` 满足 `b2_connectedAltTriple`（非退化端点极值、方向交替、首尾衔接），违反 `b2_tripleCommonOverlap`（`max 10 0 0 = 10 > 5 = min 20 20 5`）。 | 无 |
| `b2_reply019NoBoundaryOnlyOverlapLiteral` | B-2 | `formal_math/Chan/Audit/Math/LiteralRefutations.lean` / `Chan.Audit.Math.LiteralRefutations.refute_b2_reply019NoBoundaryOnlyOverlapLiteral` | 见证 `10 -> 20 -> 0 -> 10` 满足 `b2_connectedAltTriple`（闭交为单点 `10`），违反严格正宽度交集结论 `b2_tripleStrictOverlap`（`10 < 10` 不成立）。 | 无 |
| `b2_lesson67SameUpSegAlwaysOverlapsLiteral` | B-2 | `formal_math/Chan/Audit/Math/LiteralRefutations.lean` / `Chan.Audit.Math.LiteralRefutations.refute_b2_lesson67SameUpSegAlwaysOverlapsLiteral` | 见证 7 笔序列 `0 -> 10 -> 4 -> 12 -> 1 -> 3 -> 2 -> 15`（`segLen = 7`、`k = 1`）满足 `b2_lesson67SameUpSegAdjacentPair`（合法交替向上线段且此前无破坏截断），违反索引 2 与 4 处相邻向上笔 `[4, 12]` 与 `[1, 3]` 有重合的结论（`4 ≤ 3` 不成立）。 | `[propext]` |
| `b3_literalThirdDisjointFromOscillation` | B-3 | `formal_math/Chan/Audit/Math/LiteralRefutations.lean` / `Chan.Audit.Math.LiteralRefutations.refute_b3_literalThirdDisjointFromOscillation` | 见证中枢核 `[10, 20]`、段列 `[(up, 15 -> 30), (down, 30 -> 20)]`、下标 `0` 满足 `b3_thirdBuyAtLiteral`（有效首次向上离开且回试低点 `20 ≥ 20`），但该回试段同时满足 `b3_touchesCenterOscillation`，违反互斥结论 `¬ b3_touchesCenterOscillation`。 | `[propext]` |
| `b9_standardizedStrokeSegsAlwaysConnectedLiteral` | B-9 | `formal_math/Chan/Audit/Math/LiteralRefutations.lean` / `Chan.Audit.Math.LiteralRefutations.refute_b9_standardizedStrokeSegsAlwaysConnectedLiteral` | 见证 `d1 = .up`、`st1 = [0->15, 15->10, 10->16]`、`st2 = [16->8, 8->20, 20->6]`、`confirmTail = []` 满足 `b9_adjacentDestroyedSegPair`（两段各自合法、内部无提前破坏且后段确认破坏前段），违反独立标准化后连接相等结论（`16 = 20` 不成立）。 | `[propext]` |
| `b9_standardizedAlwaysConnectedLiteral` | B-9 | `formal_math/Chan/Audit/Math/LiteralRefutations.lean` / `Chan.Audit.Math.LiteralRefutations.refute_b9_standardizedAlwaysConnectedLiteral` | 见证 `s1 = (up, 0->16, [0,16])` 与 `s2 = (down, 16->6, [6,20])` 满足 `b9_adjacentValidConnectedSegs`（各自合法、方向相反、原端相接于 `16`），违反独立标准化后连接相等结论（`16 = 20` 不成立）。 | 无 |
| `b23_unconditionalHigherCenterWithoutLivenessLiteral` | B-23 | `formal_math/Chan/Audit/Math/LiteralRefutations.lean` / `Chan.Audit.Math.LiteralRefutations.refute_b23_unconditionalHigherCenterWithoutLivenessLiteral` | 见证 `t1 = (up, [0,10])` 接无缺口 `.subWave` 初始连接与阶梯下移无穷三段中枢列 `b23CenterAt n`（`[dd, gg] = [-10(n+1)-5, -10(n+1)-1]`）满足 `b23_validPostCompletedDownTrendTrace`，违反结论：首中枢 `gg = -11 < 0 = t1.lo` 不与 `t1` 相交，且任意相邻两枢满足后枢 `gg <` 前枢 `dd`，不成立 `b23_hasOverlappingCenterPair`。 | `[propext, Classical.choice, Quot.sound]` |
| `b36_standAboveEdgeEnsuresPenBeforeFailureLiteral` | B-36 | `formal_math/Chan/Audit/Math/LiteralRefutations.lean` / `Chan.Audit.Math.LiteralRefutations.refute_b36_standAboveEdgeEnsuresPenBeforeFailureLiteral` | 见证底分型 `[10,20], [5,15], [8,18]`、确认段 `[[21,30]]`、破底段 `[[0,25]]` 满足 `b36_closedPostStandFailureTraceBool = true`（无包含底分型完整、确认段满足站稳标准 `21 > 20` 且未破底、后续首次跌破 `5`），但截断至首次破底并去掉前三根仅余两根 K 线，违反存在不共用顶分型结论 `b6_containsTopFractal (...) = true`。 | `[propext]` |
| `b38_centerTheorem2ExhaustiveLiteral` | B-38 | `formal_math/Chan/Audit/Math/LiteralRefutations.lean` / `Chan.Audit.Math.LiteralRefutations.refute_b38_centerTheorem2ExhaustiveLiteral` | 见证轨迹 `b38TraceLiteral`（前枢 `[10,10,20,20]` 经 `10->30` 与后枢三段 `30->20->25->18` 得 `[18,20,25,30]`）满足 `b38_validLiteralDestructionChain`（无缺口连续、同向 `Z` 段重算四指标、满足含等号字面第三类买点破坏），但因 `c2.zd = 20 = c1.zg`，违反三分支析取结论（下跌、上涨、高级别三分支均不成立）。 | `[propext]` |
| `b38_centerTheorem2ExhaustiveSameLevelDecompLiteral` | B-38 | `formal_math/Chan/Audit/Math/LiteralRefutations.lean` / `Chan.Audit.Math.LiteralRefutations.refute_b38_centerTheorem2ExhaustiveSameLevelDecompLiteral` | 见证轨迹 `b38TraceSameLevel`（前后两中枢四指标均为 `[10,10,20,20]`、`bridgeSegs = []` 六段直连）满足 `b38_validSameLevelDecompChain`，违反三分支析取结论（两核心重合，三分支均不成立）。 | `[propext]` |
| `b42_penProofCasesPartitionLiteral` | B-42 | `formal_math/Chan/Audit/Math/LiteralRefutations.lean` / `Chan.Audit.Math.LiteralRefutations.refute_b42_penProofCasesPartitionLiteral` | 该命题对任意整数对无附加前提；见证 `(0, 1)` 处 `0 > 1` 与 `0 ≥ 1` 均为假，违反穷尽性结论（另在 `(1, 0)` 处两者同真，亦不互斥）。 | 无 |

## 适用范围限定

每条否定结论仅说明对应的字面形式化在所给见证上不成立，按 #2323 收口盘点报告第 5 节明确限定如下：

- B-2：三个命题是三件不同的事（相连三段必有闭交、不能仅触边、同段相邻向上笔必重合），各自的否定互不替代，也不否定附加充分价格条件（如 `b2_upTripleNoBreakPriorLow`）后的重合结论。
- B-3：否定的是同一首次离开与回试位置上含等号字面第三类买卖点与触及即震荡的互斥断言，不涉及主线严格不触核定义下的第三类事件。
- B-9：否定的是真实笔序列破坏载体与抽象段载体经 `b9_standardizeSegLiteral` 独立标准化后的连通断言，不是主线 `.main` 分段会断链。
- B-23：否定的是不带活性前提的无条件命题，不否定带活性前提后的高一级中枢结论。
- B-36：否定的是本项目所选因果站稳标准（截断至首次破底）下的闭合命题，不构成对原文各种「有效站稳」读法的反驳。
- B-38：两个命题各对应一种连续链（含等号字面破坏连续链、允许盘整衔接的同级别分解连续链），严格无缺口破坏的正向边界命题 `b38_centerTheorem2ExhaustiveStrictGaplessBoundary` 不在否定之列。
- B-42：否定的是 `b42_penProofCase1Literal` 与 `b42_penProofCase2Literal` 互斥且穷尽划分的局部命题，不替同条其他勘误作证。

## 七步闸门与静态核查结果

在独立检出（基线 `74f4d38f7e3ded7075ea71effb9f2c0ef46e5e47`，头提交 `9a751ee77ed0c32deed87ce4ae31a03659e2ed72`，分支 `audit/2558-literal-refutations`）上，于 OrbStack Ubuntu 中以 `python3 -I formal_math/verification/runner/run.py` 实跑完整七步闸门，总退出码 `0`，末行 `FM RESULT GREEN 七步全绿`：

1. `precheck`：GREEN（0.5s，`role=audit`）
2. `fetch`：GREEN（7.1s，受信 840 个文件，内容 83 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树）
3. `auditor`：GREEN（5.0s，`fm_audit` sha256 `f77bbec2275b612ee38f98d91f4c0e1a9cfc9f928c9cad94a716202badb11369`）
4. `headers`：GREEN（0.1s，83 个文件头）
5. `shape`：GREEN（113.1s，83 个文件分 23 组库导入，2842 条命令，115 个派生目标类节点；传递闭包 3423 个模块；1759 个外部模块通过 Lake 只读缓存核验）
6. `build`：GREEN（51.0s，83 个模块均有产物，`.lake` 项合乎形状表）
7. `env`：GREEN（6.8s，83 个模块，3562 条锁行）

附加核查：
- `statement-lock.json` 零差分（未改动 `Chan/Audit/Literal/`、`statement-lock.json`、`formalization.yaml`、`HISTORY.md`、`Chan/Defs/`、`Chan/Hypotheses/`、`formal_math/verification/` 及 `rust/`）。
- 零 `sorry`、零 `native_decide`、零自定义公理（11 条定理逐个 `#print axioms`：4 条无公理，6 条 `[propext]`，1 条 `[propext, Classical.choice, Quot.sound]`）。

## 未做事项

按任务边界，票 #2558 的第二步（在 `Chan/Audit/Literal/PenAndSegment.lean` 补两条字面命题并更新语句锁）与第三步（更新 `formalization.yaml` 与 `HISTORY.md` 台账状态）不在本 PR 范围内，另行以 `decl` 角色 PR 安排。

作者模型：gemini-4-neon。
