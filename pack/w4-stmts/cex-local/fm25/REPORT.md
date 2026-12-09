# FM-25（#2708）陈述草稿反例先行核验报告

核验工位：非作者（Claude Opus 5.5，SafeCode 本机），票键 `fm25`。日期 2026-12-09。

## 一、输入、环境与摘要核对

| 对象 | 位置 | SHA-256 | 核对 |
| --- | --- | --- | --- |
| 任务书 | `/home/workspace/fm/tmp-work/w4/briefs-b5/CEX-FM-25.md` | `619d3adc…218c23a` | 一致 |
| 本机环境覆盖 | `/home/workspace/fm/tmp-work/w4/briefs-b5/LOCAL-ENV.md` | `4d5fea47…2358fd` | 一致 |
| 陈述草稿 | `640664c5af67:pack/w4-stmts/draft/Fm25Stmts.lean` | `68e8ea8c…f75` | 一致 |
| 见证草稿 | `640664c5af67:pack/w4-stmts/draft/Fm25Witnesses.lean` | `c3624b9f…816d` | 一致 |
| 起草报告 | `92faea2562:pre-research/fm-pre-w4-draft-fm25/REPORT.md` | 已通读 | 待核对象 |

- Lean 工作副本 `/home/workspace/fm/tmp-work/w4/rev-src/formal_math`（与主干 `8852fec33e` 逐文件相同），全部 Lean 运行走 `lk.sh` 包装脚本，草稿放 `Scratch/fm25/`，收尾已删。
- `df -h /`：`/dev/sda3` 479G，已用 452G，可用 28G（95%）。
- 只用只读 git 命令读主控工作树；未写主控工作树，未评论任何 issue 或 PR，未推送。

## 二、类型检查、内核重跑与公理

| 文件 | 结果 | 日志 |
| --- | --- | --- |
| 原陈述 33 条 | 退出码 0，恰 33 条 `declaration uses 'sorry'`，零报错 | `logs/check_stmts.log` |
| 原见证 16 条 | 退出码 0；16 条 `#print axioms` 均为 `[propext, Classical.choice, Quot.sound]`，无 `sorryAx` | `logs/check_witnesses.log` |
| 修订陈述（原 33 条加追加 3 条与 2 个辅助定义） | 退出码 0，恰 36 条 sorry 警告 | `logs/check_stmts_rev.log` |
| 修订见证（18 条） | 退出码 0，零警告；新增与改动的定理均无 `sorryAx` | `logs/check_witnesses_rev.log` |

禁用构造扫描（`native_decide`、`axiom`、`unsafe`、`implemented_by`、`set_option`）：原件与修订件均零命中。

宇宙（第 7 点）：`#check` 实测 `@secondStrength? : {P : Type} → …`、`@isSecondBuy : {P : Type} → …`；`firstPoint`、`constructionOutcome?`、`rhythmAt?`、`IsDualDecomp` 均为 `{P : Type u_1}`（`logs/probe_rfl.log` 末尾）。起草方说法属实：原因是 `secondStrength?` 的 `Option` do 块把 `Seg P` 与 `SecondStrength : Type` 绑在同一单子宇宙里。其余陈述写 `{P : Type u}` 不会在证明阶段出问题：它们不碰二类点，镜像陈述用的 `OrderDual P` 与 `P` 同宇宙；凡涉及 `secondStrength?` 的陈述都已显式写 `{P : Type}`，`OverlapAndDisjointness` 节里节变量 `P : Type u` 被各定理自带的 `{P : Type}` 遮蔽，未被引入，类型检查已证实。

## 三、穷举与实算

Python 忠实模型 `scripts/model.py` 逐行对照主干 `Center.lean`、`TrendType.lean`、`Phase.lean`、`Points.lean`、`Rhythm.lean`；先用起草方全部见证输入校准（`scripts/calibrate.py`，`logs/calibrate.log`），阶段读数、一买、二买三档、旧枢三买、盘整与非背驰反例逐项与内核结论一致。

`scripts/enum_stmts.py`（`logs/enum_stmts.log`，共 10 分钟）：

- 穷举域 A：诚实折线价值 0..3、段数 0..5；每条折线上全部按时间不交的成核窗口子集（至多 2 枢）、全部与中枢相容的切点表（至多 3 个切点，完成块须过 `Finished` 全部约束含 `accounted`）、全部观察起点、深度 0 与 1，力度常真与常假：1,073,442 个合法分解。
- 随机域 B：字段乱填但合法的段（起笔方向随机、端价在包络内随机、首尾不共端）与诚实折线各半，段数 0..13，正深度收笔方向随机，力度随机表：19,818 个合法分解。
- 定向域 C：下跌或上涨趋势模板加随机扰动，30% 样本起笔方向乱填：308,834 个合法分解（专为一类、二类、最强档前提命中）。
- 每个样本跑全部切点 0..len+2 与两侧，含空段表、单段、越界切点。

结果：33 条陈述全部零反例。前提命中数（节选）：`firstPoint_implies_structure_and_judge` 10,602；`secondStrength_some_implies_firstPoint` 2,595（三档分布 最强 682、次强 1,490、较弱 423）；`secondStrength_strongest_implies_departure_ge_seed_add_three` 与 `strongest_not_same_center_thirdAt` 各 682；`thirdPoint_implies_thirdAt` 75,053；四条 `is*Third*_implies_thirdAt` 各 1.6 万至 2.1 万；`secondStrength_buy_sell_disjoint` 2,925；镜像六条各 1,331 万至 6,300 万次比较；其余见日志。每条带前提的陈述前提都可满足（命中数大于 0），草稿见证另给了内核实例。

平凡战术探针（`logs/probe_*.log`，汇总 `logs/probe_summary.tsv`）：33 条陈述对 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop` 各单独一试，没有一条被任何一个战术一步证完（`simp` 多为「made no progress」，`decide` 因量化无法判定）。无空洞信号。

## 四、逐条表（原陈述 33 条）

结论栏：冻＝可冻结；改＝须改；删＝须删。「穷举」指第三节域 A 至 C 合计，前提命中数见日志。

| # | 声明 | 票面项 | 穷举 | 意思与前提 | 结论 |
| --- | --- | --- | --- | --- | --- |
| 1 | `recent_spec` | 8a | 0 反例 | 读数缺省为 `none` 时无前提可用，不空洞 | 冻 |
| 2 | `recent_mono` | 8a | 0 | 同上 | 冻 |
| 3 | `prices?_isSome_iff` | 8a | 0 | 无前提 | 冻 |
| 4 | `prices?_eq_some_spec` | 8a | 0 | 端价界来自 `DirectedEndpoints.bound` 与 `Seg` 不变式 | 冻 |
| 5 | `phaseAt_isSome_iff` | 8a | 0 | 越界分支 `none` 被等价式两边同时覆盖，非靠缺省 | 冻 |
| 6 | `phaseAt_origin` | 8a | 0 | 真；读数在起点总是中阴，是 `recent` 过滤的直接后果 | 冻 |
| 7 | `cut_zero_no_signal` | 8a（起草方另挂 7） | 0 | 作为分解不变量成立；作为第 7 项的反例理由只是定义伪影，见第五节 | 冻（改挂 8a） |
| 8 | `thirdPoint_implies_thirdAt` | 1 | 0 | 与票面第 1 项同义且更强 | 冻 |
| 9–12 | `isThirdBuy/Sell`、`isPseudoThirdBuy/Sell_implies_thirdAt` | 1 | 0 | 同上 | 冻 |
| 13 | `thirdPoint_depth_partition` | 1、6a | 0 | 单层深度分界，不是票面第 6 项本体（跨级别），起草方已如实说明 | 冻 |
| 14 | `firstPoint_implies_structure_and_judge` | 2 | 0（命中 10,602） | 逐项对照 `firstPoint` 定义体：`connector.dir = side.flip` 由 `closing = side.flip` 与 `connector.dir = closing` 合得；`8 ≤ cut` 由两枢各三段、连接至少一段、末枢后至少一段且 `b.first ≥ 0` 推出 | 冻 |
| 15 | `secondStrength_some_implies_firstPoint` | 3、10b | 0 | `3 ≤ cut` 被 `10 ≤ cut` 蕴含，属冗余合取，不阻断 | 冻 |
| 16–17 | `isSecondBuy_implies_isFirstBuy`、`isSecondSell_implies_isFirstSell` | 3 | 0 | 第 3 项核心已由主干逆否形式覆盖，见第六节 | 冻 |
| 18 | `secondStrength_strongest_implies_departure_ge_seed_add_three` | 4 | 0（命中 682） | 见第七节 | 冻 |
| 19–25 | 七条同分解同切点互斥 | 5a | 0 | 与主干三条合起来覆盖四类点两两互斥及各类买卖互斥 | 冻 |
| 26 | `strongest_not_same_center_thirdAt` | 5b | 0（命中 682） | 真；但它只说「同枢不重合」，票面「重合关系」的正面内容另需一般定理，见第八节追加 | 冻 |
| 27–31 | 三类点、类三类点、确认震荡点镜像 | 起草方挂 8b | 0 | 陈述成立；但票面 8b 指 017:66 买点定律的跨级改正版，这五条是单层买卖镜像，不是 8b 本体，建议改挂「分解不变量与对称性」 | 冻（改挂） |
| 32 | `constructionOutcome?_mirror` | 8b、8c | 0 | `hj` 前提与主干 `firstPoint_mirror` 同形，可满足 | 冻 |
| 33 | `rhythmAt?_mirror` | 8b、8c | 0 | 两侧对调后 `rhythmAt?` 五个分支逐一对应，模型中 3,150 万次比较零差 | 冻 |

见证 16 条：

| 见证 | 内核 | 名字与文档串是否相符 | 结论 |
| --- | --- | --- | --- |
| `phase_non_monotone_osc_dep_osc` | 过 | 相符，见第九节 | 冻 |
| `strongest_dual_view_third_buy_coincide` | 过 | 相符 | 冻 |
| `completeness_structural_consolidation_counterexample` | 过 | 字面成立；只在「固定账本」读法下是反例，见第五节 | 冻（附读法说明） |
| `completeness_structural_nondiv_trend_counterexample` | 过 | 不符：名字称结构版完备性反例，实际只在观察起点 8、真实力度下无信号；结构版下终点 8 是一卖，换起点 0 是震荡卖 | 改（替换为 `nondiv_trend_end_reading_sensitive`） |
| `same_rule_two_decomps_opposite_thirdSell` | 过 | 文档串说得宽：两份都由 `openStage` 造、切点表 `[0]`、无完成块，`noCapRule` 不参与合法性；第二份只记 `[3,6)`，漏记可成核的段 0 至 2（一旦带完成块即过不了 `accounted`，Python 实算 `ledger_ok = False`） | 改（文档串修正，另追加加强版） |
| `fm82_bottom_views_opposite_thirdSell_at_9` | 过 | 相符 | 冻 |
| `v4_vs_v1_min_length_ten` | 过 | 「理论最小段数」依赖尚未证明的陈述 15；版本一价门只写成字面不等式 `¬ (14 ≤ 13)`，不是调用版本一谓词。不阻断，建议文档串写明 | 冻（附说明） |
| `premise_witness_*` 四条 | 过 | 相符；手给输入都在 `def` 名与文档串里写明来源 | 冻 |
| `fixture_*` 五条 | 过 | 相符，见第十节 | 冻 |

## 五、第 7 项（完备性的结构版）：读法与实算

### 1. 起草方的两条反例各靠什么成立

- **起点 0**：`cut_zero_no_signal` 对一切分解成立，所以任何以 0 开头的完成块，起点都无信号。这是定义伪影：0 是数据起点，不是任何前一走势类型的终点，所有谓词都要回看历史段。按这个读法，命题对几乎一切非空分解都假，不携带内容。
- **非背驰趋势终点 8**：只在两处选择同时取窄时成立。力度判定取常真（结构版）时，`isFirstSell nonDivTrendStage constTrueJudge 8 = true`；同一账本换观察起点 0 时，即使不看力度，终点 8 也是震荡卖点（末段 `[18, 28]` 触第二枢核下沿 18）。两条都已在内核核过（`nondiv_trend_end_reading_sensitive`）。起草方自己在其报告第八节第 3 条也记了后一现象，但见证只取观察起点 8。
- **盘整终点 4**：在「同一账本，任取观察起点，任取力度」下真无信号（起草方见证已把起点 0..4 与常真力度都核过；常真对一类、二类是极大元，因为力度只在 `any` 里正向出现）。但同段表、同规则、同深度、同块跨度 `[0, 4)` 的另一合法账本（中枢取段 1 至 3，核 `[13, 15]`，仍分类为盘整）在终点 4 报震荡买点（`consolidation_end_signal_in_alt_ledger`，内核过）。所以它只是「固定账本」读法下的反例。

### 2. 读法空间的穷举（`scripts/item7.py`、`scripts/item7_trend.py`）

域：诚实折线价值 0..3、段数 1..7，全部合法分解（至多 2 枢，至多 3 个切点，`Finished` 约束全查）；R2 列在段数 1..6 上对同段表的全部合法分解（深度 0/1、收笔取诚实或全上或全下、全部观察起点）取并集。「走势类型」＝`classifyTrend` 有值的完成块。

| 读法 | 说明 | 实例 | 为假 |
| --- | --- | --- | --- |
| R0 | 起草方读法，含起点 0，观察起点取块终点，力度常假 | 3,359,664 | 3,359,664（全假，起点 0 伪影） |
| R0' | R0 加任取观察起点 | 3,359,664 | 1,722,436 |
| R1 | 同账本，任取观察起点，力度取存在，去掉 0 与分解首切点 | 2,189,112 | 611,184 |
| R1 起点 | 其中起点 | 509,280 | 443,780 |
| R1 终点 | 其中终点 | 1,679,832 | 167,404 |
| R1t | 只看趋势块（段数到 7） | 216 | 28 |
| R1b | R1 再把通用谓词「突破后回试」（区间取最近中枢核，四种开关）算进谓词族 | 2,189,112 | 596,838 |
| R1r | R1 但力度取常假 | 2,189,112 | 611,184 |
| R2 终点（段数到 6） | 同段表任取合法分解 | 225,928 | 2,756 |
| R2 终点，仅严格交替段 | 同上，段起笔严格交替 | 62,732 | 24 |

定向趋势样本（段数 8 至 14，20,000 条折线，27,563 个合法趋势块，`logs/item7_trend.log`）：R1t 为假 5,097；其中「规整收尾」（末枢后至少一段、末段与趋势同向且终价越过末枢核）5,392 例里仍有 1,139 例为假，主因是主干 `classifyTrend` 接受两枢紧邻的趋势，而 `firstPoint` 要求两枢之间至少一个连接段（`prev.stop < z.start`），这类趋势在任何力度下都没有一类点。

### 3. 判断

- 起草方的结论「命题在现行声明下为假」成立，但两条反例的理由不稳：起点 0 是伪影；非背驰趋势反例只因力度与观察起点都取窄；盘整反例只因账本固定。
- 本工位认为最贴近票面的读法是 **R1**：走势类型取同一分解的完成块中 `classifyTrend` 有值者；起点与终点取 `b.first` 与 `b.stop`，去掉数据起点与分解首切点；「落在谓词族之一」读成同一账本下某个观察起点、某个力度判定（结构版不看力度）使该切点是一、二、三（含类三类）或中枢震荡点之一。理由：走势类型是相对分解定义的（057:40 的多义性），换账本等于换了走势类型；观察起点是阶段观察参数而非结构（`Rhythm.lean` 文档串即如此用 `reorigin?`）；「结构版」意味着剥去力度；中枢震荡点按 B-13 与 #2628 B-13 判例必须算入。
- R1 下命题为假，反例就是起草方的盘整块终点 4（其见证已覆盖全部观察起点与常真力度）。即使放宽到 R2（任取同段表合法分解，最宽的读法），终点也仍有反例：严格交替折线 `[0, 1, 0, 3, 2]` 上以 `[0, 3)` 为唯一中枢的盘整块 `[0, 4)`，终点 4 处段 2 向上离开、段 3 回试不回核（按原文是三买），但离开段是成核第三段，过不了 `thirdAt` 的时序门（`z.start + 3 ≤ k`），段表上又没有别的可成核窗口。结论：第 7 项在一切检查过的读法下都为假，入反例；应按「现行声明下为假」登记，并在票面写明所取读法。
- 起草方的陈述 `cut_zero_no_signal` 保留为 8a 不变量；两条读法的签名见第八节，作为第 7 项的正式结论陈述。

## 六、第 1 点：「主干已有」与「覆盖不全」

先说明：任务书称起草方把 5a 判为主干完整覆盖，但起草报告第二节表 5a 行写的是「覆盖不全」并新增 7 条；本工位按报告原文核。

| 项 | 起草方判断 | 核对 |
| --- | --- | --- |
| 5a | 覆盖不全；主干有 `DirectionReadersCoupling.firstPoint_oscillation_disjoint`（:52）、`oscillation_buy_sell_disjoint`（:65）、`firstPoint_buy_sell_disjoint`（:87），`SecondPointCandidatesAgreement` 三条只管候选族 `secondPointCore`/`secondPointWith` | 属实。主干三条是 `*With` 读取器形，经 `firstPointWith_main_eq`、`oscillationPointWith_main_eq` 落到主线；候选族三条不涉主线 `secondStrength?`。新增 7 条与主干 3 条合起来恰覆盖 {一、二、三、震荡} 两两互斥与各类买卖互斥，无遗漏。`CenterBasics.thirdAt_up_down_exclusive`（:537）可作 `thirdPoint_buy_sell_disjoint` 的引理 |
| 8c | 完整覆盖，60 条 | 属实。`RhythmBasics.lean` 公开定理 17 条、`RhythmTimelineBasics.lean` 43 条（私有另有 7 与 31），清单行号逐条对上；含单步转移律 `rhythm_step`、中间态吸收 `rhythm_middle_absorbing`、全时间轴 `rhythmTimeline_latestPoint_step`。缺的只有买卖镜像，已由陈述 32、33 补 |
| 10c | 完整覆盖 | 属实。`Fm82BottomThirdSell.thirdSellThenNonBreakingSecondBuy`（:29）在同段表旧视角切点 9 报 `isThirdSell = true`、新视角切点 8 一买与切点 10 次强二买，字面层 `literalSeparationFromHistory` 同在 |
| 2 | 部分覆盖 | 属实。`firstPoint_implies_completedTurnNoDiv`（:45）等三条只导出无力度的结构锚，不含 `judge = true` 与 `closingDir?`、`prices?`、`firstExit` 细节 |
| 3 | 部分覆盖 | 判断偏保守。`SecondPointCandidatesDefs.main_none_of_not_firstPoint`（:456）是「二类点蕴含前两段一类点」的逆否，对 `Bool` 只差一步换位，票面第 3 项的核心意思主干已有；新陈述 15 至 17 加的是 `10 ≤ cut` 等附加界，可冻结，但证明与票面对账时应直接引用主干这一条 |

「主干已有」不属实的行：无。

## 七、第 3 点：第 4 项下标

- 票面第 4 项出自附录第四节「最强档蕴含离开段下标不小于成核起点加 3」，对应 `Center.thirdAt` 的时序门 `z.start + 3 ≤ k`（文档串「离开段至少是成核后的第四段」）。最强档在旧枢视角里扮演离开段的是反弹段，下标 `cut - 2`；成核起点是原末枢 `z = d.recent 0 (cut - 2)` 的 `z.start`。所以 `z.start + 3 ≤ cut - 2` 与票面是同一件事。它直接来自 `recent` 的过滤条件，平凡但不空洞（前提可满足，命中 682 例）。
- `z.stop < cut - 2` 也成立，但理由与起草方写法略有出入：`respectsCuts` 与 `accounts` 只给出 `recent 0 (cut - 2)` 恰是一类点完成块的末枢且 `z.stop ≤ cut - 2`；严格不等号来自 `firstPoint` 自带的 `z.stop < cut`（末枢之后至少一段，即趋势末段 c）。两条合取都对，682 例零反例。
- 后果：反弹段下标 `cut - 2` 严格大于 `z.stop`，而 `thirdAt` 只认 `z.stop - 1` 与 `z.stop` 两个离开位置，所以同一账本原末枢上 `thirdAt` 必假（陈述 26）。

## 八、第 4 点：二三合一，及建议追加的签名

陈述 26 与见证 `strongest_dual_view_third_buy_coincide` 核对无误（模型复算：新视角切点 8 一买、切点 10 最强档、原末枢 `[4,7)` 核 `[18,19]`、`thirdAt .up 8 = false`；旧枢延伸 `[4,9)` 同核，切点 10 `isThirdBuy = true`）。101:28 原文「第二类买点刚好构成原来下跌的最后一个中枢开始的震荡走势的第三类买点」，说的正是把末枢延伸到反弹段的那一视角，起草方的双视角读法对。但现有两条只给「同枢不重合」的一般定理和「双视角重合」的一个实例，票面「三类点的重合关系」的正面一般形缺。建议追加（已写入 `Fm25Stmts.rev.lean`，过类型检查）：

```lean
theorem strongest_thirdPoint_on_extended_view {P : Type} [LinearOrder P]
    (d d' : Decomposition P) (judge : StrengthJudge P) (side : Dir) (cut : Nat)
    (z z' : Center P) (c rebound test : Seg P)
    (h : secondStrength? d judge side cut = some .strongest)
    (hz : d.recent 0 (cut - 2) = some z)
    (hsteps : d'.steps = d.steps)
    (hz' : d'.recent d'.origin cut = some z')
    (hstart : z'.start = z.start) (hstop : z'.stop + 1 = cut)
    (hc : d.steps[cut - 3]? = some c) (hr : d.steps[cut - 2]? = some rebound)
    (ht : d.steps[cut - 1]? = some test)
    (hcr : c.exit = rebound.entry) (hrt : rebound.exit = test.entry) :
    thirdPoint d' side cut = true
```

证明要点：`z'` 与 `z` 同起点、同段表，前三段相同故核相同；`k = cut - 2 = z'.stop - 1` 过位置门，`z.start + 3 ≤ cut - 2` 过时序门；最强档给出回试整段越过核沿，共端条件 `hrt` 推出反弹段越过核沿；`hcr` 让反弹入口价落在段 `cut - 3` 的包络内，从而落在 `thirdGeometry` 的前序凸包内；切点 `cut` 处回试不触核故为离开，切点 `cut - 2` 处仍在 `z'` 覆盖内故为震荡。实算（`scripts/two_three.py`，`logs/two_three.log`）：40,000 条定向折线、352 个最强档实例，其中 126 例末枢可延伸到反弹段，126 例结论全真；末枢不可延伸时前提不满足。两个共端前提在诚实折线上恒真。去掉 `hrt` 时，字段乱填的段可以让反弹段包络触核却不越过核沿、回试段整体在核上方，`thirdBuyEvent` 的「离开段越过核沿」即失败；去掉 `hcr` 时反弹入口价可落在前序凸包外。这两点是按定义推出的，未单独实算。

第 7 项的两条签名（同文件，过类型检查）：

```lean
def StructuralCompletenessR1 {P : Type} [LinearOrder P] (d : Decomposition P) : Prop :=
  ∀ b ∈ d.ledger.completed, classifyTrend b ≠ none →
    ∀ e, (e = b.first ∨ e = b.stop) → d.marks.head? ≠ some e →
      ∃ o d', d.reorigin? o = some d' ∧ ∃ (judge : StrengthJudge P) (side : Dir),
        firstPoint d' judge side e = true ∨ (secondStrength? d' judge side e).isSome = true ∨
        thirdPoint d' side e = true ∨ oscillationPoint d' side e = true

theorem structuralCompletenessR1_false :
    ∃ d : Decomposition ℤ, ¬ StructuralCompletenessR1 d

def StructuralCompletenessR2 {P : Type} [LinearOrder P] (d : Decomposition P) : Prop :=
  ∀ b ∈ d.ledger.completed, classifyTrend b ≠ none →
    ∃ d' : Decomposition P, d'.steps = d.steps ∧ ∃ (judge : StrengthJudge P) (side : Dir),
      firstPoint d' judge side b.stop = true ∨ (secondStrength? d' judge side b.stop).isSome = true ∨
      thirdPoint d' side b.stop = true ∨ oscillationPoint d' side b.stop = true

theorem structuralCompletenessR2_false :
    ∃ d : Decomposition ℤ, ¬ StructuralCompletenessR2 d
```

R1 的见证可直接取起草方的盘整块（价改整数）；R2 的见证取 `[0, 1, 0, 3, 2]`。两条都需要对任意力度判定与任意账本论证，不能 `decide`，交证明阶段。

## 九、第 5 点：第 9 项与第 10a 项见证

- 第 9 项：价列 `[0, 1, 0, 3, 2, 3, 0]` 生成 6 段，中枢取段 0 至 2，核 `[0, 1]`；切点 0..7 的 `phaseAt` 读数为 中阴、中阴、中阴、震荡、离开、离开、震荡、`none`，模型复算一致。票面要求的「切点 3、4、6 依次震荡、离开、震荡」成立；切点 4 段 3 包络 `[2, 3]` 不触核，切点 6 段 5 包络 `[0, 3]` 触核。附录的 `0→1→0→3→2→3→0` 是价列而非阶段编号，起草方读对。
- 第 10a 项：两份分解同段表、同深度 1、同观察起点 0，在 StageLedger 类型意义下都合法，切点 7 三卖一真一假，模型复算一致。但 (1) 两份都无完成块，块规则 `noCapRule` 不参与合法性，「同规则」只是名义上同；(2) 第二份只记 `[3, 6)`，漏记可成核的段 0 至 2，若要求它覆盖成核窗口（任何完成块都要求）就不合法。已追加加强版 `same_rule_two_decomps_opposite_thirdSell_full`：第二账本记 `[0, 3)` 与 `[3, 6)` 两枢，切点 7 读数为震荡，三卖仍为假，内核过；并修正原见证文档串。另核：`completesUncapped oppThirdSellSteps 0 7` 内核判为假，所以用 `noCapRule` 给这两份分解加完成块 `[0, 7)` 行不通，「同规则带完成块」的版本需另找段表，记为观察。

## 十、第 6 点：账本夹具（第 12 项）

- 五组夹具都是 Lean 中构造出来的 `Decomposition` 或 `DivFrame`，`StageLedger` 的 `validMarks`、`legal`、`aligned`、`chronological`、`actual`、`respectsCuts`、`accounts` 都是证明字段，文件过内核即已满足；`DivFrame` 的 `observed`、`chronological`、`boundary` 同理。
- 覆盖：中阴无枢、单枢双向震荡（含确认版）、二买三档、趋势背驰帧（下跌，买侧）、盘整背驰帧（开放尾段）。阶段回跳、三买三卖与类三类由其它见证的分解覆盖。缺口（观察，不阻断）：没有上涨趋势背驰帧（卖侧 `DivFrame`）；没有两个以上完成块的账本；没有深度 0 的完成块账本；所有夹具的原始价格序列即段端点（每段一根），面积、斜率类力度会退化；没有跨级别（区间套）夹具，而 FM-41 的 M17 含区间套。
- FM-41 能直接用的是夹具 4 与 5（已是 `DivFrame`）；夹具 1 至 3 只是 `Decomposition`，要 FM-41 用还需补 `observed` 与原始价格绑定。
- 6b、8b 登记为形状未定的理由：基本属实。`Decomposition.ofTowerStage?` 对每个深度各收一个独立 `certify`，主干没有约束相邻两层账本（中枢、完成块、起点）互相对应的结构；`StrengthJudge` 是单层黑盒。但「缺跨层信号接口」一条偏重：段的 `source` 跨度已给出跨层坐标，035:34 的级别定理（大级别买卖点必是次级别以下某级别的买卖点）可以写成对塔、对低层存在某个合格账本的存在式，只是其真假依赖于账本的存在而非现有约束。建议登记时附这个候选形状。8b 指 017:66 跨级买点定律，受 #2597 约束的说明属实；陈述 27 至 31 是单层镜像，不是 8b 本体（见第四节）。

## 十一、阻断与替换

对 33 条陈述：无反例、无不可满足前提、无类型错误；没有须改或须删的陈述。三处只需改挂票面项（7 改挂 8a，27 至 31 改挂对称性组），不改签名。

对见证（与票面意思不符）：

1. `completeness_structural_nondiv_trend_counterexample` 替换为（已在 `Fm25Witnesses.rev.lean`，内核过，无 `sorryAx`）：

```lean
def nonDivTrendStage0 : Decomposition ℚ := (nonDivTrendStage.reorigin? 0).get (by decide +kernel)

theorem nondiv_trend_end_reading_sensitive :
    classifyTrend nonDivTrendFinished = some .uptrend ∧
    nonDivTrendFinished.stop = 8 ∧
    nonDivTrendJudge nonDivTrendStage nonDivTrendC2 3 7 = false ∧
    anySignalAt nonDivTrendStage nonDivTrendJudge 8 = false ∧
    isFirstSell nonDivTrendStage constTrueJudge 8 = true ∧
    isOscillationSell nonDivTrendStage0 8 = true
```

2. `same_rule_two_decomps_opposite_thirdSell`：签名不变，文档串改为写明两份都无完成块、块规则不参与、第二份漏记 `[0, 3)`；另追加 `same_rule_two_decomps_opposite_thirdSell_full`（签名见修订文件）。

建议追加 4 条：陈述 3 条（`strongest_thirdPoint_on_extended_view`；`structuralCompletenessR1_false` 附定义 `StructuralCompletenessR1`；`structuralCompletenessR2_false` 附定义 `StructuralCompletenessR2`），见证 1 条（`consolidation_end_signal_in_alt_ledger`）。`same_rule_two_decomps_opposite_thirdSell_full` 算作第 2 条改动的一部分，不另计。

计数：原 49 条（陈述 33、见证 16）中可冻结 47、须改 2、须删 0；建议追加 4。

## 十二、观察

1. 主干缝隙：`classifyTrend` 接受两枢紧邻（无连接段）的趋势，`firstPoint` 却要求 `prev.stop < z.start`，这类合法趋势块在任何力度下都没有一类点。定向样本 5,392 例规整收尾里有 1,139 例在 R1t 下无信号，逐例归因未做。手核首例 `[30, 34, 26, 33, 20, 21, 19, 21, 16, 17, 14]` 切点 10：同一折线上合法下跌趋势账本有四种，中枢取 `[0,3)` 加 `[4,8)` 或 `[5,8)` 时（取常真力度）有一买；取 `[0,4)` 加 `[4,8)`（两枢紧邻）时无一买；取 `[0,4)` 加 `[5,8)` 时唯一的连接段 4 向上，与收笔方向不符，也无一买。所以成因有两种：两枢紧邻，或连接段方向不对。不改声明，建议在本票登记。
2. 主干缝隙：`thirdAt` 的时序门使「离开段是成核第三段」的形态（如 `[0, 1, 0, 3, 2]`）永远不是三类点，按 054:24「如果前面 d1>g2，那 g2 就是第三类卖点了」原文可能是三类点。这是 R2 反例的成因，属声明层取舍，登记即可。
3. 二三合一只能跨账本成立（同账本原末枢必不重合），这一点应写进第 5 项结论，避免证明阶段在同一分解上找重合。
4. `secondStrength_some_implies_firstPoint` 的 `3 ≤ cut` 合取冗余，可留可删。
5. 起草报告把陈述 27 至 31 记作 8b 内容，与票面 8b（017:66 跨级买点定律）不是一回事；冻结说明里应改挂。
6. 任务书对起草方 5a 判断的转述与起草报告原文不一致（报告写「覆盖不全」），本报告按原文核。
7. 穷举界：域 A 段数到 5、价值 0..3，至多 2 枢、3 个切点；第 7 项穷举段数到 7（R2 到 6）。二类点前提至少要 10 段，只由定向与随机域覆盖，不是穷举。

## 十三、文件清单与摘要

见回复正文末尾的 SHA-256 列表（`sha256sum` 实测）。
