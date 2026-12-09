# FM-24（#2695）陈述草稿反例先行核验报告

核验工位：Claude Opus 5.5（非作者，独立进程）。起草方：`gemini-4-neon`。本报告不采用起草方结论，所有判断来自下文的重读定义、穷举与内核实算。

## 一、输入、基线与环境

- 任务书 `pack/w4-stmts/briefs/CEX-FM-24.md`（提交 `2eb20aeaf035088df38ed4bbce8478149e98f9bc`），SHA-256 `c3ef61bf4eaa389c9f5aa4b73f6f87092a1a974760b23c952395fc38585fed7b`，核对一致。本机环境说明 `/home/workspace/fm/tmp-work/w4/briefs-b4/LOCAL-ENV.md` 覆盖任务书里关于 Mac、OrbStack、挂载和镜像同步的条款。
- 草稿（提交 `41624b532a9866fc1f4cd33afa6a537b23679ac3`）：
  - `Fm24Stmts.lean`：SHA-256 `9a623006ce01a82e9e1c336a449df33593799b069044b2f3e8338da8d6006a73`，核对一致。
  - `Fm24Witnesses.lean`：SHA-256 `8667e7da06962026ea25c4029c898526286203cba37ba51782d111ec835582e2`，核对一致。
  - 两份原件按原样存为本目录的 `Fm24Stmts.orig.lean` 和 `Fm24Witnesses.orig.lean`。
- 起草报告：提交 `441e764b4484b9a85cebd051759566d8af799473` 的 `pre-research/fm-pre-w4-draft-fm24/REPORT.md`，已通读。
- 基线：主干 `df15b54b2ff28dc41614e80c141cd0f662aa8b10`。Lean 工作副本为 `/home/workspace/fm/tmp-work/w4/rev-src/formal_math`，全部经 `lk.sh` 调用（断网、依赖只读、全机 Lean 锁）。
- 磁盘：`df -h /` 得 `/dev/sda3 479G 443G 36G 93%`（开工时）、`442G 38G`（收尾时）。
- 票面：`gh issue view 2695` 正文与第一条评论（立项草稿说明）已读。另读了总计划 `FM-MASTER-PLAN-v2.md`（SHA-256 `051c25e6…c48447b`）第 476 至 479 行的 M9 卡片与第 97 行的 B-23 行，以及附录 `w2-2296-plan-appendix.md`（SHA-256 `881a1cc7…633292`）第 51、95 行。

## 二、类型检查、内核与禁用构造

| 文件 | 命令 | 结果 | 日志 |
|---|---|---|---|
| `Fm24Stmts.lean` | `lake env lean Scratch/fm24/Fm24Stmts.lean` | rc=0，只有 25 条 `declaration uses sorry` 警告，无其他诊断 | `stmts.check.log` |
| `Fm24Witnesses.lean` | `lake env lean Scratch/fm24/Fm24Witnesses.lean` | rc=0，无诊断 | `witnesses.check.log` |
| 见证与 B-23 公理 | `WitAxioms.lean`：在见证文件末尾追加 17 条 `#print axioms`，加 `refute_b23_…` 的 `#print axioms` 与 `#check` | 17 条见证只依赖 `[propext]` 或 `[propext, Quot.sound]`，无 `sorryAx`；`refute_b23_unconditionalHigherCenterWithoutLivenessLiteral : ¬Chan.Audit.Literal.b23_unconditionalHigherCenterWithoutLivenessLiteral`，依赖 `[propext, Classical.choice, Quot.sound]` | `witness_axioms.log` |

两份草稿中均未出现 `native_decide`、`axiom`、`unsafe`、`implemented_by` 和 `set_option`，也没有破折号。`finishedDual` 的各证明字段无 `sorry`，随 `Fm24Stmts.lean` 一并过了类型检查。

## 三、穷举

### 3.1 模型

`model.py` 按主干定义逐条复刻了 `seedBounds`、`CanSeedCenter`、`window?`、`core`、`zSegs`、`zZone.hull`、`Finished`（`bounded`、`inside`、`ordered`、`accounted`）、`classifyTrend`、`dualSeg`、`Center.dual`、`relPos`、`expandsWith`、`BlockRule.coarsen` 的值域、`thirdShapeAt`、`firstShapeIndex?`、`thirdAt`、`departureIndex?`、`TrendFormingProspect`、`AltSeq` 与 `Zigzag`。段只保留方向与值域两项，`entry`、`exit`、`source` 不进入任何被核的读数。

块的枚举方式：取每个 `first < stop ≤ n`，再枚举其中所有两两时间不交的合法中枢窗口子集（包括带 `more` 延伸的窗口），按 `accounted` 过滤。这样得到的是全部合法 `Finished`，包括零中枢块、外缘相触块、首尾留有空段的块，以及首段方向任意的中枢。

### 3.2 界与实例数（`exhaust.py`，日志 `exhaust.log`）

| 组 | 域 | 段列数 | 合法 `Finished` 数 | 反例 |
|---|---|---|---|---|
| A 一般段列（方向任意，含退化区间） | 价位 {0,1,2}，长度 0 到 6，全部 | 3,257,437 | 88,400,476 | 0 |
| B 一般段列 | 价位 {0..3}，长度 0 到 4，全部 | 168,421 | 1,739,492 | 0 |
| C `AltSeq` | 价位 {0..3} 长度 5、6；价位 {0,1,2} 长度 7，全部 | 2,759,872 | 82,110,532 | 0 |
| D `Zigzag`（允许平段） | 价位 {0..4} 长度 1 到 7；价位 {0..3} 长度 8，全部 | 114,996 | 8,682,878 | 0 |
| E 随机一般段列 | 价位 {0..5}，长度 7、8、9、10 各 6000 条，种子 20261209 | 24,000 | 1,788,975 | 0 |
| 合计 | | 6,324,726 | 182,722,353 | 0 |

各条陈述在穷举中前提成立的实例数如下（合计，均无反例）：

- T6（相邻外缘重叠）：3,064,781
- T7（方向混杂）：12，全部来自 E 组长度 10。三枢最少要 9 段，已被内核见证 `finMixed9` 补足。
- T11（趋势）：69,455，其中跨度恰为 6 的有 43,761；`AltSeq` 上跨度恰为 6 的有 16,993。
- T12（`Zigzag` 趋势）：5,898，跨度恰为 7 的有 2,896。`Zigzag` 长度 1 到 6 的趋势块数为 0。
- T13（`TrendFormingProspect = true`）：在 385,849,476 次求值中为真 41,444 次，其中恰取 `z.start + 6` 的有 32,596 次。
- T21（有值）：85,240,309，跨度恰为 3 的有 11,866,438。
- T22（存在 `i ≥ b.stop` 可成核）：11,532,974。
- T25（`expandsWith`）：1,253,669。
- T20：右侧为真 5,134,964 次，为假 1,189,762 次，两侧逐条相等。
- T15/T16：所有块在对偶后分类都等于原分类取对偶，且对偶中枢在对偶段列上都是合法窗口，即 `finishedDual` 合法，数值上与 Lean 侧的类型检查一致。
- T19：对每个中枢窗口、两种方向、`atCut ∈ [0, n+2]` 逐点相等。另外试了把中枢起点平移一位，以及零个、两个中枢的表，均无反例。

### 3.3 三段与三连续块（`exhaust2.py`，日志 `exhaust2.log`）

- T14：三个枚举值全部成立。
- T23：价位 {0..4} 上全部 3375 组区间三元组，前提成立 1737 组，0 反例。单独去掉 `h12` 有 294 个反例，单独去掉 `h23` 也有 294 个，所以两条前提各自都是必要的。
- T24：价位 {0..3} 长度 3 到 7、价位 {0,1,2} 长度 8 到 9 的全部 `Zigzag` 上的全部三连续块，共 3,118,134 组，0 反例。
  - 去掉 `Zigzag` 前提、改用带缺口的 `AltSeq` 时，3125 组中有 830 组反例。例如四段 `[0,0],[0,0],[1,1],[0,0]` 切成 `(0,2,3,4)`：第一与第三块值域重叠，但第二块与两侧都不重叠，所以不成核。可见 `Zigzag` 前提必要。
  - 另有自检 4710 次：任意 `[f,t)` 都存在合法 `Finished`，因此 `b1`、`b2`、`b3` 这三个绑定不会让前提落空。

## 四、平凡战术探针（`Probe.lean`、`probe.log`、`probe_summary.log`）

把 25 条陈述各自换成 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop` 中的一个，逐一单独试，共 150 个 `example`；运行时加了 `-DmaxErrors=100000`，这只影响探针文件，不涉及交付件。没有任何一个战术能一步证完任何一条陈述，所以没有发现空洞陈述。

`aesop` 失败时只报 warning，汇总脚本把它也计为失败。首轮运行因为错误数撞到默认上限（100）而提前退出，后 8 条显示成了假通过；第二轮已排除这一问题。

## 五、逐条结论

表中「阻断」只看四项：有反例、前提不可满足、与票面意思不符、类型检查不过。

| # | 陈述 | 票项 | 穷举 | 前提可满足 | 与票面 | 探针 | 结论 |
|---|---|---|---|---|---|---|---|
| 1 | `classifyTrend_eq_consolidation_iff` | 1 | 0 反例 | 无前提 | 符 | 无 | 可冻结 |
| 2 | `classifyTrend_eq_uptrend_iff` | 1 | 0 | 无前提 | 符；文档串写明「不约束成核三段方向」，与附录难点栏一致 | 无 | 可冻结 |
| 3 | `classifyTrend_eq_downtrend_iff` | 1 | 0 | 无前提 | 符。定义里先判上涨，但 `len ≥ 2` 时两条链不能同时成立，所以右侧不必写「非上涨」 | 无 | 可冻结 |
| 4 | `classifyTrend_isSome_iff` | 1 | 0 | 无前提 | 符 | 无 | 可冻结 |
| 5 | `classifyTrend_eq_none_iff` | 1 | 0 | 无前提 | 符；零中枢一支是显式写出的，不靠缺省值 | 无 | 可冻结 |
| 6 | `classifyTrend_eq_none_of_adjacent_overlaps` | 1 | 0 | 是（3,064,781；`finTouchHull6`） | 符，覆盖票面「相触」 | 无 | 可冻结 |
| 7 | `classifyTrend_eq_none_of_mixed_direction` | 1 | 0 | 是（12；`finMixed9`） | 符，覆盖票面「方向混杂」 | 无 | 可冻结 |
| 8 | `trendKind_clauses_pairwise_disjoint` | 2 | 0 | 无前提 | 符 | 无 | 可冻结 |
| 9 | `classifyTrend_existsUnique_of_isSome` | 2 | 0 | 是 | 符，但内容几乎平凡，见观察 6 | 无 | 可冻结 |
| 10 | `classifyTrend_trichotomy_of_isSome` | 2 | 0 | 是 | 符，同上 | 无 | 可冻结 |
| 11 | `trend_len_ge_six` | 3 | 0，6 紧 | 是 | 符，蕴含「至少五段」，差异来源见第六节第 4 点 | 无 | 可冻结 |
| 12 | `trend_len_ge_seven_of_zigzag` | 3 | 0，7 紧；含平段 | 是 | 符 | 无 | 可冻结 |
| 13 | `trendFormingProspect_atCut_ge_six` | 3 | 0，6 紧 | 是 | 前瞻谓词的附加下界，不在票面原话里，但不冲突 | 无 | 可冻结 |
| 14 | `trendKind_dual_dual` | 4 | 0 | 无前提 | 符 | 无 | 可冻结 |
| 15 | `classifyTrend_dual_of_centers` | 4 | 0 | 是（`finishedDual`） | 符；与主干两处私有引理签名逐字相同，见第六节第 1 点 | 无 | 可冻结 |
| 16 | `classifyTrend_finishedDual` | 4 | 0 | 无前提 | 符 | 无 | 可冻结 |
| 17 | `classifyTrend_finishedDual_uptrend_iff` | 4 | 0 | 无前提 | 符 | 无 | 可冻结 |
| 18 | `classifyTrend_finishedDual_downtrend_iff` | 4 | 0 | 无前提 | 符 | 无 | 可冻结 |
| 19 | `trendFormingProspect_dual` | 4 | 0 | 无前提 | 符 | 无 | 可冻结 |
| 20 | `finished_decomp_exists_iff` | 6 | 0 | 两侧都能取真也能取假 | 是分解定理一的有限版；证明可以只用盘整块，内容偏弱，见观察 3 | 无 | 可冻结 |
| 21 | `classifyTrend_isSome_imp_len_ge_three` | 6 | 0，3 紧 | 是 | 符，对应 017:56 分解定理二 | 无 | 可冻结 |
| 22 | `next_classified_block_exists_of_canSeed` | 6 | 0 | 是（11,532,974） | 是交替性弱版的有限条件版；结论只读 `b.stop` | 无 | 可冻结 |
| 23 | `three_segs_canSeed_iff_of_adjacent_overlaps` | 6 | 0 | 是（1737） | 符，两条前提各自必要 | 无 | 可冻结 |
| 24 | `three_consecutive_blocks_higher_center_iff_of_zigzag` | 6 | 0 | 是（3,118,134） | 符；`Zigzag` 前提必要；不要求块有分类，比卡片更一般，见观察 4 | 无 | 可冻结 |
| 25 | `classifyTrend_eq_none_of_adjacent_expandsWith` | 7 | 0 | 是（1,253,669） | 符，「波动区间」按 `zZone.hull` 读，与 `expandsWith` 一致 | 无 | 可冻结 |

合计：可冻结 25 条，须改 0 条，须删 0 条。

## 六、任务书各点的专项结论

### 1. 「主干已有」与「主干缺」

- **第 5 项属实。** `Chan.Audit.Math.LiteralRefutations.refute_b23_unconditionalHigherCenterWithoutLivenessLiteral`（`formal_math/Chan/Audit/Math/LiteralRefutations.lean:239`）的类型是 `¬ b23_unconditionalHigherCenterWithoutLivenessLiteral`。该字面命题见 `formal_math/Chan/Audit/Literal/SignalsAndLevels.lean:445`，说的正是「走势完成后，在没有活性前提的情况下必然出现大一级别中枢」，也就是 B-23 的无限命题。内核公理正常。差异如起草方所写：作用对象是审计字面类型，没有接到 `Finished`；台账 `formalization.yaml:1435` 的 `delivery_state` 仍是 `待证反例陈述`。
- **第 4 项属实。** `Chan/Proofs/DirectionReadersStructure.lean:309` 与 `Chan/Proofs/SecondPointCandidatesMirror.lean:126` 两处都是 `private theorem classifyTrend_dual`，签名与草稿第 15 条逐字相同。全仓没有公开的 `classifyTrend` 或 `TrendKind`、`TrendFormingProspect` 定理，也没有现成的 `Finished` 对偶构造。
- **第 7b 项，「主干缺」一说不属实，这是我的读法。** 总计划第 478 行的交替性指「一个走势类型完成后必有同级别的下一个」，即 043:20 说的至少同级。第 479 行的「交替性无前提加强版」，指去掉「第三个与第一个重叠」前提后断言大一级别中枢必然出现，即 099:30。第 97 行把 B-23 写成「完成后至少什么级别：弱版本作定理，无前提版本进审计」。所以 7b 要的反例正是 B-23 的否证证书，主干已经有了。
  - 起草方另给的两条 7b 见证都是真命题，但针对的是卡片没有说的两种加强：有限段列用尽后没有下一块，以及相邻块必异类。
  - 这一条不是对草稿的阻断，不需要新陈述，引用 `refute_b23_…` 即可。建议把两条见证的文档串改为「附带的有限版观察」，见观察 2。
- 其余各项「主干缺」的判断我按名字和读数两条路检索过（`grep "theorem.*classifyTrend|TrendKind|TrendFormingProspect"`），只命中上述两处私有引理，与起草方一致。

### 2. 第 1 项

- 读 `classifyTrend`（`TrendType.lean:46`）可以确认：它只读 `b.centers` 的长度和相邻 `zZone.hull` 的 `gapUp`、`gapDown`，不读块内任何段的方向与走势方向之间的关系。但它通过 `zSegs`（与 `z.a.dir` 同向的覆盖段）间接读到每个中枢内部的相对方向。
- 7 条充要与无值陈述在第三节的全部域上 0 反例。
- 「全向下成核仍判上涨」：`wit_all_down_seed_still_uptrend` 经内核核过，我在模型里也复算得 `uptrend`。陈述 2、3 的文档串写的是「只读 `zZone.hull`，不约束成核三段方向」，没有把它写成保证方向关系，没有写反。
- 补充：这条见证用的是非交替段列。交替段列上同样的现象已由 `finAltUp6` 体现：它的第一枢是上下上成核，即与上涨趋势中典型的下上下中枢方向相反，仍被判为 `uptrend`。见观察 5。

### 3. 第 2 项

- 零中枢的 `Finished` 在现行声明下合法：`accounted` 只要求覆盖块内的可成核窗口，块内没有可成核窗口时 `centers = []` 合法。`finTwoZero` 与 `finThreeZero` 都过了内核。`StageLedger`（`Chan/Defs/Signal/Phase.lean:41`）对 `completed` 的块也没有非零中枢的要求，因此它能出现在合法账本里。
- 至于具体规则产出的塔是否真会切出这种块，本次没有核，记为未核。
- 票面那句「每个完成块恰属一类」，自然读法是对任意 `Finished` 成立，零中枢块正是它的反例。外缘相触的 `finTouchHull6` 与方向混杂的 `finMixed9` 也是反例，而且是带中枢的反例，比零中枢更有说服力。
- 草稿把正向定理限定在有值情形，这个处理正确。

### 4. 第 3 项

- **「段」的读法。** 草稿取 `Finished xs` 的本层输入段 `xs`，即块内的次级别走势，`b.stop - b.first` 就是块覆盖的 `xs` 段数。卡片定义里 a、c 可以缺省（106:186），033:24 说 b 也可以是缺口。若把「段」读成 a、A、b、B、c 五个构件，最小数会是 2 而不是 5，所以按构件数读站不住。取 `xs` 段读法是唯一能给出非平凡下界的读法，与票面「块内的哪一层段」的提法相符。
- **三条一般定理成立。**
  - 一般段列与 `AltSeq`：`ordered` 要求两枢时间不交，每枢 `cover` 至少 3 段，所以至少 6 段。
  - `Zigzag`：恰为 6 段时两枢只能是 `[f,f+3)` 与 `[f+3,f+6)`，交替使第一枢末段与首段同向，因此落在第一枢的 `zSegs` 里；第二枢首段属于第二枢的 `zSegs`；两段在共端点相交，两外缘必然重叠，既不是 `gapUp` 也不是 `gapDown`。所以至少 7 段。这个论证对平段同样成立，穷举也确认 `Zigzag` 长度 1 到 6 上的趋势数为 0。
  - `TrendFormingProspect`：离开段 `k ≥ z.start + 3`，`follow = xs.extract (k+2) atCut` 至少要有一段，所以 `atCut ≥ z.start + 6`。
- **紧性见证都是真紧的**：`finAltUp6` 跨度 6，`finZigzagUp7…` 跨度 7，`prospect6` 在切点 5 为假、6 为真。穷举中恰好达到下界的实例分别有 16,993、2,896、32,596 个。
- **「五段」与 6、7 的差异来源。** 附录第 95 行原文是「FM-73 的移交清单带上五段条款未入教义正本一项」，即「五段」这一条本来就不在教义正本里，来源是规划附录。在现行声明下：
  - 中枢至少三段，加上 `Finished.ordered` 要求同块中枢时间不交，所以最少 3 + 3 = 6 段；
  - 在共端交替折线上，相邻两枢若首尾相接，外缘必然重叠，必须多一段连接段或一次延伸，所以是 7 段；
  - 「五」只有在允许相邻中枢共用一段时才能取到，现行 `ordered` 排除了这种情况。
  - 6 和 7 都蕴含「至少五段」，所以不构成阻断。

### 5. 第 4 项

- `finishedDual` 是合理的对偶：起止边界不变；段经 `dualSeg` 翻转方向，值域换成 `dualBar`，即价格取反；中枢经 `Center.dual` 逐段取对偶，因此核为 `seedBounds` 的对偶，`zSegs` 的同向筛选随方向一起翻转、位置不变，外缘为原外缘的 `dualBar`。各字段证明无 `sorry`，并过了类型检查。
- 6 条对偶陈述（14 到 19）在全部域上 0 反例。T19 还额外核了错位中枢和非单元素中枢表。

### 6. 第 6、7 项

- **T20**：两侧逐条相等。右推左的构造很简单：从左往右贪心取可成核窗口，块界放在每个所取窗口的 `start + 3` 处，末块延伸到 `xs.length`，每块恰好一个中枢，即全是盘整。
- **T21**：成立，3 是紧的。
- **T22**：成立，前提必要，由 `fiveTailNoSeed` 见证。
- **T23、T24**：成立，各前提必要，见 3.3。
- **T25**：成立。
- 交替性完整版登记为「形状未定」，大体属实，但理由有一处不准确。起草方说缺「无限价格路径上的完成块流或后继算子」，可是主干已有 `Chan.Defs.Limits.InfPath`（`Liveness.lean:20`）、`StageReader`（`Liveness.lean:59`），以及可作模板的 `BoundedTerminationSpec`（`Liveness.lean:65`）。真正缺的是两样东西：
  - 跨前缀的块身份，即不同前缀的段表上同一块如何对应；
  - 一个具体的 `StageReader` 实例连同所需的活性前提。
  - 照 `BoundedTerminationSpec` 的写法，可以写出带抽象读数器和活性参数的规格，但它不是可证定理，所以「形状未定」的结论仍然成立。见观察 7。

### 7. 见证文件（第 9 点）

17 条见证都过了内核，无 `sorryAx`。名字与陈述内容一致。手给的输入都以 `def` 形式写明，文档串也标明了是具体段列。说得比陈述宽或标注不准的有以下几处：

- `wit_no_seed_no_classified_block` 的文档串说「其**唯一**覆盖全段的完成块分类为 `none`」，但陈述只证了 `classifyTrend finThreeZero = none`，没有证唯一性。唯一性实际成立，因为块内没有合法窗口，只能是零中枢。属措辞宽于陈述。
- `wit_alternation_no_successor_counterexample`、`wit_alternation_same_kind_adjacent_blocks` 标为「项 7b 交替性无前提加强版的反例」，按第六节第 1 点的读法标注不准。

以上几处都不进阻断清单。

## 七、阻断与替换签名

无阻断，没有替换签名，未改动任何文件。

## 八、建议追加的签名

无。第 7b 项直接引用 `Chan.Audit.Math.LiteralRefutations.refute_b23_unconditionalHigherCenterWithoutLivenessLiteral`，不需要新陈述。

## 九、观察

1. **私有引理的合并。** 第 15 条与主干两处 `private theorem classifyTrend_dual` 签名逐字相同。入库后两处私有定理可以改为引用公开版。这属于 proof 角色的后续清理，不在本票冻结范围内。
2. **7b 的归属。** 建议在票面对账时把第 7 项第二句的结论写成「由 `refute_b23_…` 承担，与第 5 项同一证书」。两条现有 7b 见证保留，文档串改成「有限段列上：段列用尽后没有后继；`Finished` 不排除同类相接」，不再称为卡片所说的加强版。同类相接的见证中，`Zigzag` 上的上涨接上涨在缠论里应当合并为一段趋势，这正说明现行 `Finished` 链不带极大性，可以作为将来写交替性完整版时的约束素材。
3. **T20 内容偏弱。** 它可以只用盘整块证明，不刻画规范分解，也不保证趋势块能被识别。这是起草方已登记的「与具体规则产出的塔对齐」那个未定版本的缺口，不影响冻结。
4. **T24 比卡片更一般。** 它不要求三块各自有分类，即不要求是「完成走势类型」，结论照样成立。如果主控希望文字上贴近卡片「三个连续走势类型」，可以另加 `(classifyTrend bᵢ).isSome = true` 前提作推论，但这是冗余前提，所以不列入追加。
5. **「不看成核方向」的见证。** `wit_all_down_seed_still_uptrend` 用的是非交替段列，可能被质疑为输入不合常理。交替段列上同样的现象可以直接引 `finAltUp6`：第一枢是上下上成核，仍判上涨。入库时可以在文档串里顺带指出这一点，不必新增见证。
6. **第 9、10 条的分量。** 它们只依赖 `classifyTrend` 是函数这一点，几乎平凡，但探针并没有一步证完，所以不算空洞。保留它们是为了逐字对应卡片的「恰属一类」。
7. **交替性完整版缺的东西。** 起草报告第五节第 1 条中，「缺 `InfPath` 上的完成块流」应改为：主干已有 `InfPath`、`StageReader` 和 `BoundedTerminationSpec`，缺的是跨前缀的块身份、具体读数器及其活性前提。
8. **零中枢块在具体规则塔上是否出现，本次未核。** 只确认了它在 `Finished` 和 `StageLedger` 的类型层合法。
9. **T7 的穷举实例只有 12 个。** 三枢块最少 9 段，只有随机组 E 能覆盖到，因此另由内核见证 `finMixed9` 与 3.2 节的论证补足。
10. **工具层面。** 我用来等待穷举结束的后台守候命令被自身的 `pgrep -f exhaust.py` 匹配，一直没有退出，到 30 分钟时限被系统终止。穷举进程本身已正常跑完，日志尾部完整，各组都有「反例数(截断): 0」。

## 十、文件清单

- `REPORT.md`：本报告
- `CEX-FM-24.md`：任务书原件
- `Fm24Stmts.orig.lean`、`Fm24Witnesses.orig.lean`：草稿原件，未修改
- `model.py`、`exhaust.py`、`exhaust.log`：模型、主穷举与日志
- `exhaust2.py`、`exhaust2.log`：T14、T23、T24 及前提必要性
- `gen_probe.py`、`Probe.lean`、`probe_map.tsv`、`probe.log`、`probe_summary.py`、`probe_summary.log`：平凡战术探针
- `WitAxioms.lean`、`witness_axioms.log`：见证与 B-23 的公理核查
- `stmts.check.log`、`witnesses.check.log`：类型检查日志
