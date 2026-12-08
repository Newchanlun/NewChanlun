# FM-84 审计见证起草（#2630）

基线 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`。任务书及清点取自票面钉定提交。任务书原始字节 SHA-256 与给定值一致。已读取 #2630 正文及两条评论、#2598 第 1 至 3 项、#2557 正文与补记、FM-20 的转交段落。定位以 Orb 稀疏浅检出的基线源码为准；知识图未索引本基线。

开工磁盘：Mac 主卷余 24 GiB，AgentStorage 余 19 GiB，Orb 原生卷 `/var/tmp` 余 30 G。完整快照见 `logs/df-mac.log` 与 `logs/df-orb.log`。工作目录 `/var/tmp/fm-pre-w4-audit-draft-fm84/`。依赖选择 Orb 原生盘上的独占副本，金源只读。外置盘目录仅存报告、脚本、日志与 Lean 草案。

## 逐组记录

台账只有四个非空审核状态；不适用且没有被证伪的明确命题时，优先保留 `null` 并纠正目标或注明待文献登记，不借用 `已分离` 代表工作进度。已有、草案、未决分别标明。所有登记仅为建议。

| 组 | 结论与可核验证据（全限定名） | 输入、边界与台账建议 |
|---|---|---|
| B-24 | 起草 `Chan.Audit.Math.Fm84EmptyTower.legacyExistenceByEmptyTower`、`Chan.Audit.Math.Fm84EmptyTower.silentExistenceByEmptyTower`、`Chan.Audit.Math.Fm84EmptyTower.emptyTowerCannotSupplyFirstCut`，以及 `Chan.Audit.Separation.Fm84TiedCuts.existsWithoutCanonicalUnique`。基线已有 `ChanTest.Closeout2322Regressions.Ties.w20`、`ChanTest.Closeout2322Regressions.Ties.w21`。 | 旧存在式用任意底层上的主干空塔；新证书在四段价格折线上以主干规则核验合法首块及平局，再否定规范唯一规格。下游采用后补 `已分离`。 |
| B-25 | 起草 `Chan.Audit.Math.Fm84M14.refutePointwiseSignEquiv`、`Chan.Audit.Math.Fm84M14.twoPricesDifferentSigns`、`Chan.Audit.Math.Fm84M14.proxyOnTwoPrices`。 | 构造行情在每个合法周期倍数的首个粗周期收盘处否定逐点同号加强式；另用真实代理函数重算具体读数。组级建议 `已分离`，M14 子项明确写已否证；经验性均线交易法按计划排除，不以此否证原文的段间累加或近似观察。 |
| B-26 | 起草 `Chan.Audit.Separation.Fm84BasesAndRules.differentBasesDifferentFirstLayer` 与 `Chan.Audit.Separation.Fm84BasesAndRules.differentBasesDifferentDepth`。原有 `ChanTest.Fm10dBaseRegressions.baseLevel_atMost_segments` 只覆盖同标签。 | 同一串点值 K 线，线段基底无段，分型直连基底算出九段，同一默认进位规则只在后者确认首块，两座合法局部规范塔的切点行数为 0 与 1。类型边界由 `Chan.Defs.Base.BaseLevel.atMost` 和 `Chan.Defs.Level` 表示，不能据图周期或裸深度等同。采用草案后建议 `已分离`。 |
| B-27 | 对行情反例性质上不适用。术语分流已有 `Chan.Defs.Signal.constructionOutcome?`、`Chan.Defs.Signal.rhythmAt?`、`Chan.Defs.Signal.rhythmTimeline?`、`Chan.Defs.Base.LocalFractal.range`、`Chan.Defs.Base.fractalEdge`。既有例 `ChanTest.RhythmWitnesses.handBoundaries` 和 `ChanTest.RhythmTimelineWitnesses.overlap`。 | 底部、三阶段有计算回归，不证明同名词在不同文献处的归属；其余术语仍需术语表。未见 `Chan.Defs.Glossary` 文件，实际状态留 `null`；建议把数学审核目标置空，将术语治理保留在文献交付项。 |
| B-28 | 起草 `Chan.Audit.Separation.Fm84Pending.twoExtensionReads`、`Chan.Audit.Separation.Fm84Pending.exactExtensionImage`、`Chan.Audit.Separation.Fm84Pending.currentReadNotConfirmed`、`Chan.Audit.Separation.Fm84Pending.completedCanonical`。 | 同一八段前缀追加 0 或 1，主干确认读数取假或真；读数只有两个可取值且都有延拓，故精确候选像可证且前缀不满足全延拓不变性。追加 1 的快照上主干验证切点表为局部规范。定向读一个块尾，不声称完整中阴分类或对重新解析后的任意行情稳定。采用草案后建议 `已分离`。 |
| B-29 | 起草 `Chan.Audit.Separation.Fm84BasesAndRules.differentBasesDifferentFirstLayer` 与 `Chan.Audit.Separation.Fm84BasesAndRules.differentRulesDifferentFirstCut`。 | 同一行情换基底会改变首块可达性，同一底层换规则会改变占优首块尾 9 或 3。意见不优劣自证；没有目标函数便无从对“一定最好”立数学靶。采用草案后建议 `已分离`。 |
| B-30 | 对行情反例性质上不适用。区分 `Chan.Hypotheses.LivenessHyp`、`Chan.Hypotheses.DivReturnsToCenterHyp`、`Chan.Defs.Level.InterfaceLaws` 与已证实例 `Chan.Proofs.CanonicalTower.silentRule_interfaceLaws`。 | 假设、契约和定理不是同一类，行情无法补全原典对象的公理表及四态映射。未见 `Chan.Defs.Axioms` 文件；实际状态留 `null`，建议把数学审核目标置空，分类表继续归元台账。 |
| B-31 | 起草 `Chan.Audit.Math.Fm84B31.strengthenedPullbackClosure`、`Chan.Audit.Math.Fm84B31.pairwiseFiniteSeparation`、`Chan.Audit.Math.Fm84B31.pairwiseUpperSuffixOutside`。 | 同源价格经区间基底、成核和主干力度算出：核 [12,14]，向下力度 9 且实触核，向上力度 4 且所构后续永远在上方。D0 则在三条全局假设下确可推出回拉。字面 `B31PairwiseLeaveCase` 无行情来源、共同中枢或回拉场字段，现有无约束存在式只算标签级逻辑。采用草案后建议 `已分离`。 |
| B-32 | 起草 `Chan.Audit.Separation.Fm84BasesAndRules.differentRulesDifferentFirstCut`；关联 `Chan.Audit.Math.Fm84EmptyTower.silentExistenceByEmptyTower` 与 `Chan.Audit.Separation.Fm84TiedCuts.existsWithoutCanonicalUnique`。基线 `ChanTest.CleanSplitWitnesses.witness_shortest_l0_diff9`、`ChanTest.CleanSplitWitnesses.witness_shortest_l1_diff13` 给出两套规则的全塔切点。 | 同底层改规则可变答案；同规则的存在唯一领域须分别说明。另有 `Chan.Proofs.CanonicalTower.canonicalUniqueSpec_vacuous_on_badRule`（前件不成立而空真）与 `Chan.Proofs.CanonicalTower.silentRule_canonicalUniqueSpec`（前件成立但唯一空塔），不能混写。采用草案后建议 `已分离`。 |
| B-33 | 性质上不适用，无 Lean 证据名。 | 策略空间、交易成本、市场假设与利润口径均未给定，按台账保留 `不可证伪`。 |
| B-34 | 性质上不适用，无 Lean 证据名。 | 余项未给独立可判的量化对象与评价关系，开放研究问题不写成遭否证命题，保留 `不可证伪`。 |
| B-35 | 性质上不适用，无 Lean 证据名。 | 无样本、试验单位或概率模型，行情个例不能检验给出的频率；保留 `不可证伪`。 |
| B-36 | 已有 `Chan.Audit.Math.LiteralRefutations.refute_b36_standAboveEdgeEnsuresPenBeforeFailureLiteral`、`Chan.Audit.Math.LiteralRefutations.b36_longWitness_no_top_fractal`。 | 两组构造 K 线，一组最短截断，另一组首次破底前有较长窗口但仍无顶分型；只证否项目站稳条件的充分性。保留 `已否证`。 |
| B-37 | 起草 `Chan.Audit.Math.Fm84B37.withinNineWindow`、`Chan.Audit.Math.Fm84B37.refuteNoUpgradeBoundary`、`Chan.Audit.Math.Fm84B37.countBoundary`，以及 `Chan.Audit.Math.Fm84B37.endingGeometryDoesNotSupplyMonitor`、`Chan.Audit.Math.Fm84B37.midpointExitWithoutThird`。 | 周期整数折线从主干成核和段值域得到实际端点，已有字面边界得到完整证书；终结层未决，M5 不返回同级监控对象对应的实际结束次级震荡区间。建议实际状态留 `null`、目标保留 `已分离`，单登窗口与边界证书。 |
| B-38 | 已有 `Chan.Audit.Math.LiteralRefutations.refute_b38_centerTheorem2ExhaustiveLiteral`、`Chan.Audit.Math.LiteralRefutations.refute_b38_centerTheorem2ExhaustiveSameLevelDecompLiteral`、`Chan.Audit.Math.LiteralRefutations.b38_sameLevelDistinct_no_branch`。 | 两条分别用连续交替段表检验字面破坏与同级直连分解；严格无缺口的正向边界不在否定之列。保留 `已否证`。 |
| B-39 | 对行情反例性质上不适用，无 Lean 证据名。 | 同句的必然量词与经验概率措辞先拆为文献记录；缺明晰适用条件、总体、观测单位及统计模型，不能由一段行情判两种话是否冲突。实际状态留 `null`，建议把数学审核目标置空，由文本层登记两类语气。 |
| B-40 | 性质上不适用，无 Lean 证据名。 | 权证安全底线依赖发行人行为，按计划 §1.4 排除，保留两个 `null`。 |

## 计划附录第七节

| 项 | 本次处理 | 落点及验收限定 |
|---|---|---|
| 1. 旧式存在式遇空塔 | `Chan.Audit.Math.Fm84EmptyTower.legacyExistenceByEmptyTower` 给出任意规则、方向策略及抽取器上的空塔；`emptyTowerCannotSupplyFirstCut` 区分现行规格。 | `Chan/Audit/Math/Fm84EmptyTower.lean`。只去掉合式存在的首块进展条件，不把该证明说成现行存在式对任意规则空真。 |
| 2. D2 否定结果登记 | 复用 `ChanTest.Closeout2322Witnesses.thm_returnUnderBudget_refuted_all_deadlines` 与正向对照 `ChanTest.Closeout2322Witnesses.thm_overshoot_satisfies_crossing`。 | 选定保留 `ChanTest`，给 B-17 的 `history_revision` 及 `HISTORY.md` B-17 原有 L11 记录补 “M19b D2” 标签、两定理名与落核/越沿区别，并由 FM-84 附录指过去。仅登记该子项，不据此给整个 B-17 填 `已否证`，也不把它当 B-31 D0 的反例。 |
| 3. M14 逐点同号 | `Chan.Audit.Math.Fm84M14.refutePointwiseSignEquiv` 完整证明对每个合规粗档否定存在合规细档。 | `Chan/Audit/Math/Fm84M14.lean`。取 k−1 个零后接 1，粗档只收一价、首柱为零；细档末笔的柱为 (1−2/(sig'+1)) × (2/(fast'+1)−2/(slow'+1))，两因子严格正。Lean 从基线 ExactRat 的正分母表示逐步换算到有理数，保持字面的参数量化。 |
| 4. B-37 证书 | 字面窗口及无升级边界证书完毕；保留同级未升级终结层为未决。 | `Chan/Audit/Math/Fm84B37.lean`。计数 9 与 10 是字面分类，不是 M5 已输出监控状态。两条有限几何证书只对主干第三类接口和指定两个价格区间取值。 |

## 归档决策与声明建议

### 已有 ChanTest 见证怎么归档

`verification/precheck/precheck.py` 的 audit 角色允许 Math、Separation、Cases 与普通 ChanTest 源文件，不允许改 ChanDyn 或台账。基线 `verification/runner/run.py` 的 `allowed_edge` 允许 Audit 向基础、证明和审计层取料，禁止 Audit 指向 ChanTest、ChanDyn，直接或传递都不宜。ChanTest 可以向下引用 Audit。#2557 的末条补记说明既有登记已由 #2574 完成，是否迁移部分真歧义见证保留为冻结决策。故本轮同时交付少量无需反向导入的重述和可直接采用的原位置登记，不一锅搬。

* B-24：空塔证明进 Math。W20/W21 在 `Fm84TiedCuts` 改用四段整数折线和同样的平局判据重述，不改原回归。已有期限/活性证据保留原名和位置：`ChanTest.Closeout2322Regressions.Paper.w22` 界零不可行，是退化边界；`ChanTest.Closeout2322Regressions.Paper.w23_formation_deadline_separates` 的较晚退出只对那条路径；`ChanTest.Closeout2322Regressions.Paper.w23_global_unbounded_fails` 另否定全路径版；`ChanTest.Closeout2322Regressions.Paper.w24_no_uniform_bound` 对给定平段加长路径任意界均失败。按层界与统一界分别引用 `ChanTest.Closeout2322Regressions.Paper.per_layer`、`ChanTest.Closeout2322Regressions.Paper.no_uniform`（抽象时钟模型），及 `ChanTest.Fm2556NestedAndLimitsWitnesses.wit_geometric_t2_true_t1_false`、`ChanTest.Fm2556NestedAndLimitsWitnesses.wit_single_layer_liveness_t3_true_t2_false`、`ChanTest.Fm2556NestedAndLimitsWitnesses.unboundedDepthUniform`。如冻结阶段需要把期限的真歧义证书移进 Separation，首选重述几何见证，并把共用夹具放进该审计模块，再由原 ChanTest 引用；不为搬运把抽象时钟说成规范塔。
* B-32：新的短首块对照进 Separation，既有全塔回归原位引用。前者读取两个主干规则的真实占优条件，后者另有完整规范塔存在及同规则切点唯一，不只比较首块。
* D2：负例用 `ChanDyn.ThrustModel` 的闭核 [1,2]，零推力、零阻尼，轨道在 0 与 3 间跳穿，任意自然数期限不落核；任意正期限第一步越沿。Math 不能引用两个源路径中的任一个。保留 ChanTest 原位置并直接登记是首选。若将来需要可导入的研究定理，另按 proof 角色在 ChanDyn 归档该模型和定理，由 ChanTest 向下引用；仍不要从 Audit 反向导入。把模型类型与证明全迁到基础层会改变研究/主线的分层，现有仅登记目标不需要这种改造。
* B-36、B-38 已进正确的 Math 审计道；既有反例内部使用各自自包含的字面载体，本轮未将其重算改写成主干对象。无 Cases 可新增：这几组没有要求用作者实盘个案代替构造证明。

### B-37 要接哪一个主干接口

基线 `Chan.Defs.Center.window?` 返回覆盖和固定核，`Chan.Defs.Center.firstShapeIndex?`、`Chan.Defs.Center.thirdAt`、`Chan.Defs.Center.departureIndex?` 能关联离开段与紧邻回试的位置；`Chan.Defs.Center.destroyed` 仍是静态查询。它们不返回同一个监控对象从窗口内到终结的身份、观测深度、计数、升级切换事件、已完成次级震荡的段跨度与值域。九段块的 `Chan.Defs.Level.carryNineRule` 判另一个对象，不能用切块计数替代当次监控计数。

建议先由 M5 产出可追溯的读取器，如 `readEndedOscillation? : MonitorState Int → History Int → Option EndedOscillation`。这里只是候选接口命名：`MonitorState` 要绑定中枢及层深、同级计数与是否已升级；`EndedOscillation` 要返回已完成的次级跨度与从行情重算的值域，并给出它与该监控对象、该次完成或第三类事件的配准。其后才适合走 decl 流程**只新增**整数版字面声明，建议形如：

```lean
∀ state history out,
  readEndedOscillation? state history = some out →
  state.sameCenterAndLevel out →
  state.count ≤ 9 →
  state.noUpgradeTo out.endTime →
  b37_validSubOscillation state.core.lo state.core.hi out.priceRange →
  b37_midpointExitsBand state.core.lo state.core.hi out.priceRange
```

这些接口名是设计建议，并非主干已有声明；各前件须由读数或证明约束，不能把终结当自由布尔填入，也不能把“越界”偷放进终结的定义。先在整数价格上检验 `lo+hi < 2*a ∨ 2*b < lo+hi`，不需要整数除法。要推广时另行指定有加法和与序相容的中点结构；一般 `LinearOrder` 不能相加。

反过来硬接紧邻回试有可重算的失败：核 [2,8] 上，折线 [2,8,2,8,2,12,10] 的正式第三类成立，离开段 [2,12] 仍相交且中点 7 在核内，回试 [10,12] 的中点 11 越界，但严格脱核使它不是合法 `SubOscillation`。把折线末两点换为 16、8 后，回试 [8,16] 合乎相交条件且中点 12 越界，但没有正式第三类事件。两例共同说明不能在主干接口未给对应关系时把任一段当成实际终结震荡。暂不新增只靠自由标签的受锁声明。

B-31 无需新增锁声明即可归档当前两条逻辑路线。若后续要把局部反模型直接连接到字面端，建议只新增由同一中心、两个离开跨度、显式力度配方及延拓构造观察量的声明；把后续场的单调性、方向对称、时间平移继续作为独立公设，而不是对 `B31PairwiseLeaveCase` 做无来源的记录转换。B-29 没有优劣靶前不增锁声明。

## 观察

* 清点将 `silentRule*` 的命名空间写作 `Chan.Proofs.CanonicalTowerExistence`，该字符串是模块路径，实际命名空间为 `Chan.Proofs.CanonicalTower`。D2 两个现有名字已在 B-17 的台账与历史登记，缺的是 D2 子项的明确归口，不是证据首次出现。
* B-24 的六种措辞不是六条两两不等价的定理。其中走势终结和能否成枢属于活性问题；完成结构下界是另一个静态规格，不能直接用可含零枢的 `Chan.Defs.Level.Finished` 当已证；操作确定性不等于全路径弱安全，自相似也不等于任意层深和输入均有统一期限；递归分解要再区分存在与固定规则下的唯一。沿用命名规格及文本口径，不增无靶字面声明。
* 两个路线有“合式但无用”的边界：合法空塔不等于未读到数据；接口律也允许静默合法规则。B-32 的否定不落在“所有具体规则都不会唯一”。
* 任务副本中 `batteries/docs/README.md` 是指向同包 README 的相对链接，首次准备脚本的无链接自检因此退出；复核实际解析仍在副本后继续，未把金源设为可写。库依赖仅使用预编译件，检查脚本只为项目模块生成编译产物。

## 类型检查与起草文件 SHA-256

在基线稀疏检出中以 Lean 4.36.0、Mathlib v4.36.0 跑 `lake env lean`，以下每个草案均退出 0，最终版本无警告。不跑七步闸门。D2 原始见证模块与 B-36/B-38 原始否证模块也从同一基线源码编译成功。留 `sorry` 的陈述清单为空。

| 文件（相对 `draft/formal_math`） | 该版本检查日志 | SHA-256 |
|---|---|---|
| `Chan/Audit/Math/Fm84B31.lean` | `logs/acceptance.log` 中对应条目退出 0 | `45ff87f13a8e4f6eb163fc411e3cb57c794742845350a8c4df37c7b3edf7d6a0` |
| `Chan/Audit/Math/Fm84B37.lean` | `logs/acceptance.log` 中对应条目退出 0 | `24f24cd75b1c422356e6582bcc1f3f7619bd76f2f65b507fde97d1767661ce92` |
| `Chan/Audit/Math/Fm84EmptyTower.lean` | `logs/archive-check.log` 中对应条目退出 0 | `48c6977f35b6fc802d5ffc6b4cd6e2d19d542ab32b3dce8a7bf920bf2df5123a` |
| `Chan/Audit/Math/Fm84M14.lean` | `logs/acceptance.log` 中对应条目退出 0 | `38219b7a4d041cd6596edfe2303d0f3615ad9d3a75c995382070d4c53964f8a3` |
| `Chan/Audit/Separation/Fm84BasesAndRules.lean` | `logs/depth-pending.log` 中对应条目退出 0 | `40ecc9c2cd0baac82caef045c326aa140b370aaea494672888824a1f76fe0ad4` |
| `Chan/Audit/Separation/Fm84Pending.lean` | `logs/depth-pending.log` 中对应条目退出 0 | `db84a691bce88d5e97fc9e0357f435b03a8213c2f434c479a05a5f62089eea3a` |
| `Chan/Audit/Separation/Fm84TiedCuts.lean` | `logs/archive-tied.log` 中对应条目退出 0 | `f4d1f974bcf15bcee7099c8495ae7f41c109e501614aae0335ea20ed86aa3b6e` |

`logs/acceptance.log` 与 `logs/archive-check.log` 同时保留了已修正的早期编译错误记录，上表按文件取最终版本的退出行。检查脚本沿用冻结的构建选项、只从基线编译所需本仓依赖，外部模块若缺预编译件即停止。

Orb 任务检出、专用依赖副本和本地编译产物均已清理；保留本任务的外置盘交付目录。
