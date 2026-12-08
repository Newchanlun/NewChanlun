## 结论对账（FM-84，#2630）

台账登记见 PR #2646（合入提交：`fc426d3098a8e43f78fe426cdc813c283bee417e`）。下列状态取该 PR 合入时的内容。

### 各组

* **已入库** B-24：`Chan.Audit.Math.Fm84EmptyTower.legacyExistenceByEmptyTower` 证明任意规则、方向策略与基底抽取器下，旧式合法存在可取零行空塔，`Chan.Audit.Math.Fm84EmptyTower.emptyTowerCannotSupplyFirstCut` 证明起点有候选时空塔不能交出首切点。`Chan.Audit.Separation.Fm84TiedCuts.existsWithoutCanonicalUnique` 以常值抽取器、手给四段和手给并列规则见证现行合法存在规格成立而局部规范唯一规格不成立。`audit_status`：`已分离`。
* **已入库** B-25：`Chan.Audit.Math.Fm84M14.refutePointwiseSignEquiv` 在采样步长至少 2、粗档快周期至少 1 且小于慢周期、信号周期大于 1 时，否定项目 M14 的逐点同号加强命题（排除细档信号周期为 1 的退化情形）；末点脉冲使粗档首柱为零、细档对应柱为正；此子项已否证，均线交易法的经验效果不靠此命题验收。`audit_status`：`已分离`。
* **已入库** B-26：`Chan.Audit.Separation.Fm84BasesAndRules.differentBasesDifferentDepth` 在同一手给点 K 序列及九段规则下，对两座切点手给且经合法、局部规范检查的塔，线段与分型直连基底的切点行数分别为 0、1。`audit_status`：`已分离`。
* **性质上不适用** B-27：术语与记号消歧属治理，不靠行情反例验收；目标状态 `已分离` 留空与否见后续。`audit_status`：`null`。
* **已入库** B-28：`Chan.Audit.Separation.Fm84Pending.twoExtensionReads` 在同一手给八段前缀的两种指定延拓上读到尾 3 的确认分别为假、真，`Chan.Audit.Separation.Fm84Pending.currentReadNotConfirmed` 由此否定该当前读数的全延拓不变性；`Chan.Audit.Separation.Fm84Pending.completedCanonical` 核验追加 1 后手给切点行 [0,3,6,9] 的塔合法且局部规范。`audit_status`：`已分离`。
* **已入库** B-29：`Chan.Audit.Separation.Fm84BasesAndRules.differentBasesDifferentFirstLayer` 在同一手给点 K 序列与九段规则上，线段基底无首块候选、分型直连可确认尾 9；固定后者时，`Chan.Audit.Separation.Fm84BasesAndRules.differentRulesDifferentFirstCut` 对照九段规则与洁净三分在尾 9、3 的占优读数。`audit_status`：`已分离`。
* **性质上不适用** B-30：定义、可证命题、公理及不可证陈述的分类，不靠行情反例验收；目标状态 `已分离` 留空与否见后续。`audit_status`：`null`。
* **已入库** B-31：`Chan.Audit.Math.Fm84B31.pairwiseFiniteSeparation` 在手给同源行情上算得向下离开力度 9、后续回核，向上离开力度 4、余下样本不回核（模块内谓词），`Chan.Audit.Math.Fm84B31.pairwiseUpperSuffixOutside` 还核得把末价恒定续上后，向上离开后的各点高于核上沿。`Chan.Audit.Math.Fm84B31.strengthenedPullbackClosure` 给出同刻力度单调、方向对称及跨时不变下的回拉闭合推论，局部几何例不承担自由布尔字面命题 `Chan.Audit.Literal.b31_localPairwiseArgumentUnforced`。`audit_status`：`已分离`。
* **已入库** B-32：`Chan.Audit.Separation.Fm84BasesAndRules.differentRulesDifferentFirstCut` 在同一给定分型直连底层上，九段规则偏好尾 9，洁净三分偏好尾 3；`Chan.Audit.Math.Fm84EmptyTower.silentExistenceByEmptyTower` 证明没有首块候选的静默规则可用空塔满足现行存在规格。`audit_status`：`已分离`。
* **性质上不适用** B-33：利润最大宣称未规定可比策略、交易成本及市场动力前提，无从作形式反例。`audit_status`：`不可证伪`。
* **性质上不适用** B-34：全称宣称缺可判的对象或条件；只登记原有宣称及其中可抽取的研究问题。`audit_status`：`不可证伪`。
* **性质上不适用** B-35：概率数字未给样本空间和统计口径，留给经验检验，不作纯形式反例。`audit_status`：`不可证伪`。
* **已入库** B-36：`Chan.Audit.Math.LiteralRefutations.refute_b36_standAboveEdgeEnsuresPenBeforeFailureLiteral` 用给定 K 线列，否定项目所定站稳确认足以在首次破底前成笔的字面命题；`Chan.Audit.Math.LiteralRefutations.b36_longWitness_no_top_fractal` 的给定长序列在首次破底截断、合并并去掉起始三根后，余七根仍无顶分型。`audit_status`：`已否证`。
* **已入库** B-37：字面窗口及无升级边界证书（`Chan.Audit.Math.Fm84B37.countBoundary`、`Chan.Audit.Math.Fm84B37.withinNineWindow`、`Chan.Audit.Math.Fm84B37.refuteNoUpgradeBoundary`）见附录第 4 项；`Chan.Audit.Math.Fm84B37.endingGeometryDoesNotSupplyMonitor` 与 `Chan.Audit.Math.Fm84B37.midpointExitWithoutThird` 在两条手给价序上分别见证正式三类为真而其回试段不具震荡资格、回试触核且中点越界而正式三类为假。**未决**：主干缺同级监控对象与实际终结次级震荡读取器。`audit_status`：`null`。
* **已入库** B-38：`Chan.Audit.Math.LiteralRefutations.refute_b38_centerTheorem2ExhaustiveLiteral` 与 `Chan.Audit.Math.LiteralRefutations.refute_b38_centerTheorem2ExhaustiveSameLevelDecompLiteral` 分别在手给的含等号字面破坏链、同级分解连续链上否定三分穷尽；`Chan.Audit.Math.LiteralRefutations.b38_sameLevelDistinct_no_branch` 补证一条两枢核心不同、桥非空的手给同级链也不落任一分支。`audit_status`：`已否证`。
* **性质上不适用** B-39：量词、必然与概率措辞分开登记，不靠行情反例验收；目标状态 `已分离` 留空与否见后续。`audit_status`：`null`。
* **性质上不适用** B-40：权证安全底线依赖发行人行为假设，按总计划排除。`audit_status`：`null`。

### 计划附录条目

1. **已入库**：`Chan.Audit.Math.Fm84EmptyTower.legacyExistenceByEmptyTower` 已在审计 `Math`，证明旧式合法存在可由空塔满足。
2. **已入库**：`ChanTest.Closeout2322Witnesses.thm_returnUnderBudget_refuted_all_deadlines` 在固定过冲模型上否定所有自然数期限的 D2 落核式，声明保留原位；台账登记见 PR #2646 的 B-17 修订。
3. **已入库**：`Chan.Audit.Math.Fm84M14.refutePointwiseSignEquiv` 否定 B-25 所列参数前提下的项目 M14 逐点同号加强命题。
4. **已入库**：`Chan.Audit.Math.Fm84B37.countBoundary` 在字面分类器中将第 9 次归窗口内、第 10 次归升级档；`Chan.Audit.Math.Fm84B37.withinNineWindow` 以给定交替价序见证前九次中点可均在核内，`Chan.Audit.Math.Fm84B37.refuteNoUpgradeBoundary` 用同一无限价序否定剥离升级与活性后的必越界模型。**未决**：实际终结层见 B-37。

### 入库与核验

* PR #2637，squash 提交 `dbb91e0dbb40e51c31210d7258e54891cb4b56ec`，[独审评论](https://github.com/Newchanlun/NewChanlun/pull/2637#issuecomment-7508348389)。

### 留给后续

* B-37 实际终结层等同级监控对象及实际终结次级震荡读取器。
* B-27、B-30、B-39 的实际状态留空，`target_audit_status` 仍为 `已分离`；保留原值或三处改为空，等 [#2598 第 1 项](https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7508908486) 裁定。
* B-36、B-38 的否证已入库，`delivery_state` 仍为 `待证反例陈述`，字段是交付物类别还是交付进度尚未写明，若改则七个已否证组一起改并定一个取值（[该台账问题见 #2598 第 3 项](https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7508908486)）。

