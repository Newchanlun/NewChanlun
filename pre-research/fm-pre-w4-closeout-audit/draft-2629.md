## 结论对账（FM-83，#2629）

台账登记见 PR #2646（合入提交：`{{SQUASH_2646}}`）。下列状态取该 PR 头。

### 各组

* **已入库** B-15：`Chan.Audit.Separation.Fm83Consol.b15_singleCenterConsolNotTrend` 在手给的单枢帧、局部规则和同一力度窗上，盘整背驰真、趋势背驰假。`audit_status`：`已分离`。
* **已入库** B-16：`Chan.Audit.Separation.Fm83Consol.b16_samePrefixDifferentConfirmation` 在同一手给单枢帧上，在线背驰为真；追加 [8] 后获确认，追加 [12,8] 或 [10] 则不获确认。对照的是后验确认，不是后继转折标签。`audit_status`：`已分离`。
* **已入库** B-17：`Chan.Audit.Math.Fm83Return.b17_trendNeedNotReturn` 用手给行情、分解、读层器及只认指定前缀的分析器见证趋势背驰后可不越沿；`Chan.Audit.Separation.Fm83Consol.b17_crossingNeedNotTouch` 在手给单枢帧上追加价格 5，越沿确认真而落核假。**未决**：早期强保证与晚期回拉保证未直接对照，缺绑定同一价格路径、塔与切点的后继事件接口。`audit_status`：`null`。
* **已入库** B-18：`Chan.Audit.Separation.Fm83Windows.b18_independentDivergentExit` 在手给前后帧上算得独立离开段的背驰终结；`Chan.Audit.Separation.Fm83Windows.b18_directReversalWithoutIndependentExit` 在另一手构行情、规则和前后帧上算得原窗趋势背驰为假、反向三类为真，延拓后完成块与末枢同止。现行终结分类三标签均假的构造见附录第 3 项。`audit_status`：`已分离`。
* **已入库** B-19：`Chan.Audit.Separation.Fm83Windows.b19_twoLegalDecompositions` 共用构造行情、段表与切点，只换两份合法账本中手给的首枢覆盖，两臂均判上涨，但严格背驰判定一真一假；两臂不是局部规范塔的对照。`audit_status`：`已分离`。
* **已入库** B-20：`Chan.Audit.Separation.Fm83Nest.b20_mainAndStrictSeparate` 在手给的跳级且等跨度帧上，低层有观测时主档真、严格档假，低层缺观测时主档也假。`Chan.Audit.Math.Fm83NestLiteral.refute_b20_everyValidNestChainHasAllSameLevelDivProposal` 用手给三层帧、从同一行情读背驰与转折，否定合法定位链每层必有同级背驰的全称加强式；不以任一证书替代另一读法。`audit_status`：`已分离`。
* **已入库** B-21：对手给的已认证前后帧（并非同源两层规范塔的输出），`Chan.Audit.Separation.Fm83Turn.wit_C3_smallDiv_not_implies_reverseThird` 给出小级触发真、大级反向三类假，`Chan.Audit.Separation.Fm83Turn.wit_C3_smallDiv_and_reverseThird_both_true` 给出双真，`Chan.Audit.Separation.Fm83Turn.wit_C3_reverseThird_not_implies_smallDiv` 给出反向三类真而该分析器上任意小级和切点的触发均假。`audit_status`：`已分离`。
* **已入库** B-22：`Chan.Audit.Separation.Fm83TrendKind.b22_formingAndFinishedSeparate` 在同一手给段表的两个手选完成块上，单枢块的上涨前景真而完成分类为盘整，两枢块前景假而完成分类为上涨。**未决**：字面层的非背驰类向上缺从实际可比较窗得到的非背驰读数。`audit_status`：`null`。
* **已入库** B-23：`Chan.Audit.Math.LiteralRefutations.refute_b23_unconditionalHigherCenterWithoutLivenessLiteral` 用构造的无缺口、无限下移同级枢列，否定剥离活性前提后，走势完成即必有高一级中枢的字面命题。`audit_status`：`已否证`。

### 计划附录条目

1. **已入库**：`Chan.Audit.Separation.Fm83Consol.b16_postHocCannotBePrefixSignal` 证明任何只读该前缀的布尔信号不可能同时等于两种给定后缀的确认值；`Chan.Audit.Separation.Fm83Consol.b16_confirmationUsesOwnReturnGuard` 证明在这个手给前缀上，任何后缀若获确认，越沿检查已包含在确认条件内。
2. **已入库**：B-20 的 `Chan.Audit.Separation.Fm83Nest.b20_mainAndStrictSeparate` 与 `Chan.Audit.Math.Fm83NestLiteral.refute_b20_everyValidNestChainHasAllSameLevelDivProposal` 分别承担主档与严格档的分离及全称字面加强式的否证。
3. **已入库**：`Chan.Audit.Separation.Fm83Turn.b18_finishedTurnWithoutThreeLabels` 在手给帧的延拓完成账上回看出时点 12 的上涨块与盘整块交界，指定比较窗的三种终结标签全假；截至时点 12 的前缀账当时没有完成块。
4. **已入库**：B-23 的去掉活性前提的字面命题否证为 `Chan.Audit.Math.LiteralRefutations.refute_b23_unconditionalHigherCenterWithoutLivenessLiteral`。

### 入库与核验

* PR #2637，squash 提交 `dbb91e0dbb40e51c31210d7258e54891cb4b56ec`，[独审评论](https://github.com/Newchanlun/NewChanlun/pull/2637#issuecomment-7508348389)。

### 留给后续

* B-17 的早晚保证对照等同一价格路径、塔和切点的后继事件接口。
* B-22 的字面前景等实际可比较窗的非背驰读数。
* B-23 的否证已入库，`delivery_state` 仍为 `待证反例陈述`，字段是交付物类别还是交付进度尚未写明，若改则七个已否证组一起改并定一个取值（[该台账问题见 #2598 第 3 项](https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7508908486)）。
