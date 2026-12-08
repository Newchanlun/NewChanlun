## 结论对账（FM-82，#2628）

台账登记见 PR #2646（合入提交：`{{SQUASH_2646}}`）。下列状态取该 PR 头。

### 各组

* **已入库** B-10：`Chan.Audit.Separation.Fm82SecondBuy.v4WeakButV1Rejects` 在手构分解和局部规则上，从已完成次级段表读得一买、反弹、回试端价，版本四弱二买成立而版本一价格门不成立；`Chan.Audit.Separation.Fm82SecondBuy.bothPassWhenLowHolds` 在较高回试的给定段表上，次强二买与版本一价格门同真。**未决**：旧字面命题 `Chan.Audit.Literal.b10_v1AndV4Separated` 要求存在版本四位置门为真、不破低点条件为假的候选，但其载体 `Chan.Audit.Literal.SecondBuyCandidate` 必填均线语境 `isFemaleFirstKiss`，主干没有从该段表读取此字段的接口。`audit_status`：`null`。
* **已入库** B-11：`Chan.Audit.Cases.Fm82Lesson54.counterfactualFourLegSell` 的四段反事实、`Chan.Audit.Separation.Fm82ThirdPoints.firstShapeDoesNotFallThrough` 的首位不顶替、`Chan.Audit.Separation.Fm82ThirdPoints.templateAndGeometry` 的模板与几何对照见附录第 1 至 3 项。`Chan.Audit.Math.Fm82ThirdPointRefutation.refuteFixedPairUnderAlternating` 用方向交替但不共端的手给段表，否定固定首对判法与正式判法在仅要求方向交替时处处等价。`audit_status`：`已分离`。
* **已入库** B-12：`Chan.Audit.Separation.Fm82WeakSafety.firstBuyAndBreakEvenByFormation` 在手给路径、分解和局部规则上核得一买价 14，成枢前回到 14，成枢时为 11；`Chan.Audit.Separation.Fm82WeakSafety.noStrictProfitEvenWithoutDeadline` 对这条成枢后恒为 11 的路径，否定买后任何时刻价格严格高于买价。`audit_status`：`已分离`。
* **已入库** B-13：`Chan.Audit.Separation.Fm82Oscillation.oscillationWithoutAnyClass` 在手给切点、经检验为规范的塔上，用手构账本认证后提取深度 1 分解；同一切点在线与确认震荡买均真，一、二、三类信号及类三点均假。`audit_status`：`已分离`。
* **已入库** B-14：`Chan.Audit.Cases.Fm82BottomThirdSell.thirdSellThenNonBreakingSecondBuy` 在同一手给段表的两份深度 1 手构账本上，旧视角用无上限规则在切点 9 报正式三卖，新视角用局部规则在切点 10 报次强二买；下一段从 17 回试到 15，未破新视角切点 8 的一买低点 14。`audit_status`：`已分离`。

### 计划附录条目

1. **已入库**：`Chan.Audit.Cases.Fm82Lesson54.counterfactualFourLegSell` 在只保留价序的手给四段及手构账上，卖点形态为真而正式第三类事件、深度 1 三卖与深度 0 类三卖均为假；`Chan.Audit.Cases.Fm82Lesson54.equalBoundaryStillOscillates` 在仅改回试末价为触边的构造对照上，形态和正式事件均假，仍属震荡。
2. **已入库**：`Chan.Audit.Separation.Fm82ThirdPoints.firstShapeDoesNotFallThrough` 在末两段同向的手给段表上，两候选均有形态，首位不过时序门；后位虽过门也未顶替，两处正式事件均假。
3. **已入库**：`Chan.Audit.Separation.Fm82ThirdPoints.templateAndGeometry` 在同一手给段表与账本上，`thirdGeometry` 为真，`BreakoutRetest` 固定核模板的四种开关组合均为假。
4. **已入库**：在手给段表与账本上，`Chan.Audit.Separation.Fm82ThirdPoints.destroyedButEntryOutside` 证破坏成立但入价在核外时几何与正式三买均假；`Chan.Audit.Separation.Fm82ThirdPoints.destroyedButNotListed` 证破坏成立但账上无可读最近枢时点位与正式三买均假；`Chan.Audit.Separation.Fm82ThirdPoints.destroyedButOnlyPseudo` 证破坏成立但深度 0 上只有类三买。
5. **已入库**：结构分离由 `Chan.Audit.Separation.Fm82SecondBuy.v4WeakButV1Rejects` 承担。**未决**：旧字面验收载体见 B-10。
6. **已入库**：`Chan.Audit.Cases.Fm82BottomThirdSell.thirdSellThenNonBreakingSecondBuy` 给出 B-14 的两视角构造；`Chan.Audit.Cases.Fm82BottomThirdSell.literalSeparationFromHistory` 将同一构造行情的核与端价投影到字面载体，见证字面纯结构三卖与不破前低的二买回落同真、紧接段破前低为假。

### 入库与核验

* PR #2636，squash 提交 `ce46b9dbd552095e368e2dd0253bb966b048b5d2`，[独审评论](https://github.com/Newchanlun/NewChanlun/pull/2636#issuecomment-7505889636)。

### 留给后续

* B-10 等 [#2598 第 2 项](https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7508908486) 选定验收口径：改指已入库的结构分离见证，或由 `decl` 新增无均线字段的结构载体与声明。
