## 结论对账（FM-80，#2626）

台账登记见 PR #2646（合入提交：`{{SQUASH_2646}}`）。下列状态取该 PR 头。

### 各组

* **已入库** B-1：`Chan.Audit.Separation.Fm80LevelRules.threeMainlineRules` 在同一手给折线的段表上，无上限、默认九段、同级别三规则的首块候选尾依次为 10、9、3。`Chan.Audit.Math.Fm80LevelLiteral.refuteLiteralLevelAgreement` 以九段覆盖为反例，否定字面甲乙对所有至少三段的输入恒同级；`Chan.Audit.Math.Fm80LevelLiteral.literalThreeSeparate` 以同一覆盖数见证三个字面结果两两不同。`audit_status`：`已分离`。
* **已入库** B-2：`Chan.Audit.Math.LiteralRefutations.refute_b2_reply019ConnectedThreeAlwaysOverlapLiteral` 以空交否定相连、交替且端点为极值的三段必有闭交；`Chan.Audit.Math.LiteralRefutations.refute_b2_reply019NoBoundaryOnlyOverlapLiteral` 以单点交否定同一前提下必有正宽共交；`Chan.Audit.Math.LiteralRefutations.refute_b2_lesson67SameUpSegAlwaysOverlapsLiteral` 以手给七笔列否定字面模型中同一向上线段内相邻向上笔必有共交。`audit_status`：`已否证`。
* **已入库** B-3：`Chan.Audit.Math.LiteralRefutations.refute_b3_literalThirdDisjointFromOscillation` 用手给枢核与离开、触边回试段，否定含等号字面第三类点与触及即震荡的互斥命题；主干严格不触核口径不在否定范围内。`audit_status`：`已否证`。
* **已入库** B-4：`Chan.Audit.Separation.Fm80Decomp.sameRawThirdSellSeparates` 在同一手给折线与三段成核档下核验两座手给切点的合法塔，原始切点 15 的三卖一真一假；只有合并塔通过局部规范检查。`audit_status`：`已分离`。
* **已入库** B-5：`Chan.Audit.Separation.Fm80Base.firstCentersFromOneFeed` 从同一手给成交序列及其聚合 K 线比较四个主干基底：线段基底无首核，其余三个首核读数各异。`audit_status`：`已分离`。

### 计划附录条目

1. **已入库**：`Chan.Audit.Separation.Fm80Centers.fullHullVsZ` 在同一手给价序生成的两枢上，全覆盖凸包判向下扩展，Z 段外缘判向下分离。
2. **已入库**：`Chan.Audit.Separation.Fm80Centers.directionVsParity` 在手给跳空段表与切点组成的合法塔上，三个上层覆盖段同向，方向法全取，奇偶法只取首尾两段。
3. **已入库**：`Chan.Audit.Separation.Fm80UpperScan.oldScannerOutsideCandidates` 在手给底层段表和切点构成的合法塔的上层，旧扫描器在候选之外的位置 6 命中扩展；该处正式第三类事件为假，现行扫描无命中。
4. **已入库**：`Chan.Audit.Math.Fm80FixedExpansion.fixedWindowsSeparate` 在两条手给折线和固定切点上得到「上层成核但原段表无两枢扩展」及其反向分离；`Chan.Audit.Math.Fm80FixedExpansion.refuteFixedCutEquivalence` 据此否定这两个指定读法在合法固定分解上的全称双条件。
5. **未决**：第 54 课同图双分解缺 `FM60A-026` 至 `FM60A-028` 所依赖的原图端点及 `g7` 所在末段内部数据，B-4 的构造例不作原图复算。

### 入库与核验

* PR #2636，squash 提交 `ce46b9dbd552095e368e2dd0253bb966b048b5d2`，[独审评论](https://github.com/Newchanlun/NewChanlun/pull/2636#issuecomment-7505889636)。

### 留给后续

* 同图双分解等原图端点与末段内部数据。
* B-2、B-3 的否证已入库，`delivery_state` 仍为 `待证反例陈述`，字段是交付物类别还是交付进度尚未写明，若改则七个已否证组一起改并定一个取值（[该台账问题见 #2598 第 3 项](https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7508908486)）。
