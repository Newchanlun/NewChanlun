## 结论对账（FM-85，#2631）

台账登记见 PR #2646（合入提交：`{{SQUASH_2646}}`）。下列状态取该 PR 头。

### 各组

* **已入库** B-41：`Chan.Audit.Cases.Fm85AuthorCases.case026_seed_and_touch`、`Chan.Audit.Cases.Fm85AuthorCases.case026_two_windows_at_g3`、`Chan.Audit.Cases.Fm85AuthorCases.case026_as9_adjacent_windows` 和 `Chan.Audit.Cases.Fm85AuthorCases.case026_as6_geometry_yes_formal_no` 承担 `FM60A-026` 的局部核验，`Chan.Audit.Cases.Fm85AuthorCases.case031_as1_lows_do_not_locate_top`、`Chan.Audit.Cases.Fm85AuthorCases.case043_as5_both_orientations_seed` 各承担一项接口检查，见附录。**未决**：完整历史与原图回放缺数据。`audit_status`：`判例记录`。
* **已入库** B-42：`Chan.Audit.Math.LiteralRefutations.refute_b42_penProofCasesPartitionLiteral` 用给定整数对上两情形皆假的反例，否定旧笔证明的两种字面情形构成互斥且穷尽划分；不涉及本组其他勘误。`audit_status`：`已否证`。
* **性质上不适用** B-43：只记作者未兑现的预告，与明示的开放问题分开，不作形式否证。`audit_status`：`不可证伪`。
* **性质上不适用** B-44：只记编者异议所对的作者原句位置，不把异议当作作者命题；`判例记录` 指文本登记。`audit_status`：`判例记录`。
* **性质上不适用** B-45：带豁免的开放方向预判不作纯形式否证，具体行情检验另需独立数据。`audit_status`：`不可证伪`。
* **性质上不适用** B-46：点位、时间与历史类比按辅助方法排除在主线之外。`audit_status`：`null`。

### 计划附录条目

1. **已入库**：`FM60A-026` 手给局部段列保留起点和触边、不触核关系，其余端点用相容值补齐。`Chan.Audit.Cases.Fm85AuthorCases.case026_seed_and_touch` 给出两段不成枢、三段成核及触边后核不变；`Chan.Audit.Cases.Fm85AuthorCases.case026_two_windows_at_g3` 给出不同核宽的两窗同在段 4 定位离开；`Chan.Audit.Cases.Fm85AuthorCases.case026_as9_adjacent_windows` 给出两窗相邻、桥为空。`Chan.Audit.Cases.Fm85AuthorCases.case031_as1_lows_do_not_locate_top` 把 5386.39 暂作低点，在手给 K 线中固定两处低价，只改一根高价便得到不同顶分型位置；`FM60A-026` 的反事实与 `FM60A-043` 的接口检查见第 2、3 项。**未决**：九例中其余八例仍有全部或部分不能回放，缺相应端点、分钟行情、MACD 输入或分段数据。
2. **已入库**：`Chan.Audit.Cases.Fm85AuthorCases.case026_as6_geometry_yes_formal_no` 在 `FM60A-026` 降低 `g2` 的手给反事实段列上，局部三卖事件与形态成立，首个位置为 2，未过 `start + 3 ≤ 2`，中枢接口 `thirdSellAt` 判否。
3. **已入库**：`Chan.Audit.Cases.Fm85AuthorCases.case043_as5_both_orientations_seed` 在 `FM60A-043` 的手给四段折线上，下上下、上下上两窗均通过成核判据且核相同；这是三段方向的接口检查，不是原图复算。

### 入库与核验

* PR #2637，squash 提交 `dbb91e0dbb40e51c31210d7258e54891cb4b56ec`，[独审评论](https://github.com/Newchanlun/NewChanlun/pull/2637#issuecomment-7508348389)。

### 留给后续

* `FM60A-027`、`FM60A-028` 的 `g7` 分歧等原图端点与末段内部三段；其余不可回放部分等对应的 5 分钟或 60 分钟行情、MACD 输入、图号端点表或全图分段。
* B-42 的否证已入库，`delivery_state` 仍为 `待证反例陈述`，字段是交付物类别还是交付进度尚未写明，若改则七个已否证组一起改并定一个取值（[该台账问题见 #2598 第 3 项](https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7508908486)）。
* B-45 如做行情检验，等独立历史行情数据。
