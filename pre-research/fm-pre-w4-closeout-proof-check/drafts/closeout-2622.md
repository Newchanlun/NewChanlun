## 结论对账（FM-20，#2622）

### 待证清单

1. **定理：核与两种外缘。** 对任意中枢，`Chan.Proofs.CenterBasics.zZone_hull_contains_core` 和 `Chan.Proofs.CenterBasics.zone_hull_contains_zZone_hull` 给出两层闭区间包含。`Chan.Defs.Center` 的成核次序字段保证核的下沿不高于上沿，`Chan.Defs.Center.core` 以该字段构造闭区间，核可以退化成单点。

2. **定理，附反例：底层的 Z 段。** `Chan.Proofs.CenterBasics.zSegs_eq_evens_of_alternating` 要求覆盖列相邻段方向相反；`Chan.Proofs.CenterBasics.window?_zSegs_eq_evens` 对方向交替序列中成功取得的窗，给出 Z 段等于该切片从下标 0 起的偶数位。去掉方向交替而声称总相等，被下列非交替判例否定。

3. **定理：第三类事件的定位。** 对固定中枢、段列与方向，若正式判定在离开下标 k 为真，`Chan.Proofs.CenterBasics.thirdAt_imp_thirdShapeAt`、`Chan.Proofs.CenterBasics.thirdAt_imp_start_add_three_le`、`Chan.Proofs.CenterBasics.thirdAt_imp_first` 分别给出几何判定为真、k 至少为成核起点加 3、同方向任何更早下标的几何判定为假。`Chan.Proofs.CenterBasics.thirdAt_iff` 还要求位置在最后覆盖段或紧接覆盖的下一段；在后一情形，前一个下标的几何判定须为假。

4. **定理：买卖互斥。** `Chan.Proofs.CenterBasics.thirdBuyAt_thirdSellAt_exclusive` 对同一中枢、同一段列排除正式三买、三卖同时成立，两个下标可以不同。`Chan.Proofs.CenterBasics.thirdShapeAt_up_down_exclusive` 排除的是同一下标上的两个相反方向的几何判定同时为真。

5. **定理：延伸与整段离核。** `Chan.Proofs.CenterBasics.not_extendsWith_iff` 给出不延伸当且仅当段的最低价严格高于核上沿，或段的最高价严格低于核下沿。`Chan.Proofs.CenterBasics.extendsWith_of_touch_lo`、`Chan.Proofs.CenterBasics.extendsWith_of_touch_hi` 给出相应的触边延伸；`Chan.Proofs.CenterBasics.not_thirdSellEvent_of_touch`、`Chan.Proofs.CenterBasics.not_thirdBuyEvent_of_touch` 排除相应的局部三卖、三买事件。若原窗口成功且下一段存在，`Chan.Proofs.CenterBasics.window?_stops_iff_leaves` 给出将窗口右端向后推一段失败当且仅当该段整段离核；这不是「不延伸」与正式中枢破坏的全称等价。

6. **定理：严格保序换价与价格对偶。** 新入库的外缘和破坏判定分别由 `Chan.Proofs.CenterBasics.zone_mapEmb`、`Chan.Proofs.CenterBasics.zone_dual`、`Chan.Proofs.CenterBasics.destroyed_mapEmb`、`Chan.Proofs.CenterBasics.destroyed_dual` 承担。延伸由 `Chan.Proofs.CenterBasics.extendsWith_mapEmb`、`Chan.Proofs.CenterBasics.extendsWith_dual` 承担；离开方向由 `Chan.Proofs.CenterBasics.leavesUp_mapEmb`、`Chan.Proofs.CenterBasics.leavesDown_mapEmb`、`Chan.Proofs.CenterBasics.leavesUp_dual`、`Chan.Proofs.CenterBasics.leavesDown_dual` 承担。局部事件由 `Chan.Proofs.CenterBasics.thirdBuyEvent_mapEmb`、`Chan.Proofs.CenterBasics.thirdSellEvent_mapEmb`、`Chan.Proofs.CenterBasics.thirdBuyEvent_dual`、`Chan.Proofs.CenterBasics.thirdSellEvent_dual` 承担，正式买卖的对偶由 `Chan.Proofs.CenterBasics.thirdBuyAt_dual`、`Chan.Proofs.CenterBasics.thirdSellAt_dual` 承担。换价保持相应判据，对偶交换上下与买卖。成核判定由原主干的 `Chan.Proofs.CleanSplit.canSeedCenter_mapEmb`、`Chan.Proofs.CleanSplit.canSeedCenter_dual` 承担，不另证。票面所列的起点、核、覆盖、终点、窗口、Z 段及外缘、几何定位、首个几何下标、正式事件与离开下标的换价和对偶沿用原主干：
   * 换价：`Chan.Proofs.InterfaceLaws.centerMapEmb_start`、`Chan.Proofs.InterfaceLaws.centerMapEmb_core`、`Chan.Proofs.InterfaceLaws.centerMapEmb_cover`、`Chan.Proofs.InterfaceLaws.centerMapEmb_stop`、`Chan.Proofs.InterfaceLaws.window?_mapEmb`、`Chan.Proofs.InterfaceLaws.zSegs_mapEmb`、`Chan.Proofs.InterfaceLaws.zZone_mapEmb`、`Chan.Proofs.InterfaceLaws.thirdShapeAt_mapEmb`、`Chan.Proofs.InterfaceLaws.firstShapeIndex?_mapEmb`、`Chan.Proofs.InterfaceLaws.thirdAt_mapEmb`、`Chan.Proofs.InterfaceLaws.departureIndex?_mapEmb`。
   * 对偶：`Chan.Proofs.InterfaceLaws.dual_start`、`Chan.Proofs.InterfaceLaws.dual_core`、`Chan.Proofs.InterfaceLaws.dual_cover`、`Chan.Proofs.InterfaceLaws.dual_stop`、`Chan.Proofs.InterfaceLaws.window?_dual`、`Chan.Proofs.InterfaceLaws.zSegs_dual`、`Chan.Proofs.InterfaceLaws.zZone_dual`、`Chan.Proofs.InterfaceLaws.thirdShapeAt_dual`、`Chan.Proofs.InterfaceLaws.firstShapeIndex?_dual`、`Chan.Proofs.InterfaceLaws.thirdAt_dual`、`Chan.Proofs.InterfaceLaws.departureIndex?_dual`。

7. **部分完成：震荡结束与次级越界。** `Chan.Proofs.CenterBasics.destroyed_iff` 把现接口的正式破坏判定为真等价为存在正式第三类事件；`Chan.Proofs.CenterBasics.destroyed_imp_back_leaves` 从正式破坏为真给出实际成立的事件、该事件的离开下标及紧随其后的回试段。该回试段在同一方向严格离核；离开下标是最后一个覆盖下标或紧接覆盖的第一个下标。未承担 B-37 的次级震荡中点越界一层，现接口没有对应监控状态与中点运算，转 #2630。

8. **内核见证：回试触边。** `ChanTest.CenterBasicsWitnesses.w054src_touch_is_oscillation` 在文件标为 054:24 原文次序的样本里给出：回试恰触核下沿，仍延伸，不成立正式三卖。仿该处的数值样本见 `ChanTest.CenterBasicsWitnesses.w054_touch_is_oscillation` 与 `ChanTest.CenterBasicsWitnesses.w054_touch_extends`。未承担票面所列 020:60 字面版本，票面明确划给审计线。

### 补充陈述

* **定理：中枢整体换价与对偶交换。** `Chan.Proofs.CenterBasics.centerMapEmb_dual` 对任意两个线性序价格类型间的严格保序嵌入，先换价再对偶等于先对偶再沿对应的对偶嵌入换价。
* **定理：中枢整体二次对偶。** `Chan.Proofs.CenterBasics.centerMapEmb_undual_dual_dual` 对任意线性序价格域上的中枢，两次取对偶后须沿回到原价格类型的嵌入运输，结果才与原中枢比较且相等。

### 判例与反例

本票新增公开判例共 11 条（`formal_math/ChanTest/CenterBasicsWitnesses.lean`：11 条）。

* `ChanTest.CenterBasicsWitnesses.zSegs_ne_evens_nonalternating`：该非交替三段窗的 Z 段不等于偶数位。`ChanTest.CenterBasicsWitnesses.zZone_hull_strictly_inside_zone_hull`：该三段窗的两个外缘分别为 [10,20] 与 [5,20]，前者是后者的真子区间。
* `ChanTest.CenterBasicsWitnesses.two_shapes_first_wins`：样本中两个相邻离开下标的向上几何判定都为真，正式判定只取前一个。`ChanTest.CenterBasicsWitnesses.seed_only_shape_but_not_third`：样本的成核窗有向上几何判定，两个候选下标都不成立正式事件，破坏也为假。
* `ChanTest.CenterBasicsWitnesses.w054src_counterfactual_formal_third_sell_false`：在原文次序样本把转折价从 12 改为 11 后，局部三卖事件和几何定位为真，正式三卖为假，原因是离开下标未满足起点加 3 的下界。`ChanTest.CenterBasicsWitnesses.w054src_third_sell_after_gap` 则在原样本较后的窗与离开下标上见证正式三卖为真。两种结果都是 Lean 样本读数。
* `ChanTest.CenterBasicsWitnesses.w054_third_sell_after_gap` 与 `ChanTest.CenterBasicsWitnesses.w054_counterfactual_third_sell`：在回试后移的仿例上，后者改变回试后使指定位置正式三卖为真；前者在原仿例较后的窗见证正式三卖及破坏为真。它们不替代原文次序样本。

### 未决与转出

* B-37：次级震荡中点越界一层转 #2630，见 https://github.com/Newchanlun/NewChanlun/issues/2622#issuecomment-7501784547。
* 字面含等号的版本按票面第 8 项交审计线；票面未给具体审计票号。需要修改 formalization.yaml 或 HISTORY.md 的登记按票面交同批 decl 收尾。

### 入库与核验记录

#### [PR #2635](https://github.com/Newchanlun/NewChanlun/pull/2635)

Squash 提交：`f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d`。独审各轮原评及结论首段：

* https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7505009624
  > **结论：BLOCK。** 阻断第 4、5 项，即源码说明与 PR 正文。265 条定理与冻结类型一致，未发现需要改定理或重写证明的阻断。
* https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7505800463
  > **结论：BLOCK。** 第二轮仅阻断第 5、6 项，共三句 PR 正文。第一轮要求的十一处源码和七处正文均已替换。新头七步闸门全绿，不需要改 Lean 文件。
* https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7505982674
  > **结论：PASS+NOTES。第二轮的三句阻断均已按原建议订正，六项核验没有阻断。** 第 4 项的声明结论已独立复现；主控在本机实际执行了哪些命令，和本轮复现的结果分开记录。
* https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7506877486
  > **结论：BLOCK。仅第 4 项有一处正文阻断。** 追平未改变本 PR 的八个文件；新头七步全绿，两组模块没有重名或交叉导入。需要改的是第 118 行对本轮核验范围的说明，不需要改 Lean 文件。
* https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7506975931
  > **第五轮结论：PASS。** 第四轮指出的唯一阻断已消除。第 118 行采用了第四轮原评给出的替换文字，正文其余部分逐字节未变。

最终独审绑定，照录末轮原评：

```text
head_sha     12a914d75c67193517c708c9422aee786c8379d6
base_sha     ce46b9dbd552095e368e2dd0253bb966b048b5d2
base_branch  main
patch-id     1b4ebbaa8eeb5c9d70eaab7a8422e3dfa186cb11
```

机械重绑定原评：https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7507508432。照录头、基线和补丁标识：

| 项 | 值 |
|---|---|
| `verified_head` → `new_head` | `12a914d75c67193517c708c9422aee786c8379d6` → `185d85fe01f41d4213bb3652d56b32d09840b69e` |
| `verified_base` → `new_base` | `ce46b9dbd552095e368e2dd0253bb966b048b5d2` → `7506cfb45214bad9f934ad536ef555303d2ba845` |
| `base_branch` | `main` |
| `patch_id` | `1b4ebbaa8eeb5c9d70eaab7a8422e3dfa186cb11` |

#### [PR #2643](https://github.com/Newchanlun/NewChanlun/pull/2643)

Squash 提交：`285b25acc9be0e057989f286ebf264c93dfa3ba5`。独审各轮原评及结论首段：

* https://github.com/Newchanlun/NewChanlun/pull/2643#issuecomment-7508701453
  > 核验者：gpt-6.2-astra，xhigh，非作者独立进程。结论：**BLOCK**。第 4 项有两处定义说明，第 5 项有两处正文表述须改。四项替换均在本评论内。
* https://github.com/Newchanlun/NewChanlun/pull/2643#issuecomment-7509883246
  > **结论：PASS。** 第一轮的四处文字阻断均已消除。返修未改 Lean 声明或证明，合并追平未改 PR 差分，新头上的七步闸门全绿。

最终独审绑定，照录末轮原评：

```text
head_sha=782315a98fd0f90b1c6ae56d833aaf51a6d9dc4b
base_sha=dbb91e0dbb40e51c31210d7258e54891cb4b56ec
base_branch=main
patch-id=de00ba7c92fce194df63c8a190759d0ba57fa90b
```

机械重绑定原评：https://github.com/Newchanlun/NewChanlun/pull/2643#issuecomment-7510632725。照录头、基线和补丁标识：

| 项 | 值 |
|---|---|
| `verified_head` → `new_head` | `782315a98fd0f90b1c6ae56d833aaf51a6d9dc4b` → `94593fe0c19fd18727c28a22fe9026c25f48fff7` |
| `verified_base` → `new_base` | `dbb91e0dbb40e51c31210d7258e54891cb4b56ec` → `58fc938d3b64fa594bfb9ec24610e4efcb6a9f79` |
| `base_branch` | `main` |
| `patch_id` | `de00ba7c92fce194df63c8a190759d0ba57fa90b` |

### 证明阶梯读数

第一批按冻结陈述计条，同一级重试不重复计。第一级 Mac 请求模型 `gemini-4-neon`，`thought_level` 为 `high`，提供方回报实际运行 `gemini-4-neon-high`。尝试 73 条，证出 73 条，其中第一轮 67 条，第二轮才证出 6 条。第二级与第三级各尝试 0 条、通过 0 条；没有不可证报告。来源：[PR #2635 正文](https://github.com/Newchanlun/NewChanlun/pull/2635)「证明的作者与阶梯读数」与[本票的阶梯读数评论](https://github.com/Newchanlun/NewChanlun/issues/2622#issuecomment-7502492093)。

补充陈述，另计：[PR #2643 正文](https://github.com/Newchanlun/NewChanlun/pull/2643)「来源」记本批全部在第一级证出，第二轮才证出的都是 MACD 文件的 5 条。

* 中枢两条：第一级尝试 2 条、证出 2 条，其中第一轮 2 条、第二轮才证出 0 条。

由第一级读数，补充陈述第二级、第三级各尝试 0 条、通过 0 条；正文记录没有不可证报告。

### 数字一览

源码基线：`285b25acc9be0e057989f286ebf264c93dfa3ba5`。逐文件按行首 `^theorem[[:space:]]` 计，只有公开定理或判例，不计私有引理、辅助定义及引用的旧定理。

| 入库路径 | 公开 theorem 数 |
|---|---:|
| `formal_math/Chan/Proofs/CenterBasics.lean` | 73 |
| `formal_math/ChanTest/CenterBasicsWitnesses.lean` | 11 |
| `formal_math/Chan/Proofs/CenterBasicsDual.lean` | 2 |

### 待主控定

* 立项评论用 CleanSplitBase 作成核等变的限定前缀；源码的命名空间是 CleanSplit。建议发布沿用本文逐个核实的全限定名。
* 第 7 项建议保留「部分完成」并将 B-37 留在 #2630；现接口的正式第三类事件回试不等同于 B-37 的次级中点监控。票面第 8 项的字面审计去向未给票号，发布时不代填。

### 自查表

以下是本稿逐个读源码确认的声明。行号从 1 起，指声明首行。

| 全限定名 | 文件与行号 |
|---|---|
| `Chan.Proofs.CenterBasics.zZone_hull_contains_core` | `formal_math/Chan/Proofs/CenterBasics.lean`:212 |
| `Chan.Proofs.CenterBasics.zone_hull_contains_zZone_hull` | `formal_math/Chan/Proofs/CenterBasics.lean`:216 |
| `Chan.Defs.Center` | `formal_math/Chan/Defs/Center/Center.lean`:29 |
| `Chan.Defs.Center.core` | `formal_math/Chan/Defs/Center/Center.lean`:48 |
| `Chan.Proofs.CenterBasics.zSegs_eq_evens_of_alternating` | `formal_math/Chan/Proofs/CenterBasics.lean`:256 |
| `Chan.Proofs.CenterBasics.window?_zSegs_eq_evens` | `formal_math/Chan/Proofs/CenterBasics.lean`:285 |
| `Chan.Proofs.CenterBasics.thirdAt_imp_thirdShapeAt` | `formal_math/Chan/Proofs/CenterBasics.lean`:333 |
| `Chan.Proofs.CenterBasics.thirdAt_imp_start_add_three_le` | `formal_math/Chan/Proofs/CenterBasics.lean`:339 |
| `Chan.Proofs.CenterBasics.thirdAt_imp_first` | `formal_math/Chan/Proofs/CenterBasics.lean`:345 |
| `Chan.Proofs.CenterBasics.thirdAt_iff` | `formal_math/Chan/Proofs/CenterBasics.lean`:370 |
| `Chan.Proofs.CenterBasics.thirdBuyAt_thirdSellAt_exclusive` | `formal_math/Chan/Proofs/CenterBasics.lean`:546 |
| `Chan.Proofs.CenterBasics.thirdShapeAt_up_down_exclusive` | `formal_math/Chan/Proofs/CenterBasics.lean`:526 |
| `Chan.Proofs.CenterBasics.not_extendsWith_iff` | `formal_math/Chan/Proofs/CenterBasics.lean`:561 |
| `Chan.Proofs.CenterBasics.extendsWith_of_touch_lo` | `formal_math/Chan/Proofs/CenterBasics.lean`:579 |
| `Chan.Proofs.CenterBasics.extendsWith_of_touch_hi` | `formal_math/Chan/Proofs/CenterBasics.lean`:584 |
| `Chan.Proofs.CenterBasics.not_thirdSellEvent_of_touch` | `formal_math/Chan/Proofs/CenterBasics.lean`:596 |
| `Chan.Proofs.CenterBasics.not_thirdBuyEvent_of_touch` | `formal_math/Chan/Proofs/CenterBasics.lean`:600 |
| `Chan.Proofs.CenterBasics.window?_stops_iff_leaves` | `formal_math/Chan/Proofs/CenterBasics.lean`:654 |
| `Chan.Proofs.CenterBasics.zone_mapEmb` | `formal_math/Chan/Proofs/CenterBasics.lean`:707 |
| `Chan.Proofs.CenterBasics.zone_dual` | `formal_math/Chan/Proofs/CenterBasics.lean`:717 |
| `Chan.Proofs.CenterBasics.destroyed_mapEmb` | `formal_math/Chan/Proofs/CenterBasics.lean`:751 |
| `Chan.Proofs.CenterBasics.destroyed_dual` | `formal_math/Chan/Proofs/CenterBasics.lean`:793 |
| `Chan.Proofs.CenterBasics.extendsWith_mapEmb` | `formal_math/Chan/Proofs/CenterBasics.lean`:726 |
| `Chan.Proofs.CenterBasics.extendsWith_dual` | `formal_math/Chan/Proofs/CenterBasics.lean`:756 |
| `Chan.Proofs.CenterBasics.leavesUp_mapEmb` | `formal_math/Chan/Proofs/CenterBasics.lean`:731 |
| `Chan.Proofs.CenterBasics.leavesDown_mapEmb` | `formal_math/Chan/Proofs/CenterBasics.lean`:735 |
| `Chan.Proofs.CenterBasics.leavesUp_dual` | `formal_math/Chan/Proofs/CenterBasics.lean`:761 |
| `Chan.Proofs.CenterBasics.leavesDown_dual` | `formal_math/Chan/Proofs/CenterBasics.lean`:766 |
| `Chan.Proofs.CenterBasics.thirdBuyEvent_mapEmb` | `formal_math/Chan/Proofs/CenterBasics.lean`:739 |
| `Chan.Proofs.CenterBasics.thirdSellEvent_mapEmb` | `formal_math/Chan/Proofs/CenterBasics.lean`:745 |
| `Chan.Proofs.CenterBasics.thirdBuyEvent_dual` | `formal_math/Chan/Proofs/CenterBasics.lean`:771 |
| `Chan.Proofs.CenterBasics.thirdSellEvent_dual` | `formal_math/Chan/Proofs/CenterBasics.lean`:778 |
| `Chan.Proofs.CenterBasics.thirdBuyAt_dual` | `formal_math/Chan/Proofs/CenterBasics.lean`:785 |
| `Chan.Proofs.CenterBasics.thirdSellAt_dual` | `formal_math/Chan/Proofs/CenterBasics.lean`:789 |
| `Chan.Proofs.CleanSplit.canSeedCenter_mapEmb` | `formal_math/Chan/Proofs/CleanSplitBase.lean`:160 |
| `Chan.Proofs.CleanSplit.canSeedCenter_dual` | `formal_math/Chan/Proofs/CleanSplitBase.lean`:183 |
| `Chan.Proofs.InterfaceLaws.centerMapEmb_start` | `formal_math/Chan/Proofs/InterfaceLaws.lean`:384 |
| `Chan.Proofs.InterfaceLaws.centerMapEmb_core` | `formal_math/Chan/Proofs/InterfaceLaws.lean`:386 |
| `Chan.Proofs.InterfaceLaws.centerMapEmb_cover` | `formal_math/Chan/Proofs/InterfaceLaws.lean`:391 |
| `Chan.Proofs.InterfaceLaws.centerMapEmb_stop` | `formal_math/Chan/Proofs/InterfaceLaws.lean`:394 |
| `Chan.Proofs.InterfaceLaws.window?_mapEmb` | `formal_math/Chan/Proofs/InterfaceLaws.lean`:409 |
| `Chan.Proofs.InterfaceLaws.zSegs_mapEmb` | `formal_math/Chan/Proofs/InterfaceLaws.lean`:567 |
| `Chan.Proofs.InterfaceLaws.zZone_mapEmb` | `formal_math/Chan/Proofs/InterfaceLaws.lean`:577 |
| `Chan.Proofs.InterfaceLaws.thirdShapeAt_mapEmb` | `formal_math/Chan/Proofs/InterfaceLaws.lean`:644 |
| `Chan.Proofs.InterfaceLaws.firstShapeIndex?_mapEmb` | `formal_math/Chan/Proofs/InterfaceLaws.lean`:664 |
| `Chan.Proofs.InterfaceLaws.thirdAt_mapEmb` | `formal_math/Chan/Proofs/InterfaceLaws.lean`:671 |
| `Chan.Proofs.InterfaceLaws.departureIndex?_mapEmb` | `formal_math/Chan/Proofs/InterfaceLaws.lean`:676 |
| `Chan.Proofs.InterfaceLaws.dual_start` | `formal_math/Chan/Proofs/InterfaceLaws.lean`:862 |
| `Chan.Proofs.InterfaceLaws.dual_core` | `formal_math/Chan/Proofs/InterfaceLaws.lean`:864 |
| `Chan.Proofs.InterfaceLaws.dual_cover` | `formal_math/Chan/Proofs/InterfaceLaws.lean`:868 |
| `Chan.Proofs.InterfaceLaws.dual_stop` | `formal_math/Chan/Proofs/InterfaceLaws.lean`:870 |
| `Chan.Proofs.InterfaceLaws.window?_dual` | `formal_math/Chan/Proofs/InterfaceLaws.lean`:874 |
| `Chan.Proofs.InterfaceLaws.zSegs_dual` | `formal_math/Chan/Proofs/InterfaceLaws.lean`:1030 |
| `Chan.Proofs.InterfaceLaws.zZone_dual` | `formal_math/Chan/Proofs/InterfaceLaws.lean`:1045 |
| `Chan.Proofs.InterfaceLaws.thirdShapeAt_dual` | `formal_math/Chan/Proofs/InterfaceLaws.lean`:1123 |
| `Chan.Proofs.InterfaceLaws.firstShapeIndex?_dual` | `formal_math/Chan/Proofs/InterfaceLaws.lean`:1143 |
| `Chan.Proofs.InterfaceLaws.thirdAt_dual` | `formal_math/Chan/Proofs/InterfaceLaws.lean`:1150 |
| `Chan.Proofs.InterfaceLaws.departureIndex?_dual` | `formal_math/Chan/Proofs/InterfaceLaws.lean`:1155 |
| `Chan.Proofs.CenterBasics.destroyed_iff` | `formal_math/Chan/Proofs/CenterBasics.lean`:494 |
| `Chan.Proofs.CenterBasics.destroyed_imp_back_leaves` | `formal_math/Chan/Proofs/CenterBasics.lean`:660 |
| `ChanTest.CenterBasicsWitnesses.w054src_touch_is_oscillation` | `formal_math/ChanTest/CenterBasicsWitnesses.lean`:109 |
| `ChanTest.CenterBasicsWitnesses.w054_touch_is_oscillation` | `formal_math/ChanTest/CenterBasicsWitnesses.lean`:35 |
| `ChanTest.CenterBasicsWitnesses.w054_touch_extends` | `formal_math/ChanTest/CenterBasicsWitnesses.lean`:40 |
| `Chan.Proofs.CenterBasics.centerMapEmb_dual` | `formal_math/Chan/Proofs/CenterBasicsDual.lean`:22 |
| `Chan.Proofs.CenterBasics.centerMapEmb_undual_dual_dual` | `formal_math/Chan/Proofs/CenterBasicsDual.lean`:30 |
| `ChanTest.CenterBasicsWitnesses.zSegs_ne_evens_nonalternating` | `formal_math/ChanTest/CenterBasicsWitnesses.lean`:56 |
| `ChanTest.CenterBasicsWitnesses.zZone_hull_strictly_inside_zone_hull` | `formal_math/ChanTest/CenterBasicsWitnesses.lean`:65 |
| `ChanTest.CenterBasicsWitnesses.two_shapes_first_wins` | `formal_math/ChanTest/CenterBasicsWitnesses.lean`:76 |
| `ChanTest.CenterBasicsWitnesses.seed_only_shape_but_not_third` | `formal_math/ChanTest/CenterBasicsWitnesses.lean`:88 |
| `ChanTest.CenterBasicsWitnesses.w054src_counterfactual_formal_third_sell_false` | `formal_math/ChanTest/CenterBasicsWitnesses.lean`:117 |
| `ChanTest.CenterBasicsWitnesses.w054src_third_sell_after_gap` | `formal_math/ChanTest/CenterBasicsWitnesses.lean`:114 |
| `ChanTest.CenterBasicsWitnesses.w054_third_sell_after_gap` | `formal_math/ChanTest/CenterBasicsWitnesses.lean`:44 |
| `ChanTest.CenterBasicsWitnesses.w054_counterfactual_third_sell` | `formal_math/ChanTest/CenterBasicsWitnesses.lean`:48 |

数字出处：

* 票号、题目编号及待证清单顺序见[本票票面](https://github.com/Newchanlun/NewChanlun/issues/2622)；两张 PR 的 squash 提交取 PR 记录；独审轮次、结论、绑定及重绑定取上列原评。
* 各公开定理与判例文件的数字，以及本稿判例总数，取本工位 `orb python3 "$PWD/inventory.py" counts` 输出 `counts.log`；总数为对应判例文件的计数和。自查表行号由同脚本 `index` 模式读取指定检出的源码生成。
* 各轮证出数与升档读数出处见「证明阶梯读数」所链评论与 PR 正文。未升档的尝试及通过数均按 0 记。
* 第 2、3、5 项的下标与窗口边界见相应声明；第 7 项与两条补充的分派见 https://github.com/Newchanlun/NewChanlun/issues/2622#issuecomment-7501784547、https://github.com/Newchanlun/NewChanlun/issues/2622#issuecomment-7503161559。第 8 项的来源位置沿用票面；判例的具体数值、回试先后和下标见自查表所列声明及同文件样本定义，另见 PR #2635 [第一轮原评](https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7505009624)。
