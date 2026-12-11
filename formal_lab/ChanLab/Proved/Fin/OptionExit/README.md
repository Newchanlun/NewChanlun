# 权利金封顶，为什么同一条路径上还会比正股多亏？

用同一笔 1100 元，分别实买 100 股或 200 张看涨期权。第一步股价从 11 跌到 9，两边都卖清：股票收回 900，亏 200 元；期权实付 300，卖出毛收 100、卖费 40，净得 60，亏 240 元。期权没有亏光权利金，却比正股多亏 40 元。这是期中按节点报价实卖，此时看涨的内在值为零。

```lean
import ChanLab.Refuted.Fin.OptionExit
open ChanLab.Fin.OptionExit

example : (Paths.shareLoss Paths.d, Paths.optionLoss Paths.d) = (200, 240) := by decide +kernel
example : ¬ SmallerWorstImpliesNoWorse := SmallerWorstImpliesNoWorse_refuted
```

## 同一条路径、任意非负回款、指定的联合支持

两种方案用同一种货币，从各自的实买账比到同一标的、同一路径、同一退出时点；买持期间没有其它现金流。令 A 为整重实际买款加买费，V 为该重实际退出所得扣费后的净额，L 为正股实买实卖的含费损失。损失以正数记亏，负数记盈。

| 想知道什么 | 严格少亏 | 不多亏 |
|---|---|---|
| 这一条已退出的路径 | V > A − L（`actual_iff`） | V ≥ A − L（`actual_le_iff`） |
| 固定 L，对**所有**非负 V 都成立 | A < L（`allNet_iff`） | A ≤ L（`allNet_le_iff`） |
| 有限非空联合支持内**每一条**都成立 | A < minω (Lω + Vω)（`paired_iff`） | A ≤ minω (Lω + Vω)（`paired_le_iff`） |

第二行包含 V=0，因此 A=L 时零回款打平、正回款严格少亏。第三行先在同一情景配对，再取最小值；可行支持由调用方给定，不能挪用别支的回款。无限支持仍逐点比：若 L=A 而 V 遍历正有理数，每一点都严格少亏，L+V 的下确界却正好等于 A。

**先取得两账，再用判据。** [OptionClose.actualReceipt、Stock.bothFull 与 compareClosed_iff](Comparison.lean)将原期权买入和实际卖出或到期结算、原正股两片足量成交接到第一行。正股的 `closedLoss` 对残仓返回 `none`。[Prefix.Execution](../Prefix/Execution.lean) 把签发、可执行时段与全量供给等外部事实交给 `otherGates`，原执行器另核合约、正价正量、费用、库存和普通成交后的现金。[FundFills](../FundFills.lean) 按委托、限价、整手、本单深度及现金求实成数。调用方负责把报价和结算参考价绑定到本路径的节点与时点，CRR 节点价本身不签发订单。

[Portfolio.lossBound 与 Portfolio.attainable](../Portfolio/JointLoss.lean) 取单元素即为 TO4-4：V ≥ 0 时 A−V ≤ A，指定支持内能亏足 A 当且仅当有一支 V=0。免费放弃且实际选较优退出时才可将净所得截在零。不可免的结算费必须扣：第一树到期 DD 毛收零、扣费 1，亏 301；若必缴 801，原到期入口照常结算，现金为 −1（应付）。一般地，毛收非负、必缴费不超过 E 时，亏损界为 A+E。

## 两棵树的仓量相同，初始股当量不同

[第一树](Paths.lean)的入场节点 Δ=1/2，每张乘数 1 股，200 张恰为 100 股当量。买足 200 张花 300 元，余现 800；一期下支股票和期权毛亏均为 200，差额全来自实扣的期权卖费。若期权容量或买单供量仅 199 张，或现金只有 299 元，不会买成 200 张；卖单供量仅 199 张也不能全退。股卖深度 99 时只收 891，仍持一股。另在两步到期、无费且正股按结算参考价足量实卖时，严格少亏的价格区间为 S < 8 或 S > 77/3；两个端点打平，树上只取可达叶。

[第二树](TwoLoss.lean)从 16 起步，根节点 Δ=11/16。两个方案各以 1600 元起步，股票实买 100 股，期权按 13/4 实买 200 张（乘数 1），是 **137.5 股当量**。固定两本买后账，先跌到 12，只比较其后两条分支。双方均无费用，都在第二步全退：

| 同一到期分支 | 股票亏损 | 期权亏损 |
|---|---:|---:|
| 再跌到 9 | 700 | 650 |
| 反弹到 15 | 100 | 450 |

在这两支上，期权最大亏损 650 小于股票的 700；反弹支却多亏 350。[否证入口](../../../Refuted/Fin/OptionExit.lean)分别否定「亏损封顶就不比股多亏」「两支最大亏损较小就逐支不多亏」「联合支持上逐点少亏就能跨支配对」。

[R2 新增的等股当量消费](../../../../ChanLabTools/OptionExitMatched.lean)在第二树、同一先跌前缀和两条无费到期分支，把两方案各自本金改为 17600 元：实买 1100 股对 1600 张，1600 × 11/16 = 1100 股当量。再跌时股票／期权亏 **7700／5200**，反弹时亏 **1100／3600**。即使入场股当量配平，反弹支期权仍多亏 2500。这是 R2 在原科研独审之后新增的公开导入对照。两组仓量的最大亏损均只取所列两支。

科研来源：[冻结件 3d692c24](https://github.com/Newchanlun/NewChanlun/tree/3d692c24c96cb9856ba739d467e7d455ba52970b/pre-research/fm-pre-2634-fin/fin-to4-option-exit) · [原库 eb518692](https://github.com/Newchanlun/NewChanlun/tree/eb5186921d68b154185e9fa62698b6c561083e36/formal_lab) · [非作者科学判决与独立回放](https://github.com/Newchanlun/NewChanlun/issues/2634#issuecomment-7614007615)。
