# ADR 0076：Fin 研究按冻结裁定区分结构、执行与损益

> 正本：本文件裁定 Fin 第一批研究采用哪份口径，以及后续如何承接；适用于图 [#2753][map]，不改交易规则或生产参数。
> 最后裁定：[#2761][ticket]（2026-12-10，P 类，依 #1909 代理独审裁定）。[独立数学审查][pass] 仅及 Fin r2。
> 受影响代码清单：本决定不改代码。待迁研究模块、调用和声明逐名见[冻结稿第四节][p0]；实际迁移须另走导入、影响面与调用方验收。

以 [Fin r2 冻结全文][r2] 为此决定的规范性附件，包括全部已决项、建模选择、反例边界、待核候选、Open 和[总计划 v3.1 回写表][plan]。定位版本是 `1bd12311292960bc7e26a51d00e8499a534b8e72:tracks-batch1/rulings/ruling-2761-r2.md`，不是分支最新稿。`fin.md` 是题目材料；两者不同时以冻结裁定为准。共用账只在本稿列明的守恒式、两相与现金门上引用 Fund；Fin 的通过不批准 Fund 的其他命题。

| 研究问题 | 采用的边界 |
|---|---|
| 谁判点、谁结算 | 承载模式在正股上判点，同标的同级别不因换工具新开一重；独立品种模式固定在合约及操作级别。到期现金结算是事实，允许零值；新约买入另验依据、容量与资金，失败不回滚旧约。 |
| 怎样判零成本与可行性 | `Cf=I−R+F`，单工具 `Z=(Cf≤0 ∧ N>0)`。逐笔与回合末分开；给定序列先满足其余守卫，逐腿现金条件才刻画资金可行。W≥P、无再注资且不透支时，成功续持仍在 Z；不能续持不是成交后成本转正。权证个案 015 与 026 的加仓张力保留。 |
| 单重与多重各比较什么 | 结构证书传递、能否执行、含费损益分别判断。逐重按数量、乘数、内在价值、时间价值和费用比较再求和。正股固定价位止损模型归 Fund；看涨有限责任损失界与条件支配归 Fin，不把 GG 首触当作结构退出。 |
| 纯结构件如何落位 | 采用 P0 逐名清单：StructIso 与其见证归 Signal，通用折线与 GGRewrite 归 Tower；期权专用样本按用途留 Fin。迁位、去重和调用改序尚须实施。 |
| 哪些是核验任务 | 33 是题目数。Band 19 上界、Band 5 否证、S2b 两题及 F4 的两组原始有理折线按附件分别送核；同一可交易前缀上的结构授权与实际成交尚缺，TO4-3 为 Open。 |
| 原典、计划与保留项 | 006:22 两段分标，040:20 不整行升格；正文与答疑按各自通道送核。逐条采纳附件第六节对卷首、D2/D4/D5、§4.2–4.4、§5.1/5.4 与 §7 的回写指令。换约的声部身份、独立模式到期残余 G 归属、units_g 与 015 个案的分重/预算仍按附件保留。 |

后续研究据此立题。原典只取 `docs/chanlun/text/blog/`；数学对照 `formal_math/` 和 `formal_lab/`。账面数例与[复算程序][arith]不是 Lean 证明。只有实际内核核验、迁移与导入检查等各自的结果才进入相应研究账。研究状态和咨询不提供真实资金、交易、账户或凭据授权。

[map]: https://github.com/Newchanlun/NewChanlun/issues/2753
[ticket]: https://github.com/Newchanlun/NewChanlun/issues/2761
[pass]: https://github.com/Newchanlun/NewChanlun/issues/2761#issuecomment-7598009035
[r2]: https://github.com/Newchanlun/NewChanlun/blob/1bd12311292960bc7e26a51d00e8499a534b8e72/tracks-batch1/rulings/ruling-2761-r2.md
[p0]: https://github.com/Newchanlun/NewChanlun/blob/1bd12311292960bc7e26a51d00e8499a534b8e72/tracks-batch1/rulings/ruling-2761-r2.md#L87-L114
[plan]: https://github.com/Newchanlun/NewChanlun/blob/1bd12311292960bc7e26a51d00e8499a534b8e72/tracks-batch1/rulings/ruling-2761-r2.md#L143-L155
[arith]: https://github.com/Newchanlun/NewChanlun/blob/1bd12311292960bc7e26a51d00e8499a534b8e72/tracks-batch1/rechecks/recheck-2761.py
