# ADR 0077：Fund 正股研究按实际成交判成本与闭合

> 正本：图 [#2753][map] 第一批 Fund 的研究合同与题目状态；不改生产撮合、分账或交易规则。
> 最后裁定：[#2760][ticket]（2026-12-10，美西，P 类，依 #1909 代理独审裁定）。[整稿科学独审][pass]与[R2 采纳][adopt]均绑定 Fund r3。
> 受影响代码清单：无代码改动。核验对象、逐腿模型及原文出处见[七问映射][index]；后续研究核验不以本 ADR 代证。

采用 [Fund r3 冻结全文][r3]，含第 1–7 节、反例与[总计划 v3.1 回写表][plan]。公共版本为 `f8ec1ef91f22d389974032cdd8e22b4a018fbcb3:pre-research/fm-pre-2760-r2-stock/fund-r3/ruling-2760-r3.md`，对应作者冻结 `41f9f94d37443cd67f0e28d4d68c95e1742070cc`。旧稿的两轮 BLOCK 仍归原版本；逐腿局部审只允许重启起草。

| 原题 | 采用的边界 |
|---|---|
| 1. 成本状态 | 含费净投入 `Cf=I−R+F`，回本 `Cf≤0`，第二相 `Z=(Cf≤0 ∧ N>0)`。每单位成本只在实持 N>0 时取 Cf/N。与 [Fin ADR 0076][fin] 只共享同义账项、守恒与逐腿现金门；旧约到期和新约续买仍由 Fin 分开处理。 |
| 2. 现金门与成交 | 默认研究模型按完整可见前缀发委托，再揭示可分配量，按限价、整手、可交付股数与含费现金决定本账实成；正片按实收费；lossPass 只作允许负现金的影子对照，不接管拒单。零成、部分成、全成均可发生。撤单不消实成；无挂单且已还足才可另开。正量实开、反向实还等股才算闭合。冻结例实卖 150 股，买入一手 100 股；起始现金 0／400 时，旧算法分别补 100／150 股，每个实买片须整手的新模型则补 100／100 股。 |
| 3. 回本与提款 | `cash+Cf+W=P`。已收回原投入不必已经提足；W 混记时不能从累计流出认定本金或增长权益来源。 |
| 4. 零成本端点 | 所有非负标价下保住原投入等价于 Cf≤0；严格盈余另需 Cf<0。固定实股的标记盈亏为 NS−Cf，零成本仍承受 NS 的市值回撤。零价是估值端点。 |
| 5. 相位、单重与分账 | 相位看本重当前实账。聚合转出上界只约束当前单笔；内部流成对对消。分腿投影、完整 K、已退本金与扩量资格、目标侧本金批次或资本化 A、存量／增量股份归属留定义层。 |
| 6. X3 的可补条件 | 完整可见前缀及当时报价、信号相同，则同策略指令一致；价格投影只适用于受限子类。已实开而欠腿时，若允许后续全零深度，便无法保证在任一固定有限期限内闭合。非空允许域上一点可买齐、每点均可买齐及期限内报价到达分判；实际闭合与降本另判。 |
| 7. 三个结构题 | 整稿裁定时 7a、7b 为 Open，7c 只取定义后果。其后 [7a 局部独审](https://github.com/Newchanlun/NewChanlun/issues/2760#issuecomment-7606866636)通过、R2 采纳：[具名全称式 `PreZeroCostDownR`](https://github.com/Newchanlun/NewChanlun/blob/bf1ba654efdd306742d161bb5592d15f67961fd3/pre-research/fm-pre-2760-r2-stock/canonical-7a/frozen/Refutation.lean#L23-L64) 已否证。在 `carryNineRule default/.firstSegment`、`certifyStage .maxExt`、origin=0 下，第一相起账，同一枢在线震荡实卖 100 股，按指定正式三买实补 100 股，持股复原，Cf 却由 1005 升至 1056.12 元。<br>[7b 独审](https://github.com/Newchanlun/NewChanlun/issues/2760#issuecomment-7607252319)与[冻结否证](https://github.com/Newchanlun/NewChanlun/blob/445f1fd8cac353e644405ea45bdd72b81b8c33e3/pre-research/fm-pre-2760-r2-stock/canonical-7b/frozen/Result.lean#L7-L11)：`SharesDominateAtSellPointR` 不成立。同本金、已回本、零费，两臂各卖 500 股；A 按 15 元同量补 500 股，B 用全部卖款补 800 股。回补后本级首个正式三卖在第 134 拍，两臂实按 9 元清仓，清仓后现金分别为 21900／20100 元。否掉的是 B 总不劣于 A，不推出 A 总占优；031:24 未指定三卖，构造的深度 1 不是月线。<br>[7c 独审](https://github.com/Newchanlun/NewChanlun/issues/2760#issuecomment-7607255915)与[冻结核件](https://github.com/Newchanlun/NewChanlun/tree/6af8ebb73903485ee313085f7f0a46551b09715c/pre-research/fm-pre-2760-r2-stock/canonical-7c)：在指定默认塔的正层、同一认证账与同次回试上，正式三买要求回试段包络下沿严格高于最近枢核顶；只在上方仍可不是三买。六组守卫合起来才与正式三买等价。端价对应原始报价，不保证源窗内逐笔入段；用任意原始区间最低价代替段包络，须另证覆盖或极值一致。几何信号不授权回补。七是规范问题数；旧稿 15 个条目、42 个命名命题及 24/5/3 的草稿计数不是 Lean 证明数。局部核验不增正式研究台账。 |

G3 从实际建仓完成点起，按回合结案点及事前截止时仍未闭合的末账取样：边界成本不升，当且仅当每段 ΔR≥ΔI+ΔF；归一为 Cf/P 另须固定 P>0 且期间无注资。G4 的净卖款回补要区分回合末与逐前缀：若实卖净得非负，实买款及买费不超本次净得，并留底仓或末态至少实买一股，则末态仍在 Z；逐前缀结论另须中间持仓均正。G9 的适应策略、报价到达与分配、执行约束、中枢不扩展和避三卖结构假设不产生利润最大性证明。数学依据和已核范围以附件为准；研究状态不提供实盘资金、交易或凭据权限。

[map]: https://github.com/Newchanlun/NewChanlun/issues/2753
[ticket]: https://github.com/Newchanlun/NewChanlun/issues/2760
[pass]: https://github.com/Newchanlun/NewChanlun/issues/2760#issuecomment-7606389903
[adopt]: https://github.com/Newchanlun/NewChanlun/issues/2760#issuecomment-7606454188
[r3]: https://github.com/Newchanlun/NewChanlun/blob/f8ec1ef91f22d389974032cdd8e22b4a018fbcb3/pre-research/fm-pre-2760-r2-stock/fund-r3/ruling-2760-r3.md
[index]: https://github.com/Newchanlun/NewChanlun/blob/f8ec1ef91f22d389974032cdd8e22b4a018fbcb3/pre-research/fm-pre-2760-r2-stock/fund-r3/原题及证据.md
[plan]: https://github.com/Newchanlun/NewChanlun/blob/f8ec1ef91f22d389974032cdd8e22b4a018fbcb3/pre-research/fm-pre-2760-r2-stock/fund-r3/ruling-2760-r3.md#L114-L128
[fin]: 0076-fin-option-replacement-research.md
