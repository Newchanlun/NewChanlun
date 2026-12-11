# ADR 0079：区分板块类别、价格合成与跨品种操作

> 正本：图 [#2753][map] 第一批 X 轨的研究口径与落位。
> 最后裁定：[#2762][ticket]（2026-12-11，P 类）。[R2 采纳][adopt]绑定 [r3.2 全文][full]与[五问、19 项索引][index]；[Kimi 复核][review]解除 X1.3 的唯一阻断，其余 18 项承接[前次整审][prior]。
> 受影响代码清单：无。以下链接区分已入主干的研究声明与已审见证；本裁定不新增 Lean 声明或台账条目。

## 第 106 课平均类别，不平均价格

同一反弹起点、同一组均线与攻克判据下，类号取历史曾攻克的连续前缀。全函数用零基自然数；对外展示加一。缺足够历史时按事前约定处理，默认排除，板块取有效股票一基类号的简单平均，空集无值。同锚下类号不降；[一次从 0 跳到 2][step]已否证“每拍至多升一类”。最短驻留与“先在均线口径调整”是不同命题；指定级别的真实下降笔驻留未决。

固定名单与精确总分可以给[新晋强股只数的紧界][count]；强制全体或空集时才由只数唯一确定名单。同一类别对 (2,2) 可对应价格篮子的第 1 或第 2 类。[同预热的 45 对收盘构造][panel]使用昨日价 ≤ 昨日线、今日价 > 今日线的严格上穿，不能代替收盘 ≥ 当拍线的见证。

## 同桶极值、全窗弱序、结构同构分别检验

在同一非空 tick 桶，正权价格和的最高价等于各股最高价的加权和，当且仅当存在共同最高 tick；最低价另需共同最低 tick。它不要求跨时刻共序。固定一组权重看加权差；要求所有正权保参照弱序时，参照并列处各股皆平、参照上涨处各股不跌且至少一股上涨。整窗弱序在相同规则、观察深度和位置及接口律下可传递结构。反向不成立：[同钟 242 拍双枢强例][centers]中个股完整段表相同，篮子的结构与分支仍可改变；[正式否证][refuted]取得指定两个同级枢，不给最短拍数。只沿规则实际查询的比较建立证书仍未决。

## 比价筛选不是成交，跨股不能删表代替重跑

073 的同业倒挂在地位严格较高而市值严格较低时成立；在正价格与正股本下对应价格比低于股本反比阈值。它不等于 009 的全市场资金流，也不决定热点。073:44 的换股许可须见外生地位改变迹象；逐腿按真实成交记账。[正式观察入口][observe]与[实际换股账][fill]分别处理两件事。

049:58 的固定品种模式归 Fund/G9（NT-24），049:72 的跨品种激进模式归 X4.6（NT-25）。两轨共用 Fund 持有的、无单重约束的策略、实际闭合记录与利润率载体。以 049:74 的平均之比比较时，双方均须有闭合记录、同一投影有值；价格收益率/步与净元/步各比各的。旧 NT-24/25 数字是端点演算。另有[双股同钟满仓实账][book]：两股首次确认三买后按当拍价格与容量成交；锁入场时已开放下行段，或只认入场后新起下行段，与新同级枢竞先，退出时刻与全做／只 B 的排序因而不同。预先固定的跳单政策仅在比较类允许时可用，须同资本重跑；一股数量都不能由删行抄来。该具名模型反驳“全做逐路径最大”；两条原文的一般最大性、其他退出器和比较类仍未决。

## 模块与研究责任

| 承接处 | 对象 |
|---|---|
| 非 Fin · Xsec | X1.0–1.6、X3.1、X4.1、X4.2(1)、X4.3、X4.4、X4.6；唯一抽象正权组合 `posComb`。X4.6 属 L8 跨股组合，不进单股一重。 |
| Fin/Xidx；Fin/Xratio | 前者承接 X1.7、X2.1、X3.2–3.4 的价格篮子与证书；后者承接 X4.2(2) 的比值序列。已入库的 Fin/Xsec 报价面板与换股账保留原入口。 |
| T；Fund | T 映射 X4.5 的四条经验断言，不据此建 Lean Open。Fund 与 X 的共同策略／利润载体由 Fund 提供、X 单向使用；各自在自己的信号与账上承接两条定理。 |

价格合成的有限列须同钟等长。Fin 可读非 Fin；纯结构沿用 [Signal/StructIso][iso] 与 [Tower/Polyline][poly]，两份 OrderInvariance 及 KlineExpiryBounds 保持原位。[#2771][p0] 只完成 P0a；[#2770 §4b][p4] 仍管两份原生证书的身份与参数顺序。W5 门、Fin 与 Fund 已裁合同照旧。

[map]: https://github.com/Newchanlun/NewChanlun/issues/2753
[ticket]: https://github.com/Newchanlun/NewChanlun/issues/2762
[adopt]: https://github.com/Newchanlun/NewChanlun/issues/2762#issuecomment-7615246757
[review]: https://github.com/Newchanlun/NewChanlun/issues/2762#issuecomment-7615098820
[prior]: https://github.com/Newchanlun/NewChanlun/issues/2762#issuecomment-7614662266
[full]: https://github.com/Newchanlun/NewChanlun/blob/9c629d6c9b82988205469705441995358d0fcf36/pre-research/fm-pre-2762-r2-ratio/x-r3-2/ruling-2762-r3.md
[index]: https://github.com/Newchanlun/NewChanlun/blob/9c629d6c9b82988205469705441995358d0fcf36/pre-research/fm-pre-2762-r2-ratio/x-r3-2/%E5%8E%9F%E9%A2%98%E5%8F%8A%E8%AF%81%E6%8D%AE.md
[step]: https://github.com/Newchanlun/NewChanlun/blob/9c629d6c9b82988205469705441995358d0fcf36/pre-research/fm-pre-2762-r2-ratio/x-r3-2/evidence/r31%E6%95%B4%E5%AE%A1/x13_step_counterexample.py
[count]: https://github.com/Newchanlun/NewChanlun/blob/33c4c16db496b89cb23e409febf94a65b2cb1932/formal_lab/ChanLab/Proved/Xsec/SectorMigration.lean
[panel]: https://github.com/Newchanlun/NewChanlun/blob/33c4c16db496b89cb23e409febf94a65b2cb1932/formal_lab/ChanLab/Proved/Fin/Xsec/SectorPrices.lean
[centers]: https://github.com/Newchanlun/NewChanlun/blob/33c4c16db496b89cb23e409febf94a65b2cb1932/formal_lab/ChanLab/Proved/Fin/Xidx/TwoCenters.lean
[refuted]: https://github.com/Newchanlun/NewChanlun/blob/33c4c16db496b89cb23e409febf94a65b2cb1932/formal_lab/ChanLab/Refuted/Fin/Xidx/TwoCenters.lean
[observe]: https://github.com/Newchanlun/NewChanlun/blob/33c4c16db496b89cb23e409febf94a65b2cb1932/formal_lab/ChanLab/Proved/Xsec/ParitySwap.lean
[fill]: https://github.com/Newchanlun/NewChanlun/blob/33c4c16db496b89cb23e409febf94a65b2cb1932/formal_lab/ChanLab/Proved/Fin/Xsec/ParitySwap.lean
[book]: https://github.com/Newchanlun/NewChanlun/issues/2762#issuecomment-7607282897
[iso]: https://github.com/Newchanlun/NewChanlun/blob/33c4c16db496b89cb23e409febf94a65b2cb1932/formal_lab/ChanLab/Proved/Signal/StructIso.lean
[poly]: https://github.com/Newchanlun/NewChanlun/blob/33c4c16db496b89cb23e409febf94a65b2cb1932/formal_lab/ChanLab/Proved/Tower/Polyline.lean
[p0]: https://github.com/Newchanlun/NewChanlun/pull/2771
[p4]: https://github.com/Newchanlun/NewChanlun/issues/2770
