# 原生技术段／实选两枢比较证书 · R2 仓外预研

**先看[科学结论](结果.md)**：同笔异段的第一处有效差异在第四个 noGap 确认后。两笔另一端已满足包含，第 81 拍不高于第 89 拍，便触发闭包含并入。在已验背景内，这一问就分开“七段、两枢、向上扩展”和“五段、一枢”。同一方法也能证明某对真实笔端点根本不必问。

## 复算

从源码包解压到空目录；使用含提交 `7d9b859143a00772453190818ad544f18107ab31` 的 NewChanlun 仓、Lean 4.36.0、该版 `formal_math/lake-manifest.json` 对应的已编译 Mathlib 缓存。脚本验证每项包版本，不联网、不建副本。制票阶段和在线核对阶段都是 Lean 函数。

```sh
REPO=/path/to/NewChanlun PACKAGES=/path/to/.lake/packages ./replay.zsh
./run.zsh threshold fixtures/531.txt   # 七段；全窗两枢
./run.zsh threshold fixtures/532.txt   # 五段；全窗一枢（等号并）
./run.zsh threshold fixtures/530.txt   # 拒签，退出 2
./run.zsh invariant fixtures/free.txt  # 第5拍超过第21拍，仍签七段和两枢
```

目标文件每行一个整数或分数，恰好 111 行；未完成本已见窗不预测未来。也可运行 `./run.zsh invariant 文件` 验免问票。两个命令只对核准模型求目标签名，**不对目标调用段解析来签票**；独立的回归程序才用目标原生段表核对结果。显示方向、原笔／原拍闭跨度、终结方式、两套实选账本及 Z 段。完整库 API 支持任意已见有限索引列和线性序价域；命令只是可直接喂入报价的 111 拍点 K 实例。

`upstream/` 是已采纳的原笔证书源码输入（不含其 CLI），便于独立拆包编译。原生 Chan/ChanLab 模块按固定 Git 版本导出；对照本次已见的主干 `5e9347370058b9c60481b0d60f0f3043fcbb3b3b`，段规、所用两份 OrderInvariance 与 Xidx 模块未变。研究源、构建输出与日志都在本目录，运行无需原交付目录或其 .olean。

## 独审入口

| 需要检查的命题 | 源码／证据 |
|---|---|
| 原 K 键如何变成一次原生工作笔编辑？ | [Edit.lean](Edit.lean) 的 edit_correct、[Local.lean](Local.lean) 的 editTicket_sound。输入笔范围、游标皆显式；[LocalFacts.lean](LocalFacts.lean) 核验 111 拍的两份真词、净删数和错票。 |
| 为什么能签真正的段和枢，而不是模板标签？ | [Rank.lean](Rank.lean) 的 validate_sound、[Observe.lean](Observe.lean) 的 ticket_sound / signature_map / native_branch / native_ended_branch。 |
| 能删除哪一对比较？缺并列臂怎么办？ | [Guards.lean](Guards.lean) 展开原子；[Fork.lean](Fork.lean) 的 cut_ok / prepare_sound；[Consumer.lean](Consumer.lean) 的 accept_sound。 |
| 闭界如何签两种不同原生输出？ | [Threshold.lean](Threshold.lean) 的 selectCut_sound / high_iff；[Boundary.lean](Boundary.lean) 的具体 select_sound、[Cross.lean](Cross.lean) 的域内跨带充要条件 cross_iff。具体票只使用甲及其合成扰动出票；[Book.lean](Book.lean) 的 xidx_out 直接给两份 Xidx.book 身份投影及两条原生分支。 |
| 第一处分歧与反事实在哪里？ | [Locate.lean](Locate.lean)、[Worklog.lean](Worklog.lean)、[CutCheck.lean](CutCheck.lean)；[执行回归](evidence/regression.log) 检查最早工作态、笔前缀、原 K 前缀。 |
| 哪些目标接受、拒绝或漏签？ | [Witness.lean](Witness.lean)、[Examples.lean](Examples.lean)、[Regress.lean](Regress.lean)；[例值](evidence/Examples.log)、[定理公理依赖](evidence/axioms.log)。 |

非价格输入：同一拍序与窗口、初始包含方向／笔规、段规与原笔起点、本签名的 .maxExt 和两种观察界；键位静态身份均须匹配。点 K 以同拍高低相等作别名处理，普通 K 可取“下标与高低侧”作为独立键；一般定理显式要求别名确实读得该端的价格。这里保的是实际成员及分支，不把绝对枢价、所有内部判定顺序或未观察时段写入保证。

[复核说明](复核说明.md) 区分内核定理与有限实例的原生执行记录。
