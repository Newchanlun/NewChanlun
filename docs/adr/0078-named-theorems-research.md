# ADR 0078：用 33 个固定编号承接具名定理研究

> 正本：图 [#2753][map] 第一批 T 轨具名定理的研究口径与逐项状态入口。
> 最后裁定：[#2763][ticket]（2026-12-10，P 类，依 #1909）。[科学整审][pass]与[R2 采纳][adopt]绑定同一份 r3.1。
> 受影响代码清单：无代码改动；核验所用的正式声明与研究草图分别标记在附件中。

以[冻结全文][full]为裁定，按 [NT-01 至 NT-33 的逐项导航][nav]承接[原定理表][table]。原表保留原句、标签、证明草图和原有 Lean 声明；导航标明哪一项沿用、哪一项按全文及[极性表][polarity]改读。“可证／可否证（预期）”是研究判断；“已证／已否证”只及点名的版本和前提。[整包][bundle]内三件可一起阅读：`sources/t.md`、`33条导航.md`、`ruling-2763-r3.md`。版本固定为 `2e5c33b573d3980ba0c5ee80afbdfdc6cf1245f3:pre-research/fm-pre-2763-r2-nt/t-r3-1`。

| 读到哪里 | 定稿留下的边界 |
|---|---|
| NT-03、06、07、19、32：出处 | 014:34 首见买侧；017:64–66 才具名「买卖点定律一」，主语扩为「第二类买卖点」，谓语仍是「第一类买点」。015:170 无署名帖先写转折内容，017:70 正文具名。018:58 明答 017:92，016:578 是否回指同一定律、089:30 指哪条分解或转折定理均未定。078:266 仅分隔后的答语作 NT-19 程序应用旁证。 |
| NT-05、12、13、22、31：定义 | NT-05 保留塔锚；规范塔唯一不保证非空，从首窗取核与向右找首核须分规则。块内升级与上层成核并列；全文 §3.1 第 2–6 项仍待逐项补审。NT-31 的「非盘整性的转折性上涨」待定义。 |
| NT-16、17 等：度量 | 固定同一认证读取器、历史和底层坐标；零势严格档消去一、二类，保留可达三类点。核件证的是归约与局部见证：要在下端否证 NT-16 正向，须有真 SafeBuy 并排尽该坐标的跨层三买；反向须从实际买信号给出不安全的容许延拓。NT-17 还须在合格内点跨层排尽两侧三类点。r3.1 整审给出了这些检验条件；下文列出随后满足条件的固定实例。零势非严格上界只及同一读法与端点。默认配方及默认实例的比较档仍归 FM-42；非严格台账主档不替代它。 |
| 原文准入 | 全文 §2 逐段列 31 段整行缺录、48 段已录课行区间外正文、13 段答疑候选，合计 92 段／82 个课行。另 4 段无头帖只作旁证。候选清单没有新增准入，也不增加 Lean 台账计数。 |

**NT-16 后续判例。** [逐笔观察时钟的独审](https://github.com/Newchanlun/NewChanlun/issues/2763#issuecomment-7608405789)补上了反向的一种读法：六个给定端点的末价为 3，深度零的 `thirdPoint` 为真，同前缀仍可接一条始终低于 3 的逐笔行情。故在 H=True 的该模型中，T 桩信号不能保证安全。正式 `isThirdBuy` 要求正深度，在同一分解为假；若输入只接严格交替的已封端点，下一端反而必高于 3。

[正深度正式三买的独审](https://github.com/Newchanlun/NewChanlun/issues/2763#issuecomment-7608871630)检验的是已封底段建成的深度 1 认证账。在两条带上，第 74 笔都首次读到原报价下标 72 的正式三买，几何点价同为 11.6；当拍却分别报 13 和 11.5。后一路可续 11.40、11.45 交替而永不超过点价。故正式三买也不保证点后有更高报价。第 73 笔同切点报真时指向的是旧点 69。跨层结构转折与按确认价成交后的盈亏分别判断。

[143 笔正向反例的独审](https://github.com/Newchanlun/NewChanlun/issues/2763#issuecomment-7609416370)裁定另一方向：时标 142 回看低点 71，当时已有同级确认跌涨块对，也已经见价从 2 升至 16。任何后市的每次后续重算都保留这对块及其四个中枢，决策前缀却无任何层的同点买信号。若在 71 当拍就要求所有后市必有更高价，只须续报 2，前件便不成立。[来源时钟的修订与独审](https://github.com/Newchanlun/NewChanlun/issues/2763#issuecomment-7609582747)给出一般判据：若允许现在见块，H=True 下的全后市保证恰要求当前已见两件事——同一报价处有已确认的跌涨块对，点后已有严格高价。识别同一报价要看左摆末端与右摆起端的来源和价格，不能把摆界号当作报价下标。见[主干的来源时钟判据（#2785）](https://github.com/Newchanlun/NewChanlun/blob/55dc99506047978a7464aea3630a17c262ca1f1b/formal_lab/ChanLab/Proved/Signal/NT16Forward.lean)。

**NT-17 后续判例。** 在[独审的 17 段实例](https://github.com/Newchanlun/NewChanlun/issues/2763#issuecomment-7608558174)中，两个已确认下跌块共用段界 8，确认尾为 16。在能指向 8 的每一层、每个成功的观察起点上，买卖两侧均无三类信号，改变力度函数也无效。这否证给定 `AltSeq ℚ`、默认九段、首段粗化和 maxExt 的主桩。该处是下跌接下跌。

[逐摆真反转的独审](https://github.com/Newchanlun/NewChanlun/issues/2763#issuecomment-7608991292)改用全量逐笔生成的 141 个已封摆：深度 1 的同一完成账先跌 40→2，再涨 2→31，中间没有盘整块。唯一最低价落在底层切点 71；时标 72 才确认左块结束，142 才确认右块完成。最终塔的任何层和观察起点，无论力度取何值，都找不到该点的三类买卖信号；同塔却在 52 报正式三卖、在 123 报正式三买。故在已封摆上，把前件收紧为同级真反转也不能恢复完备性。见[已封摆版的主干否证（#2783）](https://github.com/Newchanlun/NewChanlun/blob/26020cdc763f342e9eaaa6cfab8a093f9b8bf024/formal_lab/ChanLab/Refuted/Signal/NT17Reversal.lean)。

**已终止的技术线段。** 旧例的 143 个报价直接作点 K，全无已终止段。对新带的 1,710 根点 K，[`rawToCert` 与 `parsed`](https://github.com/Newchanlun/NewChanlun/blob/cf173d7afc73c99962de9d2c7c141765dbaca981/pre-research/fm-pre-2763-r2-nt/nt17-technical-kernel/proof/KernelResult.lean#L21-L29)已由内核证明：原解析器经包含处理、旧笔和主特征序列得到 141 个 `noGap` 已终止段，整段表与证书底座逐字段相等；另 1 个开放段不入塔。终局深度 1 的同一认证账先跌后涨，共界 71 对任意力度 J、全塔买卖两侧均无一、二、三类点；同塔底段界 52 有正式三卖、123 有正式三买。[科研独审](https://github.com/Newchanlun/NewChanlun/issues/2763#issuecomment-7612197920)通过的反例已随 #2787 入主干。导入[`ChanLab.Refuted.Signal.NT17Technical`](https://github.com/Newchanlun/NewChanlun/blob/eb5186921d68b154185e9fa62698b6c561083e36/formal_lab/ChanLab/Refuted/Signal/NT17Technical.lean#L3-L17)后，在 `ChanLab.Signal.NT17Technical` 中调用[`parsedWithControls J`](https://github.com/Newchanlun/NewChanlun/blob/eb5186921d68b154185e9fa62698b6c561083e36/formal_lab/ChanLab/Proved/Signal/NT17Technical.lean#L27-L30)，只需给力度函数。

确认时刻另据[逐前缀实算](https://github.com/Newchanlun/NewChanlun/issues/2763#issuecomment-7611751342)：按零基原 K 拍号，856 见底，869 首次确认左块，1709 才确认右块；把末拍改平，下一拍补回确认翼，右块才获确认。原文「某级别」若不限于这座塔、无本级一类点的小转大二类、以及另加全局极大性条件的读法，仍待另议。

总计划 v3.1 §3.2 按 NT 编号索引研究表；证明、否证或继续保留 Open，均应回到该编号的实际命题与前提。

[map]: https://github.com/Newchanlun/NewChanlun/issues/2753
[ticket]: https://github.com/Newchanlun/NewChanlun/issues/2763
[pass]: https://github.com/Newchanlun/NewChanlun/issues/2763#issuecomment-7608022489
[adopt]: https://github.com/Newchanlun/NewChanlun/issues/2763#issuecomment-7608125717
[full]: https://github.com/Newchanlun/NewChanlun/blob/2e5c33b573d3980ba0c5ee80afbdfdc6cf1245f3/pre-research/fm-pre-2763-r2-nt/t-r3-1/ruling-2763-r3.md
[table]: https://github.com/Newchanlun/NewChanlun/blob/6f91f97811bc80f2df48f6f886483fdd4ee21406/tracks-batch1/t.md
[nav]: https://github.com/Newchanlun/NewChanlun/blob/2e5c33b573d3980ba0c5ee80afbdfdc6cf1245f3/pre-research/fm-pre-2763-r2-nt/t-r3/33条导航.md
[polarity]: https://github.com/Newchanlun/NewChanlun/blob/2e5c33b573d3980ba0c5ee80afbdfdc6cf1245f3/pre-research/fm-pre-2763-r2-nt/t-r3/极性与拟写回.md
[bundle]: https://github.com/Newchanlun/NewChanlun/blob/2e5c33b573d3980ba0c5ee80afbdfdc6cf1245f3/pre-research/fm-pre-2763-r2-nt/t-r3-1/T-2763-r3-1-整稿送审.tar.gz
