# FM-81（#2627）基底构造审计见证起草

基线：`37cb70ab3d02c490e6c244e5d694de530c5bad6b`。任务书经 SHA-256 核对为 `a49d13de14173acacdbf206ad9c63a317522fd99ef53f8212709de84bb3e6934`；清点来自 `42349b247f9c67d510421ed94202e91dc9cdefb7`，结论据基线重新判断。已读 #2627 范围、做法、验收和评论、#2598 第 1 至 3 项、#2557 及登记回链。

## 环境

开工时 `df -h`：Mac 数据卷余 38 GiB，AgentStorage 余 20 GiB；Orb 原生盘余 37 GiB。原始输出见 `logs/df-mac.log` 与 `logs/checkout.log`。源代码在 Orb 原生盘无 blob 稀疏浅检出，原始主检出未写入。依赖按基线运行手册以 `cp -a` 从只读金源复制到任务独占的 Orb 原生盘 `formal_math/.lake/packages`，入口和 Mathlib 子目录均核对物理路径。工具链用基线 `scripts/fm_env.sh` 选取 Lean 4.36.0；依赖清单固定 Mathlib v4.36.0。检查调用 `lake env lean`，仓内导入按拓扑构建，外部模块只读已编译缓存，未跑七步闸门。

## 逐组对账

表内声明名前缀：`M6 = Chan.Audit.Math.SegmentBoundaryRefutation`，`S6 = Chan.Audit.Separation.SegmentRuleSeparation`，`S7 = Chan.Audit.Separation.PenRuleSeparation`，`M8 = Chan.Audit.Math.PrecisionRefutation`，`C9 = Chan.Audit.Cases.SegmentStandardizationCase`。文件按这些全限定模块名落到 `draft/formal_math/`。新声明均已过 `lake env lean`，日志见 `logs/check-drafts-core.log`、`logs/check-drafts-revised.log` 的首个模块及 `logs/check-drafts-final.log`。

| 组及分项 | 结论与证据 | 输入、实测与边界 | 台账建议 |
|---|---|---|---|
| B-6，跨界禁包含 | 起草 `M6.case1_boundary_results`、`M6.refute_b6_case1IgnoreBoundaryBanEquivLiteral`。 | 折线顶点插值为点 K 线，经 `Chan.Defs.Base.klineNormalize`、`parsePens oldPenRule`、`featureSeq` 得左右特征列。左边区间是 `[16,32]`、`[20,48]`，右边是 `[12,80]`、`[4,44]`。中间两元素跨界包含且无缺口；跨界合并把中心低点抬到 20，判顶为真，分界禁合并保留低点 12，判顶为假。主线同一候选在第 5 笔以无缺口规则确认；它检查的不是字面顶分型布尔值。具体反例用 `decide +kernel`，全称否证已证完。 | 整组暂保留 `null`，目标仍为 `"已分离"`；可先登记本项与下两项全限定名，待历史逆势跳空的口径单列或有见证再更新状态。 |
| B-6，无缺口确认、顶点取法 | 起草 `S6.w9_confirm_controls`、`S6.w9pivot_same_confirmation_different_pivots`。 | W9 与 W9Pivot 的已有顶点表改为整条原始 K 线重新成笔。W9 固定候选用两条非主配置只换确认门，判为不确认或无缺口确认。W9Pivot 固定任三笔确认只换顶点门，逐转折点臂在第 5 笔切开，极值臂只给开放段。另保留 W9 主配置整体对照，不把主配置特殊路径误说成单开关。均为内核判定。 | 同上。 |
| B-6，起点与跳空 | 起草 `S6.w9_start_changes_open_cut`；历史逆势跳空两种读法未决。 | W9 同一笔表，两种指定起点的开放段分别覆盖原笔闭下标 `[0,4]` 和 `[3,5]`。这只判定具体起点效应。主干 `hasFeatureGap` 在假设转折点判两相邻特征元素的价域是否严格分开；它不表示按会话定义的原始行情逆势跳空，也不提供跳空虚构三笔的政策。 | 同上；拆开记录起点例和历史跳空，不以前者替代后者。 |
| B-7，新笔与老笔 | 起草 `S7.mainline_old_new_pen`、`S7.literal_old_new_pen`、`S7.b7_oldNewPenRuleSeparated_witness`、`S7.six_bar_carrier_difference`。 | 原始行情为 `[2,0,2,2,3,5,4]`。两根同价 K 线消包含后共六根，主干分型极值原始下标为 1 与 5，相差 4，之间三根。主干新笔 1 笔、老笔 0 笔；同一行情投影到独立字面载体也分别真、假。主干六单位规则在此不成笔，而字面六根读法数整张输入，判真。上述分离均已闭合；不重合开关和破平的已登回归保留其原有范围。 | 入库后建议 `"已分离"`，首证据为 `Chan.Audit.Separation.PenRuleSeparation.mainline_old_new_pen` 与 `Chan.Audit.Separation.PenRuleSeparation.b7_oldNewPenRuleSeparated_witness`，另登记六单位载体差异。 |
| B-8，容差额外传递性及可复现的精度影响 | 起草 `M8.approxEq_three_quotes`、`M8.refute_b8_approxEqEquivalenceTransitivityRequirement`、`M8.refute_b8_for_every_positive_tol`、`M8.precision_changes_pen_on_synthetic_quotes`。 | 三个百分之一点价先经主干恒等 `Quantizer.mapBar` 精确读取，间差为 0.40、0.40、0.80，容差 0.50 的传递性被否；整数正容差的一般结论以点价 0、`tol`、`2 * tol` 计算并证明。另一合成点 K 线行情 `[200,100,300,500,700,708,650]` 同源走精确价和整点量化，整点使两根高价合并，主干老笔由 1 笔变为 0 笔。没有回放历史中枢。 | 见证入库及下列判例例外登记后建议 `"已分离"`。证据为 `Chan.Audit.Math.PrecisionRefutation.refute_b8_for_every_positive_tol` 与 `Chan.Audit.Math.PrecisionRefutation.precision_changes_pen_on_synthetic_quotes`。 |
| B-8，历史 0.08 点判例 `FM60A-031` | 不适用于当前机检回归，建议登记 `不可回归（缺来源行情）`。 | 博文正本第 81 课正文第 30 行仅给 5386.47 和前一分钟 5386.39，第二个价位的字段未说明；第 36 行提到差值 0.08 与需用同一种软件。两行在第 78 行正文界标前，均为作者原段，无行内编者注。基线 `formal_math/sources/cases/fm60a/inventory/cases.jsonl:31` 记数据仓内没有、外部可得性未查，课文未直写标的名。要复核需有来源及可核对精度的 2007-09-17 约 10:10 至 10:20 的分钟 OHLC，并用完整前后文核对笔和中枢。 | 这是历史判例状态，不阻止 B-8 的合成分离与数学否证入库。 |
| B-9，折线独立标准化 | 字面两载体均已有并在基线重新过类型检查：`Chan.Audit.Math.LiteralRefutations.refute_b9_standardizedStrokeSegsAlwaysConnectedLiteral`、`Chan.Audit.Math.LiteralRefutations.refute_b9_standardizedAlwaysConnectedLiteral`。另起草主干判例 `C9.mainline_actual_joint_not_standardized_joint`。 | 既有两证分别使用独立字面笔表与直接构造的抽象段；并非主干分段器的输出。新增行情经主干消包含、成笔、`segmentTrace`、`parseSegments`，上段确认下段开放，实际共端 64；`standardizeSegment` 分别取极值，接点变成 64 与 80。该判例补主干可达性，不替代既有两条全称否证。 | 保持 `"已否证"`，保留原证据并可增登 `Chan.Audit.Cases.SegmentStandardizationCase.mainline_actual_joint_not_standardized_joint`。 |

B-6 的两个历史跳空说法不能直接标成同域矛盾：第 64 课正文第 26 行区分顺着原笔与突发逆向的跳空；第 75 课第 137 行在正文界标后，回答段落讨论的是已经落在某笔或某段之内的缺口。若要形成分离陈述，先明确同一行情上何种跳空能同时进入两读法，以及时段、方向和虚拟笔的生成接口。现阶段不将允许现场任选的布尔标记写入字面层。

## 附录第七节

| 条目 | 结论 | 验收证据与边界 |
|---|---|---|
| 2627-1，两个字面命题之否定 | 最匹配的是已入库的 R-7 两项，原附录指代仍未核准。 | `Chan.Audit.Literal.MainlinePen` 模块头明指 R-7 的两条主干笔字面命题；基线已证 `Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral` 及 `Chan.Audit.Math.MainlinePenRefutations.refute_b7_penOnlineStateAlwaysSomeLiteral`，另有 `Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral_by_f6` 固定相同首端的独立否证。W7c、F6 与 W8a 由主干规格计算，两个否证文件的类型检查见 `logs/check-drafts-final.log`。若附录另指 B-6 和 B-8，`M6.refute_b6_case1IgnoreBoundaryBanEquivLiteral` 与 `M8.refute_b8_for_every_positive_tol` 也已起草，待主控以附录原件确定归属。 |
| 2627-2，主线与字面版的撤回次序 | 主线与严格先撤回的分离已起草；若「字面版」专指当前锁定实现，按该题意未决。 | `S6.rollback_priority_on_same_pen` 的第 9 笔同时创新高与完成第二特征列底分型。固定三笔切点，8 笔主线未确认，9 笔主线确认，先撤回的 `Chan.Defs.Base.observeBreak` 拒绝。#2474 的历史分歧正是这个同笔次序。清点把现行字面截停误当成先撤回：`segTakeThroughNewExtreme` 保留创新极值的这一笔，而 `segPairConfirmsDestructionBool` 仍用它判分型。实测 `S6.locked_literal_keeps_breaking_pen`：此例锁定字面读数也由假转真。两种现行算法可能因别的差异分离，不能拿来证明同笔撤回优先级不同。两条均为内核判定。 |
| 2627-3，P1-1 与 P1-2 | 未决：缺计划附录原文的两臂定义。 | 上表两条无缺口确认与顶点门的分离已有计算结果，不能在代号未绑定时宣称就是 P1-1/P1-2。不照清点的猜测新造协议。 |

### 字面声明建议

B-6、B-7、B-8 的既有声明可以直接做上述证据，B-9 已有两条。附录条目 2 若要把「同笔先撤回」本身锁住，建议仅新增一个声明，不替换 `segPairConfirmsDestructionBool`。候选完整签名如下，供 `decl` 角色评审：

```lean
def b6_case2RollbackBeforeSignalLiteral
    (d : Chan.Defs.Alt.Dir) (before after : List (Chan.Defs.Base.Pen Int)) :
    Option Chan.Defs.Base.SegTermKind
```

建议陈述的定义体沿用 `segmentBreak` 的固定切点入口与严格缺口前提，只允许第二种情况，在相同的首笔、同侧栈、第二栈和空锁存状态下调用先撤回的 `observeBreak`。在同一主干 `Pen Int` 表上做差异，避免把更早确认、后续截停、顶点筛选或两套合并器的差别算到该声明。若历史「字面版」已经明确就指 `observeBreak` 所实现的读法，现有见证足够，毋须新增声明。P1-1 与 P1-2 在原定义未确定前不拟定签名。

### 归档方案

#2557 的做法区分错误路径的回归和并存读法的分离。后续回链确认 #2574 已登记 42 个名字，文件仍在 `ChanTest/`，真歧义是否另移留给冻结。两个方案：

1. 保留旧 `ChanTest` 的 W9、W9Pivot、SegLand 26 格和笔状态回归，台账引用其全限定名；新审计文件中只重述本票增加的观察量，例如 W9 固定候选切换两条非主配置、W9Pivot 固定确认门以及新增原始 K 线输入。推荐此方案；不破坏任何已有回归名。
2. 若主控决定把特定真歧义移入 `Chan/Audit/Separation/`，先在审计层用仅依赖 `Chan.Defs` 与合规审计模块的可计算输入重述；原测试需要保留接口时从 `ChanTest` 引入或转引新的审计模块。不要从 `Chan/Audit` 反向 import `ChanTest`。只有确定弃用旧名时才另调台账，不把错误回归或第 79/81 课整张判例表机械搬过去。

核对基线 `verification/precheck/precheck.py` 的 `ROLES`：`audit` 可增 `Audit/{Math,Separation,Cases}` 与 `ChanTest`，改台账与 `Audit/Literal` 属 `decl`。基线 `verification/runner/run.py` 的 `allowed_edge` 在审计道只允许基础、证明或审计道的本地依赖，不允许 `ChanTest`；`ChanTest` 可以引用审计道。草稿只有前向导入；受锁模块不引用草稿。这里只做路径和导入层核对，不代替入库七步闸门。

## 观察与定位订正

1. 清点的 B-6、B-7、B-8、B-9 锁定声明及上述实际援引的基线见证已在所钉提交重读。清点把 W9 系列一概写成经过全部主干基底流水，需细分：`Closeout2321Regressions.syntheticPens` 用分组 `scanFractalsFrom` 与 `connectPivots`；`Fm10dBaseRegressions.zigPens` 走 `singleFractal` 与 `connectPivots`，不是统一行情的 `klineNormalize → parsePens`。仍是结构化笔表的有效回归；新 W9 路径则真正经过这两个主干入口。原 `SegLandCases.pensOfRat` 确实做了端到端计算，其 26 格只锁主线切点及终结方式，不证明配置分离。既有 `ChanTest.OrderIntervalsWitnesses.flat_loses_gapUp` 与 `flat_loses_gapDown` 只说明常值量化抹去缺口，不证明容差不传递或实际成笔翻转。
2. B-9 基线反例笔表的前段与后段在独立字面模型中通过相邻破坏检查；这不推得主干会在同一候选切段。新增主干数据特意在后段更高价出现之前让前段确认。历史 `ChanTest.SegLandCases.segland_main_lesson79_actual_highs` 只核后段高低，不直接比较标准化前后的连接价。
3. B-8 清点简称「上证」，库存的条目记录原文标的未写明。38 GiB/20 GiB/37 GiB 是开工时读数，不据此推断其他任务行为。独占依赖副本 7.3 GiB；其唯一符号链接是 Batteries 包内文档指向本副本的包内文件，复核见 `logs/prepare-verified.log`，未回指金源。
4. `w2-2296-plan-appendix.md` 和 `FM-MASTER-PLAN-v2.md` 未在 Orb 工位的票面 Linux 路径、Mac 的 FM 任务卷、任务书分支或所核基线路径找到；未据代号猜写新的证据。附录条目 1 和 3 均待原件确认。
5. 新 Lean 文件没有新增原文课行号。文中具名原文定位以 `docs/chanlun/text/blog/` 正本为准；此任务不变更两份台账、语句锁或业务分支。具体见证用 `decide` 或 `decide +kernel`。全称否证由具体反例推出，B-8 任意正整数容差另有完整算术证明。

## 留有 sorry 的完整签名

无。
