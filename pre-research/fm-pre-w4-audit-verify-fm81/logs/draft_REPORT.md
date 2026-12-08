# FM-81（#2627）基底构造审计见证起草

基线：`37cb70ab3d02c490e6c244e5d694de530c5bad6b`。任务书经 SHA-256 核对为 `a49d13de14173acacdbf206ad9c63a317522fd99ef53f8212709de84bb3e6934`；清点来自 `42349b247f9c67d510421ed94202e91dc9cdefb7`，结论据基线重新判断。已读 #2627 范围、做法、验收和评论、#2598 第 1 至 3 项、#2557 及登记回链。

## 环境

开工时 `df -h`：Mac 数据卷余 38 GiB，AgentStorage 余 20 GiB；Orb 原生盘余 37 GiB。原始输出见 `logs/df-mac.log` 与 `logs/checkout.log`。源代码在 Orb 原生盘无 blob 稀疏浅检出，原始主检出未写入。依赖按基线运行手册以 `cp -a` 从只读金源复制到任务独占的 Orb 原生盘 `formal_math/.lake/packages`，入口和 Mathlib 子目录均核对物理路径。工具链用基线 `scripts/fm_env.sh` 选取 Lean 4.36.0；依赖清单固定 Mathlib v4.36.0。检查调用 `lake env lean`，仓内导入按拓扑构建，外部模块只读已编译缓存，未跑七步闸门。

## 逐组对账

表内声明名前缀：`M6 = Chan.Audit.Math.SegmentBoundaryRefutation`，`S6 = Chan.Audit.Separation.SegmentRuleSeparation`，`S7 = Chan.Audit.Separation.PenRuleSeparation`，`M8 = Chan.Audit.Math.PrecisionRefutation`，`C9 = Chan.Audit.Cases.SegmentStandardizationCase`。文件按这些全限定模块名落到 `draft/formal_math/`。新声明均已过 `lake env lean`，日志见 `logs/check-drafts-core.log`、`logs/check-drafts-revised.log` 的首个模块、`logs/check-drafts-final.log`、`logs/check-drafts-appendix.log` 与 `logs/check-drafts-nogap-trace.log`。

| 组及分项 | 结论与证据 | 输入、实测与边界 | 台账建议 |
|---|---|---|---|
| B-6，跨界禁包含 | 起草 `M6.case1_boundary_results`、`M6.refute_b6_case1IgnoreBoundaryBanEquivLiteral`。 | 折线顶点插值为点 K 线，经 `Chan.Defs.Base.klineNormalize`、`parsePens oldPenRule`、`featureSeq` 得左右特征列。左边区间是 `[16,32]`、`[20,48]`，右边是 `[12,80]`、`[4,44]`。中间两元素跨界包含且无缺口；跨界合并把中心低点抬到 20，判顶为真，分界禁合并保留低点 12，判顶为假。主线同一候选在第 5 笔以无缺口规则确认；它检查的不是字面顶分型布尔值。具体反例用 `decide +kernel`，全称否证已证完。 | 整组暂保留 `null`，目标仍为 `"已分离"`；可先登记本项与下两项全限定名，待历史逆势跳空的口径单列或有见证再更新状态。 |
| B-6，无缺口确认、顶点取法 | 起草 `S6.w9_confirm_controls`、`S6.w9pivot_same_confirmation_different_pivots`。 | W9 与 W9Pivot 的已有顶点表改为整条原始 K 线重新成笔。W9 固定候选用两条非主配置只换确认门，判为不确认或无缺口确认。W9Pivot 固定任三笔确认只换顶点门，逐转折点臂在第 5 笔切开，极值臂只给开放段。另保留 W9 主配置整体对照，不把主配置特殊路径误说成单开关。均为内核判定。 | 同上。 |
| B-6，同侧特征列包含方向 | 起草 `S6.plan_p1_1_containment_direction`。 | 将裁定的五笔折线插值成整数 K 线，主干消包含、成笔后把三根向下笔的值域作为向上段特征列的输入。与原裁定价差同形，放大四倍后主干固定方向合并的末项为 `[0,8]`，字面局部方向合并为 `[0,4]`。未把该笔表当成已确认的上段或下段。 | 同上。 |
| B-6，起点与跳空 | 起草 `S6.w9_start_changes_open_cut`；历史逆势跳空两种读法未决。 | W9 同一笔表，两种指定起点的开放段分别覆盖原笔闭下标 `[0,4]` 和 `[3,5]`。这只判定具体起点效应。主干 `hasFeatureGap` 在假设转折点判两相邻特征元素的价域是否严格分开；它不表示按会话定义的原始行情逆势跳空，也不提供跳空虚构三笔的政策。 | 同上；拆开记录起点例和历史跳空，不以前者替代后者。 |
| B-6、B-9，撤回次序 | 起草 `S6.plan_no_gap_third_pen_does_not_revive_mainline`、`S6.rollback_priority_on_same_pen`、`S6.locked_literal_keeps_breaking_pen`。 | 无缺口的 P0-5 数据上，第 2 笔先创新高后，第 3 笔虽破首笔终点，主线不切而字面判破坏；只到候选同价时两臂均确认。有缺口的独立样例上，严格先撤回观察器与主线相反，现有锁定字面层则在同一末笔上也确认。两组不能混用。 | `Chan.Audit.Separation.SegmentRuleSeparation.plan_no_gap_third_pen_does_not_revive_mainline` 可同时登记 B-6 和 B-9 的撤回读数，不替代任何其他见证。 |
| B-7，新笔与老笔 | 起草 `S7.mainline_old_new_pen`、`S7.literal_old_new_pen`、`S7.b7_oldNewPenRuleSeparated_witness`、`S7.six_bar_carrier_difference`。 | 原始行情为 `[2,0,2,2,3,5,4]`。两根同价 K 线消包含后共六根，主干分型极值原始下标为 1 与 5，相差 4，之间三根。主干新笔 1 笔、老笔 0 笔；同一行情投影到独立字面载体也分别真、假。主干六单位规则在此不成笔，而字面六根读法数整张输入，判真。上述分离均已闭合；不重合开关和破平的已登回归保留其原有范围。 | 入库后建议 `"已分离"`，首证据为 `Chan.Audit.Separation.PenRuleSeparation.mainline_old_new_pen` 与 `Chan.Audit.Separation.PenRuleSeparation.b7_oldNewPenRuleSeparated_witness`，另登记六单位载体差异及下列 P1-2 原始样例。 |
| B-7，附录 P1-2 | 起草 `S7.plan_p1_2_six_raw_bars_not_six_between_extrema`、`S7.plan_p1_2_merged_six_new_not_old`。 | 按裁定原样分别生成六根与七根点 K 线，分别证明整列六根与主干极值六单位不等价、含一根并入的序列新笔真老笔假。主干新笔从底原始下标 1 接至顶下标 5。 | 同上。 |
| B-8，容差额外传递性及可复现的精度影响 | 起草 `M8.approxEq_three_quotes`、`M8.refute_b8_approxEqEquivalenceTransitivityRequirement`、`M8.refute_b8_for_every_positive_tol`、`M8.precision_changes_pen_on_synthetic_quotes`。 | 三个百分之一点价先经主干恒等 `Quantizer.mapBar` 精确读取，间差为 0.40、0.40、0.80，容差 0.50 的传递性被否；整数正容差的一般结论以点价 0、`tol`、`2 * tol` 计算并证明。另一合成点 K 线行情 `[200,100,300,500,700,708,650]` 同源走精确价和整点量化，整点使两根高价合并，主干老笔由 1 笔变为 0 笔。没有回放历史中枢。 | 见证入库及下列判例例外登记后建议 `"已分离"`。证据为 `Chan.Audit.Math.PrecisionRefutation.refute_b8_for_every_positive_tol` 与 `Chan.Audit.Math.PrecisionRefutation.precision_changes_pen_on_synthetic_quotes`。 |
| B-8，历史 0.08 点判例 `FM60A-031` | 不适用于当前机检回归，建议登记 `不可回归（缺来源行情）`。 | 博文正本第 81 课正文第 30 行仅给 5386.47 和前一分钟 5386.39，第二个价位的字段未说明；第 36 行提到差值 0.08 与需用同一种软件。两行在第 78 行正文界标前，均为作者原段，无行内编者注。基线 `formal_math/sources/cases/fm60a/inventory/cases.jsonl:31` 记数据仓内没有、外部可得性未查，课文未直写标的名。要复核需有来源及可核对精度的 2007-09-17 约 10:10 至 10:20 的分钟 OHLC，并用完整前后文核对笔和中枢。 | 这是历史判例状态，不阻止 B-8 的合成分离与数学否证入库。 |
| B-9，折线独立标准化 | 字面两载体均已有并在基线重新过类型检查：`Chan.Audit.Math.LiteralRefutations.refute_b9_standardizedStrokeSegsAlwaysConnectedLiteral`、`Chan.Audit.Math.LiteralRefutations.refute_b9_standardizedAlwaysConnectedLiteral`。另起草主干判例 `C9.mainline_actual_joint_not_standardized_joint`。 | 既有两证分别使用独立字面笔表与直接构造的抽象段；并非主干分段器的输出。新增行情经主干消包含、成笔、`segmentTrace`、`parseSegments`，上段确认下段开放，实际共端 64；`standardizeSegment` 分别取极值，接点变成 64 与 80。该判例是 FM-33 可用的独立主干对照，不以裁定里的六笔链冒充主干断开，也不替代既有两条全称否证。 | 保持 `"已否证"`，保留原证据并可增登 `Chan.Audit.Cases.SegmentStandardizationCase.mainline_actual_joint_not_standardized_joint`。 |

B-6 的两个历史跳空说法不能直接标成同域矛盾：第 64 课正文第 26 行区分顺着原笔与突发逆向的跳空；第 75 课第 137 行在正文界标后，回答段落讨论的是已经落在某笔或某段之内的缺口。若要形成分离陈述，先明确同一行情上何种跳空能同时进入两读法，以及时段、方向和虚拟笔的生成接口。现阶段不将允许现场任选的布尔标记写入字面层。

## 附录第七节

从裁定会话的文件创建记录还原 [`w2-2296-plan-appendix.md`](logs/w2-2296-plan-appendix.md)，SHA-256 与 #2627 钉选的 `881a1cc7673c7d9462ee6eb90cf8ab38b7f5e488a439140b05f2b5bff9633292` 完全相同，已读全文。附录第七节只是简表；各条确切指代以 [裁定 r2 第 3.3 与 3.7 节](https://github.com/Newchanlun/NewChanlun/blob/1aa7546fe5489fb50a19d6c3c13cfc520207ed15/evidence/2296-ruling-r2/w2-2296-ruling-r2.md) 为准。

| 条目 | 结论 | 验收证据与边界 |
|---|---|---|
| 2627-1，两个字面命题之否定 | 已入库。裁定第 3.3 节明确指 B-9 的两种标准化连续性命题，不是清点推测的 R-7 两条，也不是 B-6 与 B-8。 | `Chan.Audit.Math.LiteralRefutations.refute_b9_standardizedStrokeSegsAlwaysConnectedLiteral`、`Chan.Audit.Math.LiteralRefutations.refute_b9_standardizedAlwaysConnectedLiteral`，基线两证均重新通过类型检查。R-7 否证继续属于 B-7，三条分别是 `Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral`、`Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral_by_f6` 与 `Chan.Audit.Math.MainlinePenRefutations.refute_b7_penOnlineStateAlwaysSomeLiteral`，也在基线重查通过。 |
| 2627-2，主线与字面版的撤回次序 | 起草 `Chan.Audit.Separation.SegmentRuleSeparation.plan_no_gap_third_pen_does_not_revive_mainline`。 | 裁定第 3.3 节的原六笔链从点 K 线重新生成，价格统一乘四。在无缺口切点 8，后续第二笔到 12 时主线撤回，第三笔到 0 不会使它复活；锁定字面层无缺口分支的第一项仅凭第三笔破首笔终点便通过。第二笔改为到 8，主线和字面层均确认。内核另检主线完整切迹，确认主线确实没有在交接处切开。清点以有缺口的分支解释这一项不合原裁定：在该分支锁定字面截停保留创新极值笔，见 `S6.locked_literal_keeps_breaking_pen`；相应的严格先撤回对照由 `S6.rollback_priority_on_same_pen` 另证。 |
| 2627-3，P1-1 与 P1-2 | 起草三条内核见证。 | 裁定第 3.7 节明确 P1-1 是合并方向，见 `Chan.Audit.Separation.SegmentRuleSeparation.plan_p1_1_containment_direction`；P1-2 是六根的数法与新老笔三种读法，见 `Chan.Audit.Separation.PenRuleSeparation.plan_p1_2_six_raw_bars_not_six_between_extrema` 和 `Chan.Audit.Separation.PenRuleSeparation.plan_p1_2_merged_six_new_not_old`。沿用裁定两条点价序列及特征列编码。P1-1 的观察不是新的方向裁定。 |

### 字面声明建议

附录三项现有锁定声明已足够，建议本票不新增字面声明。严格先撤回的有缺口控制臂也已有 `Chan.Defs.Base.observeBreak`，不另立锁定副本。历史逆势跳空需先确定同一输入域和生成接口；在此之前不写自由标记式签名。

### 归档方案

#2557 的做法区分错误路径的回归和并存读法的分离。后续回链确认 #2574 已登记 42 个名字，文件仍在 `ChanTest/`，真歧义是否另移留给冻结。两个方案：

1. 保留旧 `ChanTest` 的 W9、W9Pivot、SegLand 26 格和笔状态回归，台账引用其全限定名；新审计文件中只重述本票增加的观察量，例如 W9 固定候选切换两条非主配置、W9Pivot 固定确认门以及新增原始 K 线输入。推荐此方案；不破坏任何已有回归名。
2. 若主控决定把特定真歧义移入 `Chan/Audit/Separation/`，先在审计层用仅依赖 `Chan.Defs` 与合规审计模块的可计算输入重述；原测试需要保留接口时从 `ChanTest` 引入或转引新的审计模块。不要从 `Chan/Audit` 反向 import `ChanTest`。只有确定弃用旧名时才另调台账，不把错误回归或第 79/81 课整张判例表机械搬过去。

核对基线 `verification/precheck/precheck.py` 的 `ROLES`：`audit` 可增 `Audit/{Math,Separation,Cases}` 与 `ChanTest`，改台账与 `Audit/Literal` 属 `decl`。基线 `verification/runner/run.py` 的 `allowed_edge` 在审计道只允许基础、证明或审计道的本地依赖，不允许 `ChanTest`；`ChanTest` 可以引用审计道。草稿只有前向导入；受锁模块不引用草稿。这里只做路径和导入层核对，不代替入库七步闸门。

## 观察与定位订正

1. 清点的 B-6、B-7、B-8、B-9 锁定声明及上述实际援引的基线见证已在所钉提交重读。清点把 W9 系列一概写成经过全部主干基底流水，需细分：`Closeout2321Regressions.syntheticPens` 用分组 `scanFractalsFrom` 与 `connectPivots`；`Fm10dBaseRegressions.zigPens` 走 `singleFractal` 与 `connectPivots`，不是统一行情的 `klineNormalize → parsePens`。仍是结构化笔表的有效回归；新 W9 路径则真正经过这两个主干入口。原 `SegLandCases.pensOfRat` 确实做了端到端计算，其 26 格只锁主线切点及终结方式，不证明配置分离。既有 `ChanTest.OrderIntervalsWitnesses.flat_loses_gapUp` 与 `flat_loses_gapDown` 只说明常值量化抹去缺口，不证明容差不传递或实际成笔翻转。
2. B-9 基线反例笔表的前段与后段在独立字面模型中通过相邻破坏检查；这不推得主干会在同一候选切段。新增主干数据特意在后段更高价出现之前让前段确认。历史 `ChanTest.SegLandCases.segland_main_lesson79_actual_highs` 只核后段高低，不直接比较标准化前后的连接价。
3. B-8 清点简称「上证」，库存的条目记录原文标的未写明。38 GiB/20 GiB/37 GiB 是开工时读数，不据此推断其他任务行为。独占依赖副本 7.3 GiB；其唯一符号链接是 Batteries 包内文档指向本副本的包内文件，复核见 `logs/prepare-verified.log`，未回指金源。
4. 计划附录已凭票面指纹复原，裁定 r2 已从证据分支取回。总计划全文 `FM-MASTER-PLAN-v2.md` 不在本机票面路径，本次沿用 #2627 明订的第 5.2 节判例例外。附录三项都已对上，无待核的代号。
5. 新 Lean 文件没有新增原文课行号。文中具名原文定位以 `docs/chanlun/text/blog/` 正本为准；此任务不变更两份台账、语句锁或业务分支。具体见证用 `decide` 或 `decide +kernel`。全称否证由具体反例推出，B-8 任意正整数容差另有完整算术证明。

## 留有 sorry 的完整签名

无。

## 起草文件 SHA-256

```text
fdfe2724fa2c5b445c8be3294839184403a73f642831a6b26bf1433fb2746d49  draft/formal_math/Chan/Audit/Cases/SegmentStandardizationCase.lean
723541e4e4c2c5e787a1204305703b6a166f328c8fdefe73a2f4c01acd39a0a1  draft/formal_math/Chan/Audit/Math/PrecisionRefutation.lean
4e8b478b98697c7738b98a852a92f83edbbc13afcd768783566478cd8db0ad52  draft/formal_math/Chan/Audit/Math/SegmentBoundaryRefutation.lean
318d0595dc3a847e8bfb4a06b7efb2526de785a4764e2b998e10497a55ae5d7a  draft/formal_math/Chan/Audit/Separation/PenRuleSeparation.lean
f6eec495213bf1afd1e0bbaf7e755949dd9a001161d8ec7c86ef85c101877d85  draft/formal_math/Chan/Audit/Separation/SegmentRuleSeparation.lean
```
