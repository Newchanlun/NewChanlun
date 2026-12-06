# 票 2474 第五步独立审计

## 一、总评

**结论：可作为修改主干的部分证据，不足以据此选定唯一切法或原样采纳替换补丁。** 固定主干为 405fb24662acd41e689149b9f3dd318ab6b2e6e9。候选的 26 格、原始切片有效性、确认行延拓稳定、燃料无关、良构，以及移植后五库 59 模块零编译失败，均有独立证据。四个判例约束和一个稳定性约束可用于排除指定的单项恢复版。

**不能用于裁定的两项推论：**「除并列外不存在剩余选择」被九笔见证及四个新的一般定理反驳；「重新编过即可沿用旧对照与证明」被非主配置逐项求值及依赖检查反驳。八笔还足以区分主干的并列基准与 SegMin；一致域只给充分条件。建议裁定人分别记录并列基准、确认笔包含边界与次数、非主配置是否随改，之后再判断正式移植。这里不替裁定人选规则。

## 二、R1 至 R11 逐项

### R1　重编与卫生：支持

开工时内盘余 29 GiB，外盘余 83 GiB。从空的项目构建目录用原版 Lean 4.36.0、原五个 Lake 目标及只读 packages 冷编，严格模式 3794 项通过。129 份项目 Lean 源连注释查七个完整标识符均为零。八个第五步模块按环境的模块索引遍历 thmInfo，而非只搜具名 theorem：992 条，566 条公开、426 条私名，越出 propext、Classical.choice、Quot.sound 子集者零。此数字属于八模块，不是整套数学库。见 logs/build.log、logs/hygiene.log、logs/axioms.log。固定提交 405fb24662acd41e689149b9f3dd318ab6b2e6e9 的 GitHub 根树与本机 Git 对象相同；由该对象直接导出的 27 份 Chan/Defs 与 NEW4 文件名、字节相同，diff -rq 无输出。替换只施在 build/formal_math 中。

### R2　20 项对照：不支持「独立选择恰有六项，且无遗留选择」

按作者选定的粗粒度，2、4、10、12、13、17 六组能定位旧主干与 D3 的主要切点行为差别。其余并非还有一套相反的分界前归并方向、缺口判法、观察栈、自动起点或开放尾段发布规则。原实现 Segment.lean:54 至 85、112 至 159、225 至 255 与 Combo.lean、ComboVariants.lean、Step5Variants.lean 可逐支对照。19 仅在同一工作列上取相同的最长合法开放段；上游改写余列后，开放段在原坐标上当然可能不相同。5 和 20 是表示与坐标差别。20 行逐项对照及定理索引在 R10。

六组不是独立选项数目的证明。最明显的是 13 管要不要改写确认笔，14 管要改时用闭包含还是双端严格包含、一次还是递归。主干根本没有这个操作，因而没有可供「恢复」的闭边界或次数。Step5Table26.v14Strict_26_eq_d3、v12aSweep_26_eq_d3、SegMin.v12aSweep_rawValidAll、v12aSweep_stable 和 CompareA.segMin_vs_v12aSweep_11pen 把这层区别变成可检验的事实。12 中「准并列」与「并列时破哪个价」也分得开。在这 20 项的逐支对照中没有另找到第七个与上述六组并列的顶层开关，不等于没有第七个有行为后果的选择。

归因程序并非独立的完备性检查。drafts/Step5EnumFull.lean:63 至 102 对所有候选比较两个 break 返回值；凡不同且有缺口就记第二种，无缺口就记首因，并未逐笔查到竞争或并入事件，也不要求该候选获胜。例见 R4 的八笔：确认之前是并列分支如何解释改变了结论，该程序仍记首因。赢家相同而有并入时，程序用下一段整条轨迹有无变化归类；两种并入都发生时按「全无、仅首笔、两者皆有」的固定次序比较，未测仅确认笔这一反事实。随机程序同理。故「其他零」是分桶结果，不能用于排除桶内的新规则。

### R3　五个单项恢复：支持但须加限定

逐支看 Step5Variants.lean:26 至 105、300 至 340 和 ComboVariants.traceD3。V2 在 D3 的 turned 上加原始 base 门，不把 12 的等号一起打开；V4 只把观察器换回先撤回顺序，保留 D3 约化；V10 使第一笔 cut 恒为原笔、extra 为零，并相应换算后续下标，观察器内同侧归并不动；V13 仍用原首笔 cut，仅取消随后对确认笔的 edit；V17 在全余列上按 n 选，找到 n 后仍回放最短确认前缀取 k，以同一 cut 和 reduceB1 接续。这里的「单项」指语义机制，不是只改一行。经内核的 v2/v4/v10/v13_diffs_and_eq、v17_26_eq_d3 与各 score_r2_* 给出：

| 恢复项 | 失败格 | 实画四格失败 | 正文改图五格失败 | 结论 |
|:--|:--|--:|--:|:--|
| 2 原始远端 | 79 上、下、下改、上甲、上乙 | 2 | 1 | 九格仍排除 |
| 4 先撤回 | 81 图一 g、图二 g | 0 | 2 | 九格排除，仅看原图不能 |
| 10 不并首笔 | 79 上、下改、上甲、上乙 | 1 | 1 | 九格仍排除 |
| 13 不并确认笔 | 79 下 | 1 | 0 | 九格仍排除；不推出只能并一次 |
| 17 切点优先 | 无 | 0 | 0 | 由延拓稳定排除，不靠判例 |

只在 D3 的其他条件固定时这样排除，非唯一算法证明。CompareA.item17_v17_rewrite_and_cause4_13pen 的顶点为 [2,4,2,8,6,7,4,8,3,6,1,5,4,6]，前 12 笔闭 0→7 N，追加一笔后 V17 的首闭段变 0→3 F；SegMin 仍为 0→7 N。item7_main_rewrite_12pen 的 [0,7,6,8,2,4,3,8,4,8,3,8,0]，旧主干前 11 笔闭 0→7 N，追加第 12 笔改闭 0→3 N。两例均证笔数、解析顶点与共端、精确段摘要。13 是找到的 V17 反例长度，不是所有价位上的最短定理；作者全枚仅到 11 笔，不排除 12 笔。338 的抽样口径见 R6。

### R4　并列：不支持「忠实恢复主干」；支持这是有理由的项目选择

旧 observeBreak:119 至 131 先判有无原方向新极值；在第一种，须是反向笔、止价严格越过原始 base，且 turned 已真或起价等于 tip。等于 tip 本身不是突破，等于 base 也不满足严格门。D3 要求 turned，不设起价并列特许。V12a 即 SegMin：turned 或「起价并列且止价严格越过当前中心远端 L」；V12b 把该并列支的远端改回原始 base。两者另外各有相配的 mark 与 cut，不能在工作列里留错被并入的笔。见 Step5Variants.lean:110 至 195、212 至 295。

在六笔 [0,1,0,2,1,2,0] 上，原主干与 SegMin 都先闭 0→3 N，D3 只有 0→5 开放。在八笔 [0,1,0,2,0,2,1,2,0] 上，假设点 2，原首笔 2→0，同侧包含后远端为 1；末笔 2→0 破 1，却只碰原 0。旧主干、V12b 都只有 0→7 开放，SegMin 闭 0→3 N。这两个内核等式是 item12_tie6_valid_and_diff 和 cause1_and_v12b_diff_8pen。后一条直接否定无条件「恢复为主干行为」。

选择 L 的实质理由是普通与并列用一个中心、较强起价不会反而要破更远的价，且 locate_tieL 给出无中间跳过片段的证明，使原始切片有效及延拓稳定有一般定理。V12b 也过 26 格，而且在作者两组样本中反而离主干较近（1,097,066 对 1,431,622；59,470 对 62,455），一般性质尚未证明，不能说它违反。第一步独审 R5、R7、R9 及第三步独审 R3、R4、R8 第 12 行区分了末价真破和起价并列。固定博文 071:30、32 讲破起点或终点的先后，071:42 许可同侧包含；062:22、067:20 至 28 是标准分型的依据，079:60 给一次并后中心。均未能核实有「收窄后自并列价起的笔应破原远端还是当前远端」的正文裁决。081:20 中的 5 与 7 等高是另一问，不能代替这里的等号。

### R5　判例与一般定理：支持但须加限定

这里的“一般”有确切的类型边界。[内核签名](logs/signatures.log) 显示以下四条是对任意 **P : Type 0** 和任意 LinearOrder P 量化。源码写 Type _，不能据此外推到所有宇宙。以下 p 为 List (Pen P)，s、k、f 为任意自然数；H 表示 p.IsChain links（前止枢轴等于后起枢轴），G 表示对每个方向 d、每根属于 p 且与 d 反向的笔，按 d 取的近端、远端分别等于该笔的起价、止价。两方向都要满足；没有全价互异要求。这与第四步有效性和第二、四步稳定性使用的笔链前提一致。

1. SegMin.lean:1768 的 segMin_rawValidAll：H、G 且 s ≤ p.length，则对 runSegMin p s 的每个 (i,j,r)，i < j ≤ p.length，且 segmentOfPens i r ((p.drop i).take (j-i)) 成功。包括开放行；并不声称非空、全列分完或仅凭构造器能鉴别终结标签。
2. :1958 的 segMin_stable：H、G，则 confirmedRows (traceSegMin (p.take k) s) 是 confirmedRows (traceSegMin p s) 的列表前缀，无 k 或 s 的上界前提。:1974 的追加式对拼接后的整列要求 H、G。过滤条件是 confirmIdx.isSome，保整条 Row 等值：切点、终结标签、内部约化笔、记录的确认下标全部不改。confirmIdx 是候选后工作列的相对笔号 k，AbsorbB.rowAt 仅映射 firstPen 与 endVertex，没有把 k 换算为原始全局笔号。主干类型版 segMinTrace_confirmed_stable 则把 s ≤ 旧列长度加回，以 endedBy.isSome 筛选，保整条原始 Segment，里面没有 confirmIdx。两者均不锁开放尾行，也不锁追加原始 K 线后重解析笔的结果。
3. :1072 的 segMin_deterministic：仅需 (p.drop s).length ≤ f，walkSegMin (s+·) (p.drop s) f = traceSegMin p s。它是足量燃料无关；不要求 H、G 或起点合法，也不保证总能分出一段。
4. :1265 的 segMin_wellformed：H、G 且 s ≤ p.length，令 rs = traceSegMin p s。对每个 r，工作长度 3+more.length 至少三且为奇数，s ≤ firstPen，firstPen+3 ≤ endVertex ≤ p.length，原覆盖长度 endVertex−firstPen 为奇数；相邻行原坐标首尾接上、首笔反向；若有首行其 firstPen=s；去掉最后一行后每行 endedBy.isSome。不声称最后一行必开放，也不要求覆盖整个末尾。

Step5Table26 的 26 条 segMin_* 等式逐个比较 runSegMin 与 runD3 的三元摘要，d3_26_eq_c7 与 score_r2_segMin 给来源及 4/4、5/5、17/17。另在 [独审九格](drafts/Witnesses.lean) 不引用任何预设得分，直接用 decide +kernel 锁 segMinTrace 的输出字面值。N 为第一种结束，F 为第二种结束，O 为未确认：

| 输入 | 主干类型输出，依次为起点、终点、终结类型 |
|:--|:--|
| 79 上图 | 0→3 N，3→8 N，8→11 O |
| 79 下图 | 0→3 N，3→10 O |
| 81 图一 a | 0→9 O |
| 81 图二 a | 0→9 O |
| 79 下改 | 0→3 N，3→8 N，8→11 O |
| 81 图一 d | 0→9 O |
| 81 图一 g | 0→3 F，3→6 N，6→9 O |
| 81 图二 d | 0→9 O |
| 81 图二 g | 0→3 F，3→6 N，6→9 O |

26 条候选等式都是固定有理数输入、固定 start=0、无前提无自由量词的封闭等式，比较的是切点与终结类型的列表。全表的其余格：79 上甲、上乙同上图；81 两图的 a 至 f 各为 0→9 O，g 至 i 各为 0→3 F、3→6 N、6→9 O；078:52 为 0→9 O；067:28 向上、向下各为 0→3 N、3→6 O。含每格输入和字面预期的清单见 drafts/Patched26.lean 的 allCases。上表前四行是实图，后五行是作者讨论的改图。079:58、60、62、64 及 081:20、22、24 确认的是段数、相应破坏类型或未完成状态；081:20 中有网友判断，作者在 22、24 行认可。精确价位、全部编号和 O 的输出方式来自固定编码，不逐字段冒充博文原话。

### R6　分歧及其归因：支持但须加限定

数的是三元组列表不同的**输入链数**。价格 0 至 5，向上、向下开头都枚举，严格交替，可非相邻同价；固定的是算法起笔下标 start=0，并非第一笔的价格恒为 0。按末价递推独立得到 1 至 11 笔共 12,377,622。作者报分歧 1,431,622（11.566212%）。[独立计数程序](drafts/Recount.lean) 不调用作者的统计结构，复算首十个二笔前缀下全部后代，1,260,138 条中 239,164 条不同；作者第一进度点另预置全部 30 条一笔链，故读作 1,260,168 / 239,164，吻合。没有把抽核说成独审重算全部短链。

随机部分同种子、两起向、每档每长度每方向 4,000 次，长度 12 至 24。独审复算了全部 26 档：P8 为 32,849 / 104,000，P16 为 29,606 / 104,000，总计 62,455 / 208,000（30.026442%）；旧主干单笔追加时已确认三元组不再为前缀的分别为 154、184，合计 338。是样本频次，不是行情概率；不预设生成轨迹互不重复。见 [汇总](logs/counts.log)、[逐档](logs/batches.log)、[首档](logs/random-first.log)。

作者的标签为 F 首笔观察或并入、C 确认笔并入、S 第二种观察、T 时刻优先，顺序为 F/C/S/T。短链作者桶数 905,866 / 523,680 / 2,076 / 0，多因 0，其他 0；长链 30,610 / 28,985 / 1,160 / 809，多因 891，其他 0。两组各自加回分歧总数。「其他为零」可作其分类器的计数，不能作独立因果结论。diffBreakKinds 连未胜出的候选也查；触发返回不等后仅按是否有缺口命名，未做相应单规则干预。按时刻的标记来自 sKey 与同观察器按位置选的 pT 比较，两个归约同时有效时按指定次序比较输出，详见 R2。第一个八笔见证本身兼可由 12 的并列基准解释。

两条定理是 SegMinAgree.lean:894、902 的 segMinTrace_eq_main_of_agreePath 和 segMinTrace_eq_main_of_globalAgree。对任意 P : Type 0 的线序、p、s，前提 H、G、s ≤ p.length，再分别要 AgreePath (p.drop s) (p.drop s).length 或 GlobalAgree p。结论均为 segMinTrace p s = segmentTrace .main p s，确是 List (Segment P) 全字段相等，不仅段数相等。StepAgree 对所有可枚举长度的候选（含非赢家）约束：入口有效的无缺口扫描，在撤回前第一根反向笔就须严格破原 base；有缺口扫描不得同笔双确认且创新极值；赢家之前不得有更小且主干可构成段的候选；赢家的确认笔并入量须为零。AgreePath 只查沿选中尺寸 drop 到的余列，GlobalAgree 查所有后缀。前提没直接假定输出相等，有实质内容，但比日常所说「四类现象没改变输出」强。[独审六笔](drafts/More.lean) 在 [0,1,0,2,1,2,1] 上，两个 Segment 列表相等却不满足起始 StepAgree。见 [内核结果](logs/agree-counter.log)。四个摘要分歧的证人不等于证明每个恰只违反一条形式前提。

| 程序标记 | 输入顶点 | SegMin；原主干 |
|:--|:--|:--|
| 仅 F | 0,1,0,2,0,2,1,2,0 | 0→3 N、3→8 O；0→7 O |
| 仅 C | 0,1,0,2,1,2,0,1,0,2 | 0→3 N、3→8 O；0→3 N、3→6 N、6→9 O |
| 仅 S | 0,1,0,3,2,3,0,2,1,4 | 0→3 F、3→6 N、6→9 O；0→9 O |
| 仅 T | 2,4,2,8,6,7,4,8,3,6,1,5,4,6 | 0→7 N、7→12 O；0→3 F、3→10 N、10→13 O |

输出逐一由 Step5CompareA 中 cause1_and_v12b_diff_8pen、cause2_only_diff_9pen、cause3_only_diff_9pen、item17_v17_rewrite_and_cause4_13pen 内核检查。用原分类函数重新评估同顶点的整数链，四组标志逐组恰有一个真（logs/class4.log）。独审遍历同一价格域全部 1 至 7 笔的 81,224 条链，无任何差异；至 8 笔的 285,406 条链仅 F 为 5,424 条，其余标签为零（drafts/ShortMin.lean，logs/short-min.log）。配合三条见证，F、C、S 在这个有限域的首次长度是 8、9、9。第四组是已采样见证，不是全域最短下界。

### R7　接主干 Segment：支持但须加限定

SegMinMain.lean:35 至 40 的入口是 (traceSegMin p s).filterMap (rawSegmentOfRow p)。每行取原始半开切片 [firstPen,endVertex)，以原 firstPen、原行 endedBy 调主干 segmentOfPens，**不是**把工作行的 Segment 强制转型。这个函数本身会跳过构造失败的行；在 R5 的 H、G、合法起点及 Type 0 范围内，rawSegmentOfRow_of_valid、segMinTrace_length_eq 与 segMinTrace_proj_eq 保证一行不失，切点和终结类型完全等于 runSegMin。

segMinTrace_segment_fields（:122）对输出中的每个 s 证明：a::b::c::more 正是原切片，右端不越原列，penSpan 的首、末为 firstPen、firstPen+2+more.length；原前三笔有公共交，more.length 为偶数，原笔链交替且相邻共枢轴，按首方向末价严格越过首价。segMinTrace_toSeg_extrema（:153）再证 hullOfPens 原切片 = some (s.toSeg.range, s.toSeg.source)，每根笔的低价不低于 lo 且有笔取到 lo，每根高价不高于 hi 且有笔取到 hi。source 是原笔跨度的合并。这是输入笔的实际高低，不声称还原没有喂给函数的所有原始 K 线数据。

Step5MainCheck.segMinTrace_lesson79_four_highs 与 segMinParseSegments_lesson79_four_highs：四行均为 3→8 的已确认向上段，主干接口区间依 79 上、下改、上甲、上乙为 [4,12]、[2,10]、[4,12]、[8,24]；相应旧 D3 工作段的高点为 11、9、11、22。修复的是上层区间，不是把切点搬到价位最高的笔。

### R8　替换试验：支持但须加限定

从固定提交的 Git 树单独导出 formal_math，补丁以零模糊度施到其中唯一一份 Segment.lean，不拿作者的试验目录当基线。以同一只读依赖缓存、全新项目产物和 --wfail 重编 Chan、ChanTest、ChanDyn、ChanChallenge、ChanExplore 五个 Lake 目标（见 build/formal_math/lakefile.toml、evidence/modules.txt、logs/replace.log）；3654 个 Lake 任务成功。清单含 Chan/Audit。除主干既有 59 模块外，独审另写 drafts/Patched26.lean，直接对补丁后的 segmentTrace .main 从判例输入验证 26 个字面输出，均经内核，不借用研究候选的输出。**这是 26 个主线实例，不是移植前后的全称等价证明。**

**语句锁。** 用固定提交自带的 verification/auditor 导入 59 模块，从旧、新环境分别取声明的规范序列化。旧环境 3424 个与固定锁全部相同；新环境 3472 个，**改 10、删 0、增 48**。完整逐名名单在 [锁差分](logs/lock-diff.log)，以下共用前缀 Chan.Defs.Base，花括号表示逐个展开，裸名与后缀分开计数：

* 改：isExtremeVertex、nextSegment、nextSegment.{match_1,match_3}、observeBreak.{_f,_sunfold,_unsafe_rec,match_3,match_5}、segmentTrace。
* 删：无。
* 增：SegMinCut、SegMinCut.{_sizeOf_1,_sizeOf_inst,apply,casesOn,ctorIdx,extra,head,mk,mk._flat_ctor,mk.inj,mk.injEq,mk.noConfusion,mk.sizeOf_spec,noConfusion,noConfusionType,rec,recOn}；atTimeSegMin、atTimeSegMin.{match_1,match_3,match_5}；cutFirstAbsorb、cutFirstAbsorb.match_1；editConfirmOnce、editConfirmOnce.{_f,_sunfold,_unsafe_rec,match_1,match_3}；markFirstAbsorb、markFirstAbsorb.{_f,_sunfold,_unsafe_rec}；observeBreak.match_7；segMinSizes；segmentTrace.walkSegMin、segmentTrace.walkSegMin.{_f,_sunfold,_unsafe_rec,match_1}；shiftPos；splicePen?、splicePen?.{_proof_1,_proof_2}；sweepConfirmOnce、sweepConfirmOnce.{match_1,match_3}。

isExtremeVertex 的源码未动，锁内引用的匹配器由 observeBreak.match_5 改为 match_7；作者名单中的 observeBreak 本名及 observeBreak.match_1 均不在改锁名单，作者未列出的 isExtremeVertex 却在。observeBreak 本名不在变更名单，实施它的递归声明却已改变。因此既不能按锁名数改动算独立语义改动，也不能据本名未改判语义不变。以旧锁验新产物不能通过；没有声称跑过发布七步门禁。

**哪些旧证明实际会看切点？** [声明依赖检查](drafts/Dependencies.lean) 对这四个名字求 59 模块内类型和定义体的反向传递依赖（含私有声明），新旧完整输出见 [旧](logs/deps-before.log)、[新](logs/deps-after.log)。旧版调用链为 observeBreak、segmentBreak、nextSegment、segmentTrace.walk、segmentTrace、parseSegments，到 Instance.lean:57 的 segmentBase；此外是自身的编译器辅助声明。补丁增加了 atTimeSegMin 和 walkSegMin 路径。**两边均无旧内容定理或 ChanTest 见证依赖这四个函数。** Chan/Proofs 五个模块证的是接口、上层塔、规范历史或 FM10b 分支的性质；ChanTest 的 Probe 只检门禁能读私有证明 (1 : Nat) < 2；其余四个是 Fm10b 的选择、信号、奇偶与完备性测试。五者均不以这套具体笔链划分的计算值为待证。不是原有 26 个测试碰巧切得一样，而是旧测试没有锁住这些输出。segmentBase 的 build 可执行，但其类型只要求输出 AltSeq，不能读作切法证书。

**字面靶。** Chan/Audit/Literal/PenAndSegment.lean:259、275、294 的 b6_case1IgnoreBoundaryBanEquivLiteral 是待检的 Prop 定义，不是已证的等价定理。输入是两列 KBar，限制合法、同侧相邻不包含、向上候选、无缺口且候选附近满足严格高点次序。两边都在原始 before.length 这个位置查标准化后的顶分型；一边全局按方向追踪，另一边分侧并分别初始化方向。没有调用上述四函数，不看实际切点、两种情况的优先级、并列确认或后续并入。替换后仍能用作其所声明的局部比较靶，不是 SegMin 遵守全部包含规则的验收。OrderAndCenter.lean 中 B-2 的 b2_reply019ConnectedThreeAlwaysOverlapLiteral、b2_reply019NoBoundaryOnlyOverlapLiteral、b2_lesson67SameUpSegAlwaysOverlapsLiteral 与 B-9 的 b9_standardizedStrokeSegsAlwaysConnectedLiteral、b9_standardizedAlwaysConnectedLiteral 同样是独立字面模型。其 segCase1InsideScanBool、segTakeThroughNewExtreme 等按自身价位和前缀计算，不是调用新旧解析器；不能直接把其反例记在主干名下。

**对照臂确实变了。** 新 segmentTrace:319 虽只为 .main 选择带原坐标映射的 walkSegMin，其他配置的旧 walk:329 却调用了全局替换的 nextSegment，共用的 observeBreak 也变了。独审同一源码 [ArmProbe.lean](drafts/ArmProbe.lean) 分别在两环境执行：九笔 [0,1,0,3,2,3,0,2,1,4]，旧版四配置全部仅 0→9 O，新版四配置全部为 0→3 F、3→6 N、6→9 O。另八笔例的 extremeVertex 配置、十三笔例的 anyThreePens 与 eachTurningPoint 组合亦改变，见 [替换前](logs/arms-old.log)、[替换后](logs/arms-new.log)。非主配置并未获得同一份主线稳定性证明，而且其递归不传已约化工作列。故「59 模块、零既有定理失败」成立；「只改 .main／原有非主配置仍可按原义使用」不成立。

### R9　文档串和两份台账：不支持原文原样沿用

下表以 build/formal_math/Chan/Defs/Base/Segment.lean 替换后行号定位。建议文字描述**这个补丁**，不是提前批准它。引用继续署原课，解释性的实现选择另署票号。

| 位置、需处理的原句 | 可直接替换的文字；引文归属 |
|:--|:--|
| 12 至 17「先出现越过第一笔结束位置的同向笔则成立」 | 「无缺口且采用 thirdPenBreaksFirst 时，创原向新极值先撤回；反向笔使同侧标准列形成所需转折，或从假设顶点并列出发并严格突破当前中心远端，才确认。anyThreePens 在入口三笔、共交等前提满足后另判后两笔未越过转折点。」071:30、32 留作先破关系的出处，067:194 明标答疑，不把并列或基准 L 写作原话。 |
| 23 至 27「无在审假设时……依次作为假设转折点」 | 「从指定起点枚举三笔起的奇数长度；eachTurningPoint 不附加新极值门，extremeVertex 附加该门。不同候选可在同一观察前缀上竞争，先取首次可确认的前缀，同前缀取较短候选。」071:38 支持假设检验，未规定竞争次序；081:222 仍注明答疑。 |
| 33、40「两处分歧均按正文写死」 | 「配置选择突破确认门与待破坏顶点门；.main 取 thirdPenBreaksFirst 与 eachTurningPoint。工作列如何并入、并列基准、同笔冲突顺序以及多个候选的选择另述。」配置二元组是事实，所有端点细则均系正文不是事实。 |
| 45「笔下标用原笔列的坐标」；52「偏移量给出输入切片首笔的位置」 | 「penSpan 是当前传入的笔列坐标；offset 是该坐标系中的起点。主线工作列可能已并笔；最终 Segment 的 firstPen 和切片由 pos 映射回原列。」067:16、18 仍说明为何取这些笔，不负责映射。 |
| 105 至 107「先创原方向新极值便撤回候选」；「先破首笔终点才确认」 | 「无缺口先查原方向新极值，再按当前同侧标准列及并列分支确认。有缺口时先更新两栈；若两个信号均已出现，本笔即确认，否则才因本笔创新极值而撤回。不要求填补缺口。」保留 071:32、067:46、078:52、54；增引 081:20、22、24，分开获认可的读者判断与作者回应。 |
| 225 至 231 原 nextSegment 的「在指定起点逐一试奇数笔候选」文档与 071:38、079:58 落在新结构 SegMinCut 上；304 的 nextSegment 反而无文档 | 将算法文档与两条引用移回 nextSegment。给 SegMinCut 单写：「head 是下一工作列首笔；extra 是从余列额外跳过的工作笔数。」给 markFirstAbsorb、cutFirstAbsorb、sweepConfirmOnce 分别写清取确认前标记、保起换止、闭包含只作一次；079:60、64 只支持对应图例，不支持任意并列或递归次数。 |
| 314 至 356「输出原始线段记录；每次确认至少消费三笔。开放末段没有后继」 | 该句保留，补：「.main 在工作列选段，用 pos 将半开切片投回原列构造 Segment；下次选择在并入后的余列上。其他配置迭代新 nextSegment 但不传递这种余列。」给 walkSegMin 说明原切片构造失败时跳过本行。065:48 支持至少三笔，不是映射或不会跳行的根据。 |

75 至 85 的「同侧归并、第二特征列不带第一种的跨界禁令」，87 至 92 的缺口分型，Segment 字段与 Segment.toSeg 的凸包，377 至 384 的指定起点和真实凸包仍符合本补丁。071:42、078:54、065:48、070:48、077:62 在这些声明上有意义，不宜挪给算法并列裁决。079:58 支持固定所讨论的历史，不足以证明项目给定任意 start 的行为唯一。

两份台账需同改的是 HISTORY.md 的修订摘要与 formalization.yaml 的 history_revision，字面命题和引文则按自身模型保存：

| 条目、原句或范围 | 建议替换或保留 |
|:--|:--|
| B-6，HISTORY:10，YAML:339、458，「确定性双情况状态机……同侧按方向归栈……字面比较靶」 | 改为「给定笔列与起点，按前侧末标准元素和后侧首笔的缺口分两种；第一种分界两侧不跨界归并。主线按确认前缀选候选，余列并笔后按原坐标输出。b6_case1IgnoreBoundaryBanEquivLiteral 单独比较受限向上情形在原始分界位置的顶分型，不比较主线分段结果。」保留 K 线跳空另行处理、064:26 的另一原文；「须专裁」在裁定尚未作出时仍真，只能待正式选择后写具体口径和票号。 |
| B-9，HISTORY:13、YAML:717，「保持先破撤销优先级不变」 | 改为「无缺口遇原向新极值先撤回；有缺口在同笔先判两列分型，未确认才撤回。分段切点、原覆盖凸包、端点即极值标准化是三个不同对象。」该原句对 F 分支已假。 |
| B-9，YAML:631，「共享的特征序列真实破坏判定……首次创新高/新低后截停」 | 改为「在独立字面模型 segPairConfirmsDestructionBool 中，第二种只观察至包含首次新极值的前缀；其标准化连通靶不是 segmentTrace 的实现或证明。」保留字面价序与两项命题名。 |
| B-2，HISTORY:6，YAML:90、99、140，「在 071:32 完整线段规则下」 | 改为「在本条编码 071:32 等条件的字面模型下；三段或同向笔重叠另由数据谓词判断。此处未证明新主线切段也给出该字面反例。」保留 b2_upTripleNoBreakPriorLow 充分条件。 |
| 其他涉段条目 | B-5 叙述四基底的抽象输入接口，B-27 区分术语用途，不声称具体切点未变。B-8、B-41 的 YAML:578、2370 是引用原课谈读图误差，不是当前算法说明。以上不因本补丁改写。 |

### R10　裁定用的 20 项登记：不支持「没有剩余选择」

此表以第三步独审 R8 的二十行为键。对照第一步独审 R3 至 R9 的原典及固定图表、第二步 R2、R5 至 R7 的稳定性与 D1/D2/D3、第三步 R3 至 R8 的等价范围、第四步 R7 至 R11 的原始切片与 16 笔反例；最终以下列第五步内核或定义为准。「逼」指固定其他规则后的单项恢复被排除，不表示博文唯一指定这段程序。简记 A 为 NEW4/ChanTest/Step5CompareA.lean，T 为同目录 Step5Table26.lean；M、G、V、B、C 分别为 NEW4/ChanExplore 下 SegMin.lean、SegMinMain.lean、Step5Variants.lean、AbsorbB.lean、Combo.lean；主为 NEW4/Chan/Defs/Base/Segment.lean。没有独立全称等价定理之处列实际核查的定义，不把例子说成定理。

| 项 | 主干现行对 D3；供裁定的状态 | 文件与定理或定义 |
|:--|:--|:--|
| 1 分界分侧 | 相同：分侧起栈，不跨假设点合并 | 主.segmentBreak，C.breakPure81；A.item1_8_9_entry_gate_none 仅证入口空分支 |
| 2 第一种的确认基准 | 原始 base 对合并中心。V2 败 79 五格，其中上、下、下改属于九格 | A.item2_witness_79_upper；T.v2_diffs_and_eq |
| 3 第二特征列 | 相同：按反向处理同侧包含，第三元素回补不降为第一种 | 主.observeBreak，C.observeBreakFractal81 |
| 4 第二种同笔冲突 | 撤回优先对分型优先。由 81 图一 g、图二 g 两个改图排除 V4，实图未区分 | A.item4_witness_81_g；T.v4_diffs_and_eq |
| 5 实际价域 | 主干原切片、D3 工作段。上层读原覆盖极值是接口要求，不搬切点；SegMin 已补 | A.item5_d3_row_vs_segMinTrace_high；G.segMinTrace_toSeg_extrema |
| 6 合法段门 | 原列直接构造对工作列构造；H、G、合法起点下原切片都合法，非切点差异 | RawValid.lean 的 segmentTrace_rawValidAll，D3RawValid.lean 的 d3_rawValidAll，M.segMin_rawValidAll |
| 7 稳定、确定、良构 | 旧主干追加可改写，候选有稳定证明；其余性质按 R5 分开，不以能重算代替稳定 | A.item7_main_rewrite_12pen；M.segMin_stable、segMin_deterministic、segMin_wellformed |
| 8 分界前归并方向 | 相同：按原段固定方向回溯合并。允许改方向的 D1 是别一候选，非此处恢复 | 主.pushFeature、stdFeatureSeq；C.breakPure81 |
| 9 缺口的元素和时机 | 相同：左末标准元素对转折后原首笔，当下判，点接触不算缺口；D2 延迟判另算 | 主.hasFeatureGap、segmentBreak；C.breakPure81 |
| 10 首笔并入 | 主干无。V10 败 79 上、下改、上甲、上乙；保首起、换末止是所验实现，图例不决定所有推广 | A.item10_witness_79_upper；T.v10_diffs_and_eq；V.cutAtTieL |
| 11 首笔冻结和传递 | 主干不适用。10 需要把确认前的并入交给后段；纯前向处方有条件等价，不是唯一实现 | Reconcile7179.lean 的 cutForward_eq_reduce_of_fracIdx；V.cutAtTieL；M.locate_tieL |
| 12 突破笔起价并列 | D3 拒绝。主干准并列但仍须破原 base；SegMin 准并列而须破当前 L。此处没有被逼，非无条件同主干 | A.item12_tie6_valid_and_diff、cause1_and_v12b_diff_8pen；T.v12b_26_eq_d3 |
| 13 确认笔并入 | 主干无。79 下实图排除完全不并入；只逼这次效果，不决定所有边界和次数 | A.item13_witness_79_lower；T.v13_diffs_and_eq |
| 14 并入边界和次数 | 主干不适用。闭包含对严格包含、一次对递归均是选择。旧 16 笔反例不能直接迁到 SegMin | 独审 strictMinOn26、strictMin_nineWitness 与 auditStrict 四定理；T.v12aSweep_26_eq_d3；A.segMin_vs_v12aSweep_11pen |
| 15 第二种确认后不改写 | 相同：观察内部可归并，但 F 后首笔与确认笔不再改写 | A.item15_second_no_rewrite |
| 16 双栈和锁存 | 相同：原段方向和反向各一栈，两个已见信号分别锁存；F 要求两者均真 | 主.observeBreak，C.observeBreakFractal81；优先级差别归 4 |
| 17 候选竞争 | 旧按较小切点，候选按较早确认时刻、同刻取较小切点。26 格不逼，V17 十三笔改写由稳定性排除 | A.item17_v17_rewrite_and_cause4_13pen；T.v17_26_eq_d3；M.segMin_stable |
| 18 首段起点 | 相同：调用者给 start，不自动寻找极值起点；越界空 | A.item18_start_ge_len_empty；M.segMin_wellformed |
| 19 开放尾段 | 同一工作列规则相同：取最长合法奇数段，可留余笔，不强制发布整条未完成尾部 | A.item19_openRow_eq_main_fallback；Absorb.lean 的 openRow |
| 20 原笔、工作列与坐标 | 主干原本无需映射。约化后必须保原切片以供上层；具体映射并非唯一，工作确认号不是全局确认号 | B.shift、rowAt；G.rawSegmentOfRow_of_valid、segMinTrace_proj_eq；M.segMin_stable |

**剩余选择的独立反证。** 保持 SegMin 的并列、胜者、起点、首笔并入、确认笔只并一次全部不变，只把确认笔包含下一同向笔的判定由闭包含改为双端严格包含。独审 strictMinOn26 证 26 格输出均相同；strictMin_nineWitness 证在九笔 [0,1,0,2,1,2,0,1,0,2]，闭版为 0→3 N、3→8 O，严格版为 0→3 N、3→6 N、6→9 O，后者与旧主干相同。进一步在与 R5 相同的量词和前提下，独立证出 **auditStrict_rawValidAll、auditStrict_stable、auditStrict_deterministic、auditStrict_wellformed 四项**。入口 auditStrictTrace 用同一 walkTieL 和严格版 reduceB1Strict；其 start=0 的投影就是 strictMin。见 [判例及区别证人](drafts/Witnesses.lean)、[严格包含引理](drafts/StrictExtension.txt)、[其余证明生成](drafts/strict-transfer.py)、[严格编译与四条公理清单](logs/strict-all4.log)。故即使同时要求 26 格和四项一般性质，也选不出「必须闭包含」。对照主干根本没有并入，不能把闭边界列在「与主干相同」栏。另两种剩余选择为第 12 项的并列基准及第 14 项的一次上限；递归对照另有原始有效性与稳定性定理，此处不把未核实的其他一般性质算给它。

### R11　落地风险：支持但须加限定

**宇宙与可见性。** 研究定理实际为 Type 0。固定主干与替换副本的 segmentTrace、nextSegment、parseSegments、segmentBase 则都接收 Type u；Instance.lean:57 以该类型构造四基底中的线段基底。补丁用显式 match 保留了 atTimeSegMin 等入口的多态，见 logs/signatures.log 与 logs/patched26.log。独审最小实验 [UniverseProbe.lean](drafts/UniverseProbe.lean) 证实：同一 Option do 先绑定 Option Nat 再返回含 P 的积，所示写法确实把 P 推为 Type 0；显式 match 保留 u（logs/universe.log）。这是该写法的限制，不是所有 do 都不能多态。Segment.lean:5 是 @[expose] public section；在同模块公开体直接引用新 private 辅助项的最小编译实验按预期失败，Lean 明说须公开才能在此访问（drafts/VisibilityProbe.lean、logs/visibility.log）。补丁采取了公开辅助项的方案，实锁新增 48 条。不因新入口支持 Type u，就自动得到该入口在所有宇宙上的四项一般定理；即使在 Type 0，此替换副本也未导入研究证明或给出整体移植等价定理。

**与 #2500 的先后。** 审阅时该票 OPEN（evidence/issue2500.json）。其设计要给 Seg 追加真实入口价、出口价，方向仍取起笔方向，上层凸包与教义外缘不是端价。#2474 改底层切点并决定从哪段原笔切片读数，两个问题应分开裁。共同接缝是 Segment.toSeg 和 parseSegments：当前主干及替换版都先 map Segment.toSeg，再只传 (range,source) 给 alternateRanges，用首方向重建每一项；研究包装 segMinParseSegments 也走这个投影。**只改 Segment.toSeg 会在下一步丢掉端价。** 必须先定「入口取原片首笔起端、出口取原片末笔止端」等字段合同与穿过重建步骤的办法，再在两票所采用的共同基线上接入；不能用凸包 lo/hi 猜端价。若先接 #2474，#2500 必须在新分段上核端价；若先接 #2500，#2474 的适配与证明必须沿新接口，证明原片端价保留。#2500 的「塔切点不变」仅针对它本身、固定输入基线；#2474 是有意变底层切点。#2500 原型报 44 改、1 删、15 增不能与本审锁差分相加，未能核实合并实施的锁数或测试结果。

**与旧教义对照臂。** 固定定义见 evidence/xianduan.md，固定配置实现在 NEW4/ChanExplore/OldDoctrine.lean 的 scanTriggerLoop、scanOne、confirmedSegments、trace。独审在全部 26 格对 C8（启用 G-4）、C8b（关闭第三元素回补降级）与 SegMin 比较三元组。C8 有 14 格不同，C8b 有 5 格不同；同一组五格都是第 79 课，旧臂以原始基准判、不在 3 切开，SegMin 则因同侧约化在 3 确认。另九格全是第 81 课图二：旧 G-4 在 a、b 有缺口而 c 回触 a 时转按第一种，SegMin 仍按原先有缺口的第二种观察；关闭 G-4 后这九格均与 SegMin 相同。图一九格未见差异。见 [逐格结果](logs/witnesses.log)、第一步独审 R5。旧配置还有受保护的首候选、未决第二种封阻后继等规则，参见旧教义 §7.1、旧实现 scanTriggerLoop；固定图表不是对任意输入已证明的完备差异分类。旧臂传入 start、用独立的开放尾段约定，不能据此把生产动态起点、锁存发布或完整 Rust 行为等同于此 Lean 对照。此审未改生产教义。

## 三、清单之外的发现

1. 有一个和 SegMin 不同、只改确认笔包含边界的候选，同时通过全部 26 格和同样四项一般定理。九笔即可区分。这是对报告首页「唯一」的直接反证，不必从样本误差或博文沉默推论；不据此裁定改选严格版。
2. 替换副本的非主线配置也受影响，三条非主配置与 .main 在同一九笔例上全部改变。这是接口行为差异，不是抽象的未来风险；不应把五库绿灯用作对照臂回归证据。
3. 研究接口和主干移植隔着两个独立问题：研究证明只到 Type 0，而主干入口是 Type u；算法仍为重新写入的定义，主干旧内容定理没有锁它的输出。26 格通过足以支持实例移植，不足以作为全域移植证明。

## 四、产物与日志位置、镜像提交 SHA

审计根目录 /Volumes/AgentStorage/fm/tmp/fm33-pre-2474-audit5/。NEW4/ 为受审源码副本；build/formal_math/ 为从固定提交导出并应用补丁的替换试验；drafts/replace-trial.patch.txt 是相同补丁的文本镜像。build/ 下的环境及构建产物不随镜像同步。两套项目构建只用同一个只读 packages；没复制依赖缓存。

主要可复核入口：

* [原始构建](logs/build.log)、[替换构建](logs/replace.log)、[59 模块](evidence/modules.txt)、[公理](logs/axioms.log)、[语句锁名单](logs/lock-diff.log)。
* [九格内核及两候选](drafts/Witnesses.lean)、[严格候选四证明重建入口](drafts/check-strict.sh)、[四证明结果](logs/strict-all4.log)、[补丁的 26 格内核](drafts/Patched26.lean)。
* [签名](logs/signatures.log)、[分类四证人](logs/class4.log)、[一致域反向不成立](drafts/More.lean)、[计数](logs/counts.log)、[两个版本四配置](drafts/ArmProbe.lean)。
* 固定原文来自 docs/chanlun/text/blog/，evidence/ 中有对应带行号课文、原定义、两张票状态与固定 Git 树号。第一至四步独审分别在相邻 fm33-pre-2474-audit、audit2、audit3、audit4 目录的 AUDIT.md。
* 镜像以提交消息 mirror(pre-research): 2474-audit5 定位；提交 SHA 在同步成功后写入本地本节，提交内容本身不含自己的 SHA。

镜像已推送并读回核对正文与四证明、锁差分和替换构建证据。提交 SHA：`5af59e5e8c0c3b228e74443076354975fd536422`；分支 `wip/fm-pre-research-mirror`。
