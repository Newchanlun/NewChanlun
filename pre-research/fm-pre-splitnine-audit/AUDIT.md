# 九段三分原型：独立审计

**规范走塔时，可以把一个九段升级块记成三块；把它当成对任意历史都只改一处的 `BlockRule`，不成立。** 7 段交替共端链已经给出反例。第 0 层双向合并定理成立；它不约束两塔在不同粗化输入上形成的第 1 层。以下 S 编号按委托书，而非作者报告。

源码简称：SN＝[SplitNine.lean](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine/NEW4/ChanExplore/SplitNine.lean)，L＝[SplitNineLaws.lean](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine/NEW4/ChanExplore/SplitNineLaws.lean)，C＝原件 [CarryNine.lean](/Volumes/AgentStorage/fm/tmp/2296-new4/NEW4/Chan/Defs/Level/CarryNine.lean)，R＝[Rule.lean](/Volumes/AgentStorage/fm/tmp/2296-new4/NEW4/Chan/Defs/Level/Rule.lean)，T＝[Tower.lean](/Volumes/AgentStorage/fm/tmp/2296-new4/NEW4/Chan/Defs/Level/Tower.lean)，K＝[Canonical.lean](/Volumes/AgentStorage/fm/tmp/2296-new4/NEW4/Chan/Defs/Level/Canonical.lean)，Z＝[Center.lean](/Volumes/AgentStorage/fm/tmp/2296-new4/NEW4/Chan/Defs/Center/Center.lean)，TZ＝[TopZero.lean](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine/NEW4/ChanExplore/TopZero.lean)，G＝[Regroup.lean](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine/NEW4/ChanExplore/Regroup.lean)。实验记录位于本报告同目录。

## S1–S9 判定

| 主张 | 结论 | 证据及准确表述 |
|---|---|---|
| S1 | **不支持**（无条件表述） | C:144–160、181–186 忽略历史；SN:36–63、72–110 读历史。七段、无九段升级，也能令 rank 从 `some 0` 变 `none`；非升级普通封顶的 confirmed 也能从真变假。[witness.log:1–5](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/witness.log:1)。同输入、规范走塔的外部块首上，才可称作单变量。 |
| S2 | **支持** | SN:924–928、972–998。两前提均保留时，对任意 `k,i,j,pCarry` 的 rank、confirmed 逐点相等；不要求共端。`fresh` 是状态，不是合法历史证书。 |
| S3 | **支持但须加限定** | SN:1048–1068。须从 `fresh` 出发，`s` 是从 `i` 找到的第一核；唯一尾依次为 `s+3/s+6/s+9`，不是同一起点的三个合法尾。现行只许 `s+9`；三次原型查询均得 2 分且确认，最后归 `fresh`。在 `mid` 处即使重新搜索也有九段，不能重开一组（witness.log:9–10）。 |
| S4 | **支持**（题给的 L0 命题） | SN:1524–1528、1585–1593。同一段列的两条已验证规范行可双向变换；同一 `AltSeq` 上两座 `TopZeroDecomp` 同空同非空，非空时结论只约束首行。L:1068–1073 与 witness.log:17–18 给出实际高层分叉。 |
| S5 | **支持但须加限定** | R:160–167，SN:1772–1775、1803–1807、1838–1844、1892–1898、2155–2165，L:1044–1061。非空合法尾集才要求唯一占优；所有合法块长≥3。存在且切点唯一的是 **TopZero 塔**。四项接口律成立；“同时”定理检查指定的三种历史，以首核 `s` 为基准。 |
| S6 | **支持** | R:74–91，SN:1860–1888。真实第三块 `[6,9)` 合法、确认、没有核；五项依次为 真/假/真/真/真。现行整块五项皆真（witness.log:11–12）。在交替**共端**的九段三分中前两块必含核；去掉共端，中块也可以失败（witness.log:13–16）。 |
| S7 | **支持但须加限定** | [finite4.log:2–6](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/finite4.log:2)、[finite5.log:2–5](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/finite5.log:2)、[comparison.log:2–11](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/comparison.log:2)。九档**非退化**整数链的计数均对上。0.87%–2.41% 是逐档百分比四舍五入；分母是“仅原型的 L1 能成核”的**链数**，不是中枢数或 L1 闭合块数。 |
| S8 | **支持但须加限定** | G:28–36、81–110；[Finite.cpp.txt:63–85](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/Finite.cpp.txt:63)、同文件:118–126。九档逐链都有“与 regroup 切点不同 ⇔ 原型三分第三块无核”；反事实只去掉 regroup 的组内含核要求，切点差异归零。实际 regroup 同时没有普通九段封顶，失败后的切法有三种（[scope.log:3–6](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/scope.log:3)）。 |
| S9 | **支持** | [BUILD.default.log:108–110](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/BUILD.default.log:108)、[BUILD.wfail.log:108–110](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/BUILD.wfail.log:108)、[PUBLIC.log:1–28](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/PUBLIC.log:1)、[AXIOMS.log:1–36](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/AXIOMS.log:1)、[hygiene.log:1–5](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/hygiene.log:1)、[quality.log:1–4](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/quality.log:1)。两次清探索产物后均通过、0 警告；公开定理 23+5，公理全部在白名单内；27 份定义与原件逐字节相同。 |

## 清单 1：单变量成立在哪个接口？

**答：对任意 `BlockRule` 调用，否（阻断 B1）；同一段列的规范行上，是。** R:33–40 的签名没有“past 必须是本规则产生”的前件。下面直接对照 C:38–48、126–186 与 SN:36–115；SN:166–185 给出了代入默认值后经过内核验证的现行分类展开式。

| 环节 | 现行默认档 → 原型 | 是否等价 |
|---|---|---|
| 入口与首核 | `do / carrySeed? p xs (carryStart p i)` → `match firstSeedFrom xs i`。`mayIncludeFirst` 使入口为 i；`searchLead=true`；两边找不到核都返回 none。 | fresh 上等价。首块从 i 而非必从 s 起，前导仍并入首块。scope.log:7 的实际首块长 4。 |
| 越界、下界 | C:146–147 在取得核后查 `j>length ∨ j<s+3`；SN:73、82 先查 `j>length ∨ j≤i`，再查 `j<s+3`。 | fresh 上等价：找到核必有 `i≤s`，否则两边都无值。新增 `j≤i` 在此冗余。 |
| 九段真升级 | C:148–152 先查 `cap≤j ∧ window9`，仅在 cap 内再查 `nineEnd?`；`afterNine` 把它化成 `s+9`。SN:84–88 把 `nineAt` 提到窗口/终点比较前，仅在 `j=s+3` 给类别 1。 | **此处改变选尾。** `nineAt` 已含窗口条件（C:56–63）。清单 1(a)：**是**，现行所有 `j<s+9` 都是 none。SN:649–653、679–689 分开排除了途径二（前缀无提前回拉）和普通块（下一段仍触九段的固定核）；不是看见分支顺序就假定等价。 |
| 九段窗真、升级假 | 现行 `j≠cap` 返回 none；`j=cap` 时 `p.timing=.seeded` 分支在默认档不可达，故为普通类别 0。原型删去该策略分支，直接给 0。 | fresh 上等价；非共端的普通封顶有真输入，不是空分支（witness.log:3–4）。 |
| 途径二、普通截块 | 未被前面选走时，同为 `earlyTimingPullback xs s j && blockExtWithin 9 (xs.extract i j)`；现行的 9 来自 `p.carryBound`。两边随后均在 `cap≤j` 返回 none，否则查同一个窗口与下一段的 `¬extendsWith`。 | 等价。现行另一个 `.seeded` 定时分支不属于默认参数；不要把 cap 上界提前到途径二之前。 |
| 打分与层号 | `carryScore` → `splitNineScore`，只把两个 class 调用的被调函数替换；升类第一尾 2、后续 1、普通 0、其余 none；两条 rule 都不读 k。 | 打分公式同构；输入 class 不同，不能说对任意历史分值相同。 |
| 确认与封顶 | 同为“得分 2 或（开关、atCarryCap、没有更早类别 1）”；C:183–186 的开关是恒真的 `default.timing==.coreBroken`，SN:106–110 是 `state==fresh`，早期候选也改查原型类别。 | 清单 1(b)：fresh 普通封顶**是**，任意历史**否**。在 fresh 真升级处，旧尾 `s+9` 即便满足 atCarryCap，也因更早的 `s+3` 不再通过原型封顶确认。 |
| 历史 | C:144 的 `_past` 不读；SN:36–63 从 `past.reverse ++ [i]` 重建，invalid 禁用，mid/last 只认预定尾，不查当前自己的首核。 | 清单 1(c)：规范行上 mid/last 只能由先前真升级触发，故**不改变组外的普通步进**；任意历史上不能删除新加的 invalid 情形。整组结束即归 fresh。高层因输入已粗化不同，是另一问题。 |

**无升级的两个反例。** ① 顶点 `0,4,0,4,2,3,0,1` 只有 7 段。底层从 0 未闭块，给两规则同一个 `past=[0],i=3,j=6`，现行是 `(some 0,false)`，原型是 `(none,false)`；把历史清空，两边又都给 `some 0`。② [Witness.lean:14–21](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/NEW4/Witness.lean:14) 的 `cap10` 在所有起点均无九段升级。`past=[0],i=1,j=10` 时 `atCarryCap=true`，现行 `(some 0,true)`，原型 `(none,false)`；正常从 0 发出的普通封顶两边都确认。两例打回的是全接口等价，不是规范塔反例。

## 清单 2：缺一项前提，S2 还保护什么？

**答：确有“不是升级处且不是 fresh”的可达块首；两规则在那里不总相同（B2）。** 空历史总是 fresh（SN:55–63、993–998）；一次合法非升级步仍保持 fresh（SN:1294–1297）；升级的第 1、2、3 步分别到 mid、last、fresh（SN:1059–1068）。`hno` 查的是**从当前 i 搜得的第一核**有无九段升级，不是查整个 xs 中有没有升级。

纯九段 `0,1,0,1,0,1,0,1,0,1` 上，`i=3,6` 尚处组内，从它们自己出发不够九段。两处原型分别给 `j=6,9` 两分且确认，现行按同一当前起点查询都是 none（witness.log:6–8）。这里是 S3 对**先前的**升级给出的精确结果，不是 S2 的等式。反过来，12 段纯交替链上 `i=3` 可另寻得真九段，但实际状态仍是 mid，不能套 S3 再开一组（witness.log:9–10）。三块**切完后**的下一块首不是反例：在 13 段见证的 `i=9,j=12`，两历史不同但均为普通 0 分、未确认（scope.log:2）。规范走法跨这些边界的依据是 SN:1370–1374、1397–1419、1433–1462。

SN:969 把 fresh 解释为“历史有效”，这比代码强。无九段且已脱核时，SN:51–52 不检查 `next` 是不是合法尾；[witness.log:5](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/witness.log:5) 中 `0→1` 的 rank 为 none，但重放到 1 得 fresh。S2 用的是可计算的状态等式，未把这句注释写成前提。

## 清单 3：第 1 层到底切在哪里？

**答：在 `0..4` 指定五档，两边均没有第 1 层切点行。** 不是两边都有一行 `[0]`，也不是发现了若干“仅原型有”的差异。T:24–35、50–55 区分上层段列与切点行；一次粗化可以生成三段并能成核，却仍然没有从 0 闭合的上层块。

| 段数 | 输入链数 | 现行 `cuts[1]?` | 原型 `cuts[1]?` | 不同链数 | 仅原型有行 |
|---:|---:|---|---|---:|---:|
| 9 | 97,240 | 全部 none | 全部 none | 0 | 0 |
| 10 | 279,994 | 全部 none | 全部 none | 0 | 0 |
| 11 | 806,208 | 全部 none | 全部 none | 0 | 0 |
| 12 | 2,321,386 | 全部 none | 全部 none | 0 | 0 |
| 13 | 6,684,162 | 全部 none | 全部 none | 0 | 0 |

依据：[finite4.log:1–6](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/finite4.log:1) 直接比较 L1 **原始坐标**切点；前四档另经 [direct.log:1–5](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/direct.log:1) 直接执行 Lean 规则。SN:1524–1528 的 `k` 虽任意，两规则却必须吃同一份 `xs`；SN:1585–1593 的 `restC/restS` 没有相等条件。域外 `0..5` 的 13 段实例，原型 `[[0,3,6,9,12],[0,9]]`、现行 `[[0,9,12]]`；合并首行相等，高层确实只原型有（witness.log:17–18）。**否：不能据此保证整塔逐层合并（B3）。** [作者报告:318](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine/REPORT.md:318) 写“每层合并”；[作者枚举器:516–529](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine/enum_splitnine.cpp:516) 只改 `collapsed[0]` 再原样比较余下各行。本域余行均不存在，其“整塔 0 差异”没有测试到任何非空高层行。13 段是现成见证，不用有限价位表断言任意价位的全局最短长度。

## 清单 4：独立穷举与反例搜索

**答：在指定非退化域，四项均通过；另测三条非共端输入，S2、S4 均通过。** 主试验[Direct.lean:17–45、52–111](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/NEW4/Direct.lean:17)直接调用两条 Lean rule 的 `ends`，在全部合法尾中取唯一最高分，再用 `Stage.ascend` 上升；有并列或升层失败另计，不偷偷当空塔。按前三个顶点分成 60 个互斥前缀，向上和向下开头都覆盖。[RunDirect.lean:1–2](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/NEW4/RunDirect.lean:1) 是 `#eval` 入口。

| `0..4` 段数 | 链数 | 规范块首的全部合法候选（含未胜出） | 其中无核（均为第三块） | 扩到所有查询状态后的无核数 | 规范历史前缀确认逐对检查 |
|---:|---:|---:|---:|---:|---:|
| 9 | 97,240 | 264,188 | 1,416 | 1,416 | 10,996 |
| 10 | 279,994 | 827,752 | 1,976 | 6,624 | 729,286 |
| 11 | 806,208 | 2,464,070 | 7,288 | 26,424 | 4,156,996 |
| 12 | 2,321,386 | 7,363,866 | 19,344 | 97,584 | 18,040,418 |

- **(a,b)** 3,504,828 条逐条重算，深度、L1 成核、末块、双向差均已对账；`collapseNineSplits` 与 `expandNineSplits` 分别实算，两方向错误均为 0，不以 S4 的定理返回值代替计算。详见 [direct.log:1–5](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/direct.log:1) 和 [comparison.log:2–11](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/comparison.log:2)。
- **(c)** 逐链保留每个严格前缀的已确认块，将其逆序历史、起止和分数与当前重新走出的“仍占优、仍确认”的块比对。22,937,696 次有前缀确认的块比较里，固定历史失稳 **0**，新规范行丢块 **0**。这两个检验不同：SN:1892–1898 的全称稳定律固定 `past,i,j`，本身不声称重算整塔仍走到同一个历史。另用 [ConfirmCensus.lean:7–46](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/NEW4/ConfirmCensus.lean:7) 在每个 i 独立枚举 fresh、可形成的 mid/last（与下项同一状态口径），逐前缀保留带分数的确认记录。所有目标链合计 **43,654,428** 次先前确认与延拓的对照，丢失或变分 0、确认但不合法或不占优 0（[confirm.log:2–5](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/confirm.log:2)）。这里按状态代表检查；任意同状态旧历史在延拓中保持该状态的依据是 SN:908–912。这一计数包含非规范查询，不与上面的规范行计数相加。
- **(d)** 正常走到的块首与随意查询的块首不是同一个分母。[StateCensus.lean:4–21](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/NEW4/StateCensus.lean:4) 另查所有不同的 `(链,i,j,状态)`，不按可重复任意次的历史列表计数。任意 fresh 可用空历史代表；mid/last 必由某个真升级产生，两状态仅记确定尾，分别用 `[s]`、`[s+3,s]` 代表；invalid 没有合法尾。扩大后 fresh、mid 无核数仍各为 0，所有无核均为 last（[state.log:1–5](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/state.log:1)）。例如 12 段规范历史仅 19,344，所有查询状态有 97,584；不能混报为同一个数。
- **非共端。** 自造的三个方向交替、端点不接的 `AltSeq` 分别为普通封顶、普通脱核、升级但中块无核。在全部满足 S2 两前提的已枚举查询上分别比了 767、790、216 点，差异均 0；逐条实际 L0 行分别是 `[0,10]↔[0,10]`、`[0,3,6]↔[0,3,6]`、`[0,9]↔[0,3,6,9]`，展开、合并均真（[Witness.lean:14–18、40–62](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/NEW4/Witness.lean:14)，witness.log:13–16）。S2 甚至不需方向交替；S4 的塔版本要求 `AltSeq`，单行版本不需要。

**九档 S7/S8 对账。** 我另外写了独立有限域 C++ 求值器，不使用作者的二进制、端点选择器或统计分类函数。它分别建三座塔，并跑第四个反事实：保留 regroup 的整窗、奇数分法、凸包、无封顶、普通回退，仅取消组内含核检查（Finite.cpp.txt:63–85、101–126）。两价位域有包含关系，以下不跨域相加。各档深度 2 均为 0；9 段的深度 0 分别为 2,678 和 26,110，其余档均为 0；其余链为深度 1。每档 L0 合并差和“仅现行可在 L1 成核”的链数均为 0。

| 价位 | 段数 | 链数 | 仅原型 L1 可成核的链 | 其中第三块无核 | 占比 | 与 regroup 切点不同 |
|---|---:|---:|---:|---:|---:|---:|
| 0..4 | 9 | 97,240 | 74,344 | 1,416 | 1.90% | 1,416 |
| 0..4 | 10 | 279,994 | 228,428 | 1,976 | 0.87% | 1,976 |
| 0..4 | 11 | 806,208 | 654,670 | 7,288 | 1.11% | 7,288 |
| 0..4 | 12 | 2,321,386 | 1,914,166 | 19,344 | 1.01% | 19,344 |
| 0..4 | 13 | 6,684,162 | 5,505,788 | 56,904 | 1.03% | 56,904 |
| 0..5 | 9 | 717,342 | 497,822 | 12,008 | 2.41% | 12,008 |
| 0..5 | 10 | 2,520,286 | 1,907,870 | 22,056 | 1.16% | 22,056 |
| 0..5 | 11 | 8,854,588 | 6,669,238 | 96,840 | 1.45% | 96,840 |
| 0..5 | 12 | 31,109,184 | 23,917,326 | 320,176 | 1.34% | 320,176 |

S7 的“中枢”是 `hasSeedIn L1 0 |L1|` 的布尔值。实际一条 13 段链在 L1 的位置 0、1 都可成核，仍只计一条，且没有 L1 切点行（[Scope.lean:4–9](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/NEW4/Scope.lean:4)、scope.log:1）。精确比例两端为 1,976/228,428≈0.865043% 和 12,008/497,822≈2.412107%。枚举要求相邻顶点严格涨跌；Lean 的 [Zigzag.lean:11–25](/Volumes/AgentStorage/fm/tmp/2296-new4/NEW4/Chan/Defs/Alt/Zigzag.lean:11) 允许退化价格区间，witness.log:19 实际构成了九段零宽、方向交替且共端的例子。因此有限枚举不是整个形式类型。

S8 不只比较总数：逐链把“切点不同”与“三分第三块不成核”异或，九档均为 0；只关闭 regroup 的组内核门后，与原型逐塔比较，九档也全为 0。原规则遇到同一阻断后，可不闭合、在 10 处普通截块，或重切 `3+3+5`（scope.log:3–5）。**不能说两份定义只差这个门。** 非共端普通封顶见证上，原型/现行有 `[0,9]`，regroup 无行（scope.log:6）；切点算法不读 confirmed（R:58–69、152–158），所以“确认产生 0 处切点差异”也不能证明两规则确认标志相同。

## 清单 5：究竟违反哪条接口律？

**答：仅 `seeded`。** R:78–91 要求任何 rank 非空的 `[i,j)` 均满足 `i+3≤j`，且有 `i≤k≤j−3` 使 `CanSeedCenter xs k` 为真；不是问整窗的首核是否存在、也不是问上层三凸包能否相交。Z:15–23 以三段闭区间公共交非空为准。

给定十顶点见证（[Nine.lean:885–894](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine/NEW4/ChanExplore/Nine.lean:885)），第三块三段为 `[2,3]、[0,3]、[0,1]`，最大下端 2 大于最小上端 1；唯一可查起点 6 失败。原型规范历史 `[3,0]`，rank 2、confirmed 真，五分量为 `[真,假,真,真,真]`。现行查询的是规范整块 `([],0,9)`，内部起核位置为 `0,1,2,3,4,5`，五项均真。见 [Witness.lean:26–39](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/NEW4/Witness.lean:26)、witness.log:11–12；L:1044–1061 对余四项给全称证明，故不是仅靠总检查返回假来猜失败原因。SN:1878–1888 只对交替共端九段三分的前两块断言必含核；这不表示第三块必定无核。该命名定理本身只给前两块；其余 fresh 下的普通块、途径二块均须先找到某个首核 s，再通过 s+3≤j（SN:79–93），故它们也不会是底层无核合法块。

## 清单 6：构建、公理与字节一致性

**答：是。** 受审树和原件仅作输入。开工 `date -u` 为 2026-12-04 02:42:57 UTC；`df -h /Volumes/AgentStorage` 可用 107 GiB。在新审计目录内 APFS 克隆整个 NEW4（含依赖），每次构建前删除**全部** ChanExplore 构建产物，不清 mathlib。APFS 末次计量的普通文件私有数据 45,359,104 字节，目录数等见 [size.log:1](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/size.log:1)；卷仍余 107 GiB。两次实际重编 SplitNine 和 SplitNineLaws；3652 是 Lake 报告的项目作业总数，不是全新编译了 3652 个模块。`lake build`、`lake build --wfail` 均退出 0，零 warning（两份 BUILD 日志:108–110）。

扫描了受审项目自有 Lean 源及外围报告、脚本、日志等 77 份文本，排除 .lake 依赖及二进制。60 份 Lean 文本中，指定关键词唯一原始命中是继承文件 [NineK6.lean:10](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine/NEW4/ChanExplore/NineK6.lean:10) 注释“无 partial def”；其余文本命中是报告谈论扫描的字样（[TEXT-HITS.log:1–14](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/TEXT-HITS.log:1)）。剔除注释/字符串后，`sorry、sorryAx、axiom、native_decide、partial、unsafe、implemented_by、extern、opaque` 的代码命中均为 0；`decide +kernel` 用处 0。按源声明独立生成 `#print axioms` 而非照抄作者清单，23+5 与作者 28 个不同名字恰好相同。公理集合：仅 propext 1 条，propext+Quot.sound 5 条，三者全部 22 条。原件、受审树和克隆的 Chan/Defs 文件名集合、逐文件 SHA-256 和原始字节均一致（hygiene.log:1–5，quality.log:1–4）。

作者 [REPORT.md:319](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine/REPORT.md:319) 称“直接调用 evalTower”。实际[样本脚本:6–34、55–72](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine/verify_splitnine.lean:6) 另写了 `runTowerFull`，调用真实 rule、ascend、DeterministicBlocks 和 collapse，而非直接调用该名字；120 条记录仅 48 条不同价位输入（quality.log:2）。我重跑这 120 条通过（[samples.log:1](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/samples.log:1)）；上面的有限域结论另有全枚举依据。

## 阻断项：哪些话不能按原样验收

1. **B1｜全接口“只差一处”——否。** 七段无升级的 rank 反例与普通封顶的 confirmed 反例分别在 witness.log:1–4。只能保留相同输入、规范走塔或带明示状态前提的结论。
2. **B2｜去掉 fresh 或把 fresh 当作合法历史证明——否。** 可达的 mid/last 在自己不是升级处时也与现行不同；自己重新能凑九段也不自动重开；不可达历史亦可重放到 fresh。见 witness.log:5–10。S2 和 S3 的原定理不被这些例子推翻。
3. **B3｜逐层合并已证、已在非空高层行上验证——否。** SN:1585–1593 只约束首行；九档 L1 行全缺；另有 13 段真实分叉。作者“每层合并”的代码描述须改成“只合并首行，再原样比较余行”。
4. **B4｜原件意义的规范塔普遍存在唯一 / 任意旧历史的第九段确认——不能据 S5 验收。** TZ:9–19、208–209 仅要求塔顶从 0 无块，并断言切点唯一；K:33–40、54 要求顶层所有起点都无块。七段反例实际得到空的 TopZero 塔，顶层非零起点却仍有块（witness.log:1–2）；从 0 又无首块可另造非空行。SN:2155–2165 的“同时”只量化 `[]、[i]、[s+3,i]` 三个指定历史，且结论项是 confirmed，并未量化任意既往路径。
5. **B5｜完整 InterfaceLaws——否。** 第三块合法无核；若验收门要求五律全过，不能放行。这个失败**支持**而非否定题面 S6。

## 可复算命令、覆盖与镜像

以下命令在本审计目录执行。源码重建和 #eval 使用本机 Lean 4.36.0；九档 C++ 有限模型和 Lean 原规则直接执行分开留证。

~~~sh
# 建树时执行：cd /Volumes/AgentStorage/fm/tmp；mkdir fm-pre-splitnine-audit
# cp -cR fm-pre-splitnine/NEW4 fm-pre-splitnine-audit/
bash rebuild.sh
python3 hygiene.py
(cd NEW4 && lake env lean ../Axioms.lean) > AXIOMS.log
(cd NEW4 && lake env lean --run ../../fm-pre-splitnine/verify_splitnine.lean ../../fm-pre-splitnine/samples_splitnine.txt)
(cd NEW4 && lake env lean -o .lake/build/lib/lean/Direct.olean Direct.lean)
(cd NEW4 && lake env lean Witness.lean && lake env lean Scope.lean)
(cd NEW4 && lake env python3 ../shards.py 4 12 21) > direct-shards.log       # RunDirect.lean: #eval
(cd NEW4 && lake env python3 ../shards.py 4 12 6 StateCensus.lean) > state-shards.log  # #eval
(cd NEW4 && lake env lean -o .lake/build/lib/lean/ConfirmCensus.olean ConfirmCensus.lean)
(cd NEW4 && lake env python3 ../shards.py 4 12 16 RunConfirm.lean) > confirm-shards.log  # #eval
c++ -O3 -std=c++17 -x c++ Finite.cpp.txt -o finite
./finite 4 13 6 > finite4.log
./finite 5 12 10 > finite5.log
python3 reconcile.py all
~~~

**未覆盖项。** 清单 1–6 无漏项。证据层次保留如下：清单 3 的五档与 S7/S8 的九档用独立 C++ 全枚举；清单 4 指定的四档另外用 Lean 原定义完整枚举，未把其他五档称作 Lean 全枚举。没有验证价位或长度域外的一般高层合并公式；清单 3 给的是反例和实测边界。清单 6 复用已克隆的第三方依赖，未做 mathlib 冷重建。

**镜像。** 唯一同步入口为 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-splitnine-audit"`。镜像中本报告的提交即当次 SHA；脚本返回后的完整回执只补记本地，不为回填自身 SHA 再推送。

同步成功（2026-12-04 03:38:42 UTC），分支 `wip/fm-pre-research-mirror`，新 commit SHA：`469f592b5e93ed30865a7575094c13e5994e4a3c`。 [原始回执](/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine-audit/MIRROR.log)。
