# #2296 第一阶段裁定书 r2

W2 语义定案、修订落点、行为见证、台账与锁验收口径。W3 至 W6 的证明分解与动力学读法表移到同目录的计划附录 `w2-2296-plan-appendix.md`，不属本文的封闸受审面。

| 项 | 内容 |
|---|---|
| 地图与票 | 地图 #2293，蓝图冻结票 #2296（FM-10b，grilling） |
| 起草 | Claude Fable 5.2，SafeCode 主控，2026-12-01 UTC |
| 版本 | r2。r1（sha256 `fa1afd3c1951f21ab835e7c8c009e8c2e35e1a8490f8e45d38f3ddc333a2b2aa`，分支 `evidence/2296-ruling-r1`）经 Astra `max` 独审判 BLOCK，十五项中十二项阻断。本版逐项处置，见第十一节 |
| 状态 | 主控起草稿。须经异家族非作者独审 PASS 后才入账。同一道闸再次 BLOCK 即按总计划 3.6 熔断 |
| 围栏 | 第一阶段。除证据分支外没有推送，没有开 PR，没有改 W1 设施，没有编辑地图 #2293 正文 |
| 结论 | 五道裁决题按 A、A、A、A、B 定案。r1 的增补 A-1 作废，改为判据单一化；B-1 保留 |

## 证据标注

- **实读**：起草人直接读过源码或原文。
- **求值**：Mac 见证工位（Sol，非作者）在真实 Lean 定义上求出的值。三棵临时树：OLD 是四个 W2 提交原样；NEW 是 r1 的修订；NEW2 是本版的修订。原件在 Mac 仓外目录，起草机读不到，正文数字从工位回复转抄，原件摘要见第十二节。
- **独审**：r1 独审工位（Astra，非作者）给出并用真实 Lean 定义验证过的反例或读数。
- **转述**：调度简报给出、起草机无法复验的事实。

本文不含任何只靠手工代入的行为断言，唯一的例外在第十二节列明。短路径相对 `formal_math/`。C = `dd0266900f`，B = `34e0523776`，D = `d2d2fad1d0`，L = `af2362c01e`。博文正本 `docs/chanlun/text/blog/`。

## 一、基线

| 项 | 读数 | 标注 |
|---|---|---|
| `origin/main` | `ad94ee5bea7a8c574195b12b0b85ddbcf3508b0b`（03:08 UTC 复查未变） | 实读 |
| 四个 W2 分支 | 远端引用与四个完整 SHA 一致 | 实读 |
| 语料指纹 | 110 个文件，`b6a35574…0a0d` | 实读，独审复核 |
| 39 个模块 | C 17，B 增 5，D 增 13，L 4；包内导入 35 条，缺目标 0，环 0 | 实读 |
| 移植保真 | 39 个文件的 sha256 与清单逐一相符 | 求值 |
| 三棵树构建 | OLD、NEW、NEW2 全包 `lake build --wfail` 退出码均为 0，没有从源码编译 Mathlib | 求值 |
| 只读缓存 | `packages` 目录的 mtime、ctime、inode 在各轮前后未变 | 求值 |

更正 r1 的一处错误：并非 39 个模块都导入 Mathlib，L 的四个 Literal 模块没有显式导入（独审）。

main 与四个 W2 提交里都没有 Verso 蓝图与 `ChanChallenge` 目录；`ChanExplore` 只在 #2319 分支上（实读）。

## 二、裁定总表

| 编号 | 题目 | 裁定 |
|---|---|---|
| P0-1 | 基线移植 | 以最终落入 main 的 W1 设施为底，只移植 39 个模块，不整枝合并 |
| P0-2 | 声明锁 | 先改源码，再从最终候选生成全锁，重过七步与非作者声明独审 |
| P0-3 / B-11 | 正式三类点与中枢破坏是否至少五段 | **签 A**。正式判据是时序下界加首个几何位置，扫描器直接调用它 |
| P0-4 / B-38 | 两枢关系的 DD、GG 量哪些段 | **签 A**。新设 Z 段外缘，三个分类消费点改读它 |
| P0-5 / B-9 | 先创新极值的候选能否被第三笔复活 | **签 A**。主线不改，字面版两个命题留作否证靶 |
| P0-6 / D2 | 有限期限必落入闭核 | **签 A**。原声明不改，冻结为已有反例 |
| P1-3 / B-24 | `DecompExistsSpec` 空塔平凡满足 | **签 B**，并去掉闲置的 `InterfaceLaws` 前件 |
| P1-1 | 特征序列包含方向 | 冻结版不改主线，台账挂注须在 FM-33 开工前专裁并评估改锁 |
| P1-2 | 第 106 课六根 | 三条规则独立命名 |
| P1-4 | 几何成核候选与走势方向 | `CanSeedCenter`、`firstSeedFrom` 是纯几何候选；主线目前没有任何声明承载成核三段方向与走势方向的关系 |

P1-5 的逐条读法在计划附录。

## 三、逐题裁定

### 3.1 P0-3 / B-11：签 A

**源码事实。**

- C `Center/Center.lean:110-119` 的 `thirdAt` 只限定离开段位置为末覆盖段或其后的跳空段，不限定它是成核后的第几段（实读）。
- C `Signal/Points.lean:111` 放行 `z.start + 2 ≤ i`，`:162-163` 为四段情形单开析取项（实读）。
- 四段折线 0→1→0→3→2 上，OLD 的 `thirdAt .up xs 2` 为真，`departureIndex? .up = some 2`，`destroyed = true`；镜像同理（求值，独审复算）。
- C `Level/CarryNine.lean:96-102` 的块尾扫描器不调 `thirdAt`，自己内联了一份几何条件（实读）。

**原文依据。**

- 【正文 061:44】「一个第三类买卖点，至少需要有5段次级别的，前三段构成中枢，第四段离开中枢，第5段构成第三类买卖点。」同一行的上下文不在正文区准入表内，只作二级旁证：〈作者先否掉 70-73 这个中枢，理由是须满足结合律，随后把 74 点判为 69-72 这个中枢的第三类卖点〉。
- 【正文 101:20】「第一类买卖点就是背驰点，第三类买卖点就是中枢破坏点，这都是很清楚的。」
- 【正文 018:64】「某级别“缠中说禅走势中枢”的破坏，当且仅当一个次级别走势离开该“缠中说禅走势中枢”后，其后的次级别回抽走势不重新回到该“缠中说禅走势中枢”内。」
- 【正文 020:62】「并不是任何回调回抽都是第三类买卖点，必须是第一次。」教义正本 `maimai.md:231-237`（#816 B-3，#905 落地）已裁：离开段是中枢右边后的首段，回试紧随，首对失败不回填。

**反面材料。** 【正文 054:24】「当然，如果前面d1>g2，那g2就是第三类卖点了。」这句反事实支持四段读法，与 061:44 相左。主线取 061:44：它是明示的一般规则（硬证据），在同一行被用作具体判例的理由（二级旁证），且晚于第 54 课。054:24 末句保留，登记为 B-11 的审计分离条目。#2324 判例 FM60A-026 的作者陈述 AS6 就是这句话，FM-60b 回归时主线判否是预期结果，须事先写进期望表。

**裁定的判据。** 061:44 给的是相对于本枢的必要下界，不是充分条件。正式第三类事件须同时满足：

1. 几何定位成立（原 `thirdAt` 的条件，改名 `thirdShapeAt`，一字不改）。
2. 时序下界：离开段下标不小于 `z.start + 3`。
3. 首个位置：两个候选位置里先成立几何定位的那个才有资格。它过不了时序下界时，另一个位置不得顶上。

第 3 条是 r2 新增的，来自 r1 独审的反例（独审，求值复现）：四段形态之后再接一个同向段，r1 的 `thirdAt` 在第一个位置被时序门挡掉，却在第二个位置把原来的回试段重认成跳空离开段，正层深账本上 `isThirdBuy` 在切点 4、5 由（真，真）变成（假，真）。按本版判据四个值都是假。

**扫描器。** r1 给扫描器另加了门，独审证明这条路不通：严格交替折线 0→1→0→3→2→3→0→3→2 上，价格回到旧核再离开，r1 的扫描器在 `k = 6` 报三买，而同一个枢的 `thirdAt`、`departureIndex?`、`destroyed` 都是假。病根是两份实现。本版让 `firstBreakOrExpand?` 的第三类事件一项直接调用 `thirdAt`，独立扩展闭合分支不动。这与材料包第 20 行要求扫描器共用正式时序门一致（转述）。

**求值确认的行为。** 以下全部是 NEW2 上的求值。

- 四段：`thirdAt` 由真变假，`thirdShapeAt` 为真，`departureIndex?` 为 `none`，`destroyed` 为假。
- 五段正例 2→0→1→0→3→2 及镜像：`thirdAt` 在 `k = 3` 保持为真。同一路径上枢改取第 2 至第 4 段时为假。跳空离开的五段正例保持为真。回试恰触核上沿的 2→0→1→0→3→1 两树都为假。
- 五段之后再接两个同向回试段：`thirdAt` 在 `k = 3`、`4` 由（真，真）变为（真，假）。只有第一次回试算数。
- 独审的回核再离例：扫描器在 `requireThird` 取真时返回 `none`，`thirdAt .up xs 6` 为假，`departureIndex?` 为 `none`，`destroyed` 为假。四者一致。
- 对拍：价位 0 到 4、长度不超过 7 段的全部 109,225 条端点相接路径上，扫描器在 `requireThird` 取真时有值，当且仅当从 seed 起的最大延伸枢的 `departureIndex?` 有值，且切点相同。0 条反例。

**随之发生、须登记的变化。** 都有求值读数，都是本裁定的后果，不在 #2296 里另改。

- 上级层的非候选位置不再承认。旧扫描器会在最大延伸枢的 `stop` 之后的位置报第三类事件，例如 0→1→0→2→3→4→2 上的 `some (4, false)`，而同枢的 `thirdAt` 在旧定义下也不承认它。这类输入只含相邻同向段，深度 0 的交替序列里不存在。差分里它有 872 条（取真）与 304 条（取假），新结果都是 `none`。
- 不设上限的对照规则 `noCapRule` 只靠第三类事件或扩展闭块。四段突破输入（如 0→1→0→3→2）在它之下不再有块尾。主线默认的九段规则靠单段脱核闭块，不受影响。
- D `Divergence.lean:466-478` 的 `subBreak` 在 `thirdOnly = false` 时可能由真变假。独审的例子：0→1→0→3→2 的正层深账本，跨度 `[0,3]`，上侧，`earliest` 取 4，OLD 为真，NEW2 为假；取 3 时两树都为真。原因是三类点一支比较回试段的末时刻，反向离开一支比较离开段的末时刻。r1 说四段形态会落到反向离开一支，这个说法不成立，撤回。
- 趋势终结三分的 `.reverseThird` 不能再由四段位置触发。这只约束该标签在该位置的触发，不涉及另两个标签。

**本裁定不主张的事。**

- 不主张中枢破坏与正式买卖点信号在全部输入上同判。`thirdPoint` 按定义以 `thirdAt` 为合取项，所以正式信号蕴含 `thirdAt`；反向不成立，Signal 层另有阶段条件与起价须在先前凸包内的条件。独审的例子：下、上、下三段 `[2,3]`，接上 `[0,5]`（实际起价 0）、下 `[4,5]`，两树都得到 `thirdAt` 与 `destroyed` 为真而 `thirdGeometry` 与 `isThirdBuy` 为假（独审，求值复现）。这是既有设计，#2296 不改，登记为 FM-25 的待裁事项。
- 不主张 `secondStrength?` 的 `.strongest` 就是正式的二三合一。它是几何强档。
- 不主张上级层连续同向起笔的块之后的第一次反向回试该不该算正式回试已有原文依据。本版按教义正本的首对规则不承认它，这是选择。

**名分提示。** 第三类点的五段条款在 `.chanlun/definitions/` 里查不到（实读）。本裁定只约束 `formal_math/` 包。是否落教义正本不属 #2296，记入 FM-73 移交清单（调度已确认）。

### 3.2 P0-4 / B-38：签 A

**源码事实。**

- C `Center/Center.lean:60-65` 的 `zone` 对全部覆盖段取凸包（实读）。
- 它有三个直接消费点，都是教义分类：C `Level/TrendType.lean:52-53`、C `Level/CarryNine.lean:71`、D `Dynamics/Divergence.lean:103-104`（实读，独审确认点数）。
- L `OrderAndCenter.lean:904-925` 的字面版只量同向 Z 段（实读）。

**原文依据。**

- 【正文 020:52】「定义四个指标：GG=max(gn),G=min(gn),D=max(dn),DD=min(dn)，n遍历中枢中所有Zn。」
- 【正文 020:58】「缠中说禅走势中枢中心定理二：前后同级别的两个缠中说禅走势中枢，后GG<前DD，等价于下跌及其延续；后DD>前GG等价于上涨及其延续。后ZG<前ZD且后GG>=前DD，或后ZD>前ZG且后DD=<前GG，则等价于形成高级别的走势中枢。」
- 教义正本 `zhongshu.md:210-232`（#1478 裁定一）已裁 GG、DD 只遍历 Z 段，且不允许同一个量出现两种值。`qushi.md:124-144`（#815 M-2）裁两枢同向的判据是外缘分离。

**求值确认的行为。**

- 简报反例（前枢下 `[0,1]`、上 `[0,2]`、下 `[0,1]`，桥上 `[0,3]`，后枢三段 `[2,3]`）：`relPos` 读 `zone` 得 `expansionUp`，读 `zZone` 得 `separatedUp`。
- 标准上涨折线 10→6→9→7→20→16→19→17，前枢取前四段，后枢取后三段：`expandsWith` 由真变假；`earlyTimingPullback xs 0 7` 由真变假；默认九段参数下 `carryClass` 在 `j = 7` 由 `some 1` 变为 `none`，在 `j = 4` 保持 `some 0`。含这两个枢的 `Finished` 上，`classifyTrend` 由 `none` 变为 `some uptrend`，`trendSide .up` 由假变真。旧口径把这条折线判成途径二的级别升级且不认它是上涨，新口径认它是两个同级中枢的上涨。
- 真扩展折线 10→6→9→7→14→10→13→11：两树的 `expandsWith` 都为真，`carryClass` 在 `j = 7` 都是 `some 1`。新口径没有漏掉真扩展。
- 差分：只把外缘改读 Z 段不改变扫描器的任何切点，差异全是扩展标志由真变假。

**论断的范围。** r1 说在全覆盖口径下带三类点的两枢外缘永远相交，这个全称论断是错的，撤回。独审的反例：10→6→9→7→20→16→30→25→32→26，两枢取下标区间 `[0,4)` 与 `[6,9)`，前枢有三买，全覆盖外缘已是 `separatedUp`，OLD 就判上涨（独审，求值复现）。`Finished` 不要求后枢从离开段的远端起步。本版只主张上面求值过的几条：当离开段因触核而被算进前枢的覆盖、后枢又从回试段起步时，旧口径的两个外缘相交，标准上涨折线就属于这种情形。

**定义。** 新设 `zSegs` 与 `zZone`。`zZone` 的写法与 `zone` 同构，只把折叠的输入从全部覆盖段换成 `zSegs`，不新增任何引理（求值：NEW2 编译通过）。筛选条件是段方向等于成核首段方向，成核首段恒在其中。

上级层的 `Seg.dir` 按 #2320 裁定一是起笔方向。把起笔方向当作 020:52 所说的与中枢方向一致，是模型选择，不是已证的语义等价：一个块可以起笔向上而净变动向下（独审）。冻结版取这个选择并在台账登记。深度 0 上方向筛选是否等于偶数位筛选，留作 W4 的引理，本文不当作已证事实使用。

`zone` 保留原名原定义，文档串写明教义分类使用 `zZone`。它与 `zZone` 同型，文档串防不住日后错接，这个风险由验收门 G-7 的走读承担。

整块粗化（C `Level/Rule.lean:46-53`）与 `nineAt` 继续取全块凸包，不改。【正文 070:48】「没有人规定分段的结束位置一定是最高、最低的」说明段的值域不由端点决定。

**对 #2320 旧裁定的更正。** `a7d769b328:evidence/2320-fable-rulings/RULINGS.md`：

- 第 77 行与第 83 行所说的波动区间，在教义分类的语境里应读作 Z 段外缘。
- 第 294 至 321 行（裁定四的三条理由）在 Z 段口径下的状态如下。这是独审重算的结论，起草人核对后采纳，r1 的相应说法撤回。
  - 理由一只在离开段确实在覆盖内且被方向筛选保留时成立。旧例 W17a 的离开段向下而末枢首段向上，不满足。
  - 理由二的原例失去区分力。W17a 的低点 5 来自非 Z 段，Z 段口径下 DD 等于 ZD 等于 10，离开段低点 8 两线都破。别的输入仍能让两个阈值不同，例如段列上 `[10,25]`、下 `[5,20]`、上 `[10,20]`、下 `[8,20]`、上 `[6,20]` 上核下沿为 10 而 Z 段外缘下沿为 6（求值）。但这不等于旧证据仍然有效。
  - 理由三只部分保留。一买与三卖共用核下沿这个数，但一买看实际终价，三卖看离开段极值，两者可以分离。
- 裁定四的接口约定（M15 只判出核，创新极值归 M17）作为既定设计保留，#2296 不改相关代码。本文不再称旧理由证明了它，论证重做记入 FM-25。

### 3.3 P0-5 / B-9：签 A

**事实。**

- 笔端点 0,1,0,2 之后接 2→1、1→3、3→0。主线 B `Base/Segment.lean:112-131` 在第二笔到 3 时撤销候选，不在 2 处切段。字面版判定成立，标准化后接缝两侧为 2 与 3。把第二笔终点改为 2，主线在 2 处确认（求值：三条都由真实 K 线经 `klineNormalize` 与 `parsePens` 生成六笔后验证）。
- 教义正本 `xianduan.md:334-346` 的 §7.1 第 1 条（#1490）定了候选三态，先越过转折点的候选作废且不复活。主线与之一致。
- 字面版忠于【正文 071:30】「从转折点开始，如果第一笔就破坏了前线段，进而该笔延伸出三笔来，其中第三笔破点第一笔的结束位置，那么，新的线段一定形成，前线段一定结束。」L `OrderAndCenter.lean:319-323` 的无缺口分支有两个析取项：第一项只看第三笔是否破第一笔终点，不读第二笔；第二项读第二笔。本例命中的是第一项（实读；r1 说该分支不查第二笔，说宽了，独审指出）。

**裁定。**

- 主线 Base 不改。字面版不改。
- L 台账 B-9 并列两个否证靶：`b9_standardizedStrokeSegsAlwaysConnectedLiteral`（`OrderAndCenter.lean:857`）与 `b9_standardizedAlwaysConnectedLiteral`。两者之否定都归 FM-81。否证对象是字面命题，即【正文 078:60】「就形成一条延续不断、首尾相连的折线」。
- 台账分清两套载体。主线把折线改成方向交替区间序列的依据是 070:48 与 078:42 允许端点不是极值，不是字面版的断开见证。
- 主线 Base 标准化之后是否仍是折线，是另一条命题，归 FM-33，须另寻见证。

### 3.4 P0-6 / D2：签 A

**事实。**

- D `ChanDyn/Thrust.lean:48-52` 的 `ReturnUnderBudgetStmt` 由内向场、推力预算、核外出发推出落核。取核 `[1,2]`、`rho = 0`、初位置与初速度为 0、推力与预算全零、回复力核下为 3、核上为负 3、核内为 0，位置序列为 0、3、0、3……，三个前提都成立而永不落核（求值：`ReturnUnderBudgetStmt cycle 0 1 0 0` 为假；独审逐步复核递推）。
- 把结论换成越沿，在核外回复力恒零的静止模型上对任意期限仍为假（求值）。
- D `Chan/Hypotheses/Dynamics.lean:101-114` 的 B-17 命题 `DivReturnsToCenterStmt` 与 D2 不是同一个命题：它的结论是越沿，前提里的 `PullbackHyp` 要求核外有一致正下界（实读）。

**依据。** 【正文 098:16】「理论只能保证其回拉原来的中枢」与【正文 033:30】「也就意味着一定要重新回到中枢里」都没有给出离散步数上的核内采样律。

**裁定。**

- `Thrust.lean` 与 `Well.lean` 的声明不改。D2 冻结为已有反例、待内核否证，FM-52b 交 `∃ m, ¬ ReturnUnderBudgetStmt m 0 1 0 0`。
- B-17 的声明不改。更正 r1：B-17 并非既无证明也无反例。#2322 旧裁定第 7.2 节已有越沿式的纸面证明，只用了衰竭与回复两个前提，没有用 `divNow`、惯性与活性（实读，独审指出）。它的状态是纸面已证、尚未写成 Lean 定理。三个没有被用到的前件是否保留，须走声明评审，本轮不动。
- ChanDyn 不在声明锁域内，须零告警编译。

### 3.5 P1-3 / B-24：签 B，并去掉闲置前件

**事实。** D `Limits/Liveness.lean:41-43` 的旧式对任何规则、任何抽取器都由空塔平凡满足（实读，独审确认）。

**依据。** 【正文 101:52】「所谓走势必完美，就是本ID所给出的分型、笔、线段、不同级别走势类型所对应的递归函数，能将行情的任何走势唯一地分解。」与【正文 017:52】「“缠中说禅技术分析基本原理二”：任何级别任何完成的走势类型，必然包含一个以上的缠中说禅走势中枢。」

**裁定。** `DecompExistsSpec` 改为：仍要求 `ValidDecomp`；当 `rule.ends 0 xs [] 0` 非空时，塔的首行必须以 0 起、给出一个合法首块，且 `rank` 有值；起点不可成块时仍允许空塔。`InterfaceLaws rule` 这个前件拿掉，因为从非空的 `ends` 可以直接构造首行，用不到接口律（独审：本项 PASS，并确认 `rank` 有值一项是冗余合取）。`CanonicalUniqueSpec` 不改。

求值：底层三段 `[0,2]`、同级别规则下，空塔不再合格，首行 `[0,3]` 的单层塔合格；同一输入在默认九段规则下首块不可成，空塔仍合格。

**不推出的事。** 新式不推出规范塔存在。同级别规则 `sameLevelRule 0 noCapRule` 在折线 5→6→0→2→1 上，起点 0 没有合法块尾，起点 1 有，于是非空塔无法从 0 起步，空塔又因最高层在起点 1 尚可成块而不规范，没有任何规范塔（独审；`ends` 两个读数经求值复现，不存在性沿用独审的论证，没有另立 Lean 证书）。这说明 `CanonicalUniqueSpec` 对这条规则为假。它是规则参数化的谓词，#2296 不改它，登记为 FM-21 与 FM-23 的已知负面结果。

### 3.6 P0-1 与 P0-2

- **P0-1。** 移植只取 39 个模块文件，逐文件核对 sha256，清单在同目录 `w2-2296-transplant-manifest.tsv`。`Chan.lean` 只导出 Smoke。设施冲突文件一律取 main 上的版本。
- **P0-2。** 四包的 `statement-lock.json` 现在都是空对象。锁域按 L 分支上的 `EnvGates.lean` 是 `Chan.Defs`、`Chan.Hypotheses`、`Chan.Audit.Literal`、`ChanChallenge`。39 个模块里 32 个在锁域内（实读）。

### 3.7 P1-1、P1-2、P1-4

**P1-1。** 把三根下降笔 `[1,3]`、`[0,2]`、`[0,1]` 当作一条向上段的特征序列时，主线 `pushFeature`（B `Base/Segment.lean:65-73`）按固定的段方向合并，末项得 `[0,2]`；字面版（L `OrderAndCenter.lean:210-227`）按局部走向合并，得 `[0,1]`。输入编码须写进台账：把五笔直接当一条下降段时两边都不合并。异议登记：教义正本 G-2 的推理链把特征序列的包含归约到 K 线层（067:20），K 线层的方向是局部走向（065:24）。独审认为这条异议有据。冻结版不改主线，台账挂注须在 FM-33 开工前专裁并评估改锁（调度已确认）。字面版用严格比较而原文写不小于，这是字面差异，是否构成行为分离还须给出能到达该比较的相等输入。

**P1-2。** 三条规则各有其名：L `PenAndSegment.lean:357-359` 的 `b7_lesson106PenFromBars`（整个输入的原始根数不少于 6）；B `Base/Pen.lean:31` 的 `sixBarPenRule`（两个实际极值之间不含两端至少 4 根）；`newPenRule` 与 `oldPenRule`。单价 K 线序列 1,0,1,0,1,0 上字面版六根规则接受、主线 `sixBarPenRule` 拒绝；序列 1,0,1,1,0,1,0 合并后 6 根，新笔成立，老笔不成立（起草机只读工位代入，独审确认两个样例成立）。字面版的笔有效性判定已经要求合并后至少六根，所以它另加的原始总长条件是冗余的（独审）。原文【正文 106:16】「必须至少延伸6个基本K线单位」没有说从哪里量到哪里，两种读法都登记。

**P1-4。** 四段 0→1→0→3→2 只有首窗成核。`CanSeedCenter` 与 `firstSeedFrom` 只读值域。#2324 判例 FM60A-043 登记了四个目标概念：四段零中枢、成核三段方向、相对基底的级别名、当下状态与情景推演之分。其中成核三段方向与走势方向的关系（依据是答疑 024:70，二级旁证），主线目前没有任何声明承载：两个枢的首段都向上，也能构造出通过全部记账条件的 `Finished` 并被判为上涨（独审）。r1 说这一维由分解与走势类型承载，不成立，撤回。核对该判例时这一维只能记为主线未承载。

### 3.8 仓外证书

Mac 仓外目录 `/Volumes/AgentStorage/fm/tmp/w2-toy-audit/` 四个文件的 sha256 与证据分支 README 所列逐一相符；`toy/Certificates.lean` 重新通过内核，B-23 无限命题与 B-37 去升级条件命题都是对原命题的否证；M14 取 `k = 2`、粗参数 1、2、2、路径 `[0,1]`，对任意合规细参数同一路径的细柱都严格为正，全称部分是代数证明（独审：本项 PASS）。起草机读不到这些文件。

## 四、修订落点

源码修订八处，落在 6 个模块。其余 33 个模块字节不变地移植。r1 在 4.2 节要求的五处纯文档串修改全部取消，相应说明只进台账，这样 33 这个数才成立。

| 修订 | 模块 | 目标声明 | 改法 |
|---|---|---|---|
| R1 | C `Center/Center.lean` | 新增 `thirdShapeAt`、`firstShapeIndex?`；改 `thirdAt` | 原 `thirdAt` 的函数体原样成为 `thirdShapeAt`。`thirdAt` 改为时序下界与首个几何位置的合取。`thirdBuyAt`、`thirdSellAt`、`departureIndex?`、`destroyed` 的定义文本不动。`thirdSellAt` 文档串里说第三成核段兼离开段的半句删去 |
| R2 | C `Center/Center.lean` | 新增 `zSegs`、`zZone` | `zZone` 与 `zone` 同构，折叠输入换成 `zSegs`。`zone` 定义不动，文档串补一句教义分类使用 `zZone` |
| R3 | C `Level/CarryNine.lean` | `firstBreakOrExpand?` | 第三类事件一项改为调用 `z.thirdAt back.dir.flip xs k`，原三元组缩为二元组。`crosses`、`gap`、`cutEnd` 与独立扩展闭合分支不动 |
| R4 | C `Level/CarryNine.lean` | `expandsWith` | `zone` 改为 `zZone` |
| R5 | C `Level/TrendType.lean` | `classifyTrend` | 两处 `zone.hull` 改为 `zZone.hull` |
| R6 | C `Signal/Points.lean` | `thirdGeometry`、`thirdPoint` | 删去 `decide (z.start+2 ≤ i)` 合取项；删去 `z.start + 2 == cut - 2` 析取项；两处文档串相应改写 |
| R7 | D `Dynamics/Divergence.lean` | `DivGeometry.trendSide` | 两处 `zone.hull` 改为 `zZone.hull` |
| R8 | D `Limits/Liveness.lean` | `DecompExistsSpec` | 按下面的写法重写 |

下面 R1、R2、R3 的 Lean 文本取自见证工位从 NEW2 树文件里复制的原文，R8 与 NEW、NEW2 两树里的写法相同。NEW2 全包 `lake build --wfail` 退出码 0（求值）。原件是 `NEW2-vs-OLD.diff`，摘要见第十二节，正文是转抄，以原件为准。

```lean
-- R1，Center/Center.lean
/-- 纯几何定位：离开段是末覆盖段或其后的跳空段，回试紧随。不带时序门，只供诊断与审计。 -/
def thirdShapeAt (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat) : Bool :=
  decide (xs.extract z.start z.stop = z.cover) &&
    match xs[k]?, xs[k+1]? with
    | some leave, some back =>
      match d with
      | .up => (k + 1 == z.stop || (k == z.stop && decide (z.leavesUp leave))) &&
          decide (z.thirdBuyEvent leave back)
      | .down => (k + 1 == z.stop || (k == z.stop && decide (z.leavesDown leave))) &&
          decide (z.thirdSellEvent leave back)
    | _, _ => false

/-- 两个候选位置中最早成立的纯几何定位。 -/
def firstShapeIndex? (z : Center P) (d : Dir) (xs : List (Seg P)) : Option Nat :=
  [z.stop - 1, z.stop].find? (z.thirdShapeAt d xs)

/-- 正式第三类事件，也是中枢破坏的判据：离开段至少是成核后的第四段。 -/
def thirdAt (z : Center P) (d : Dir) (xs : List (Seg P)) (k : Nat) : Bool :=
  decide (z.start + 3 ≤ k) && (z.firstShapeIndex? d xs == some k)

-- R2，Center/Center.lean
/-- Z 走势段：与成核首段同向的覆盖段。成核首段恒在其中。 -/
def zSegs (z : Center P) : List (Seg P) :=
  z.cover.filter (fun s => decide (s.dir = z.a.dir))

/-- 教义外缘：核与 Z 段凸包。两枢相对位置的教义分类只读这个量。 -/
def zZone (z : Center P) : CoreHull P :=
  z.zSegs.foldl (fun x s => ⟨x.core,
    ⟨min x.hull.lo s.range.lo, max x.hull.hi s.range.hi,
      le_trans (min_le_left _ _) (le_trans x.hull.ordered (le_max_left _ _))⟩,
    le_trans (min_le_left _ _) x.inside.1, le_trans x.inside.2 (le_max_left _ _)⟩)
    ⟨z.core, z.core, le_refl _, le_refl _⟩

-- R3，Level/CarryNine.lean，firstBreakOrExpand? 的循环体
      let (crosses, gap) := match back.dir.flip with
        | .up => (decide (z.core.hi < leave.range.hi), decide (z.leavesUp leave))
        | .down => (decide (leave.range.lo < z.core.lo), decide (z.leavesDown leave))
      let third := z.thirdAt back.dir.flip xs k
      let cutEnd := if gap then k else k + 1
      if third then some (cutEnd, hasExpansionAfter xs z k)
      else if !requireThird && crosses && hasExpansionAfter xs z k then some (cutEnd, true)
      else none

-- R8，Limits/Liveness.lean
def DecompExistsSpec (rule : BlockRule.{u}) (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P) : Prop :=
  ∀ h, ∃ t : LevelTower rule dir (extractBase h), ValidDecomp t = true ∧
    (rule.ends 0 (extractBase h).items [] 0 ≠ [] →
      ∃ j rest, t.cuts.head? = some (0 :: j :: rest) ∧
        (rule.rank 0 (extractBase h).items [] 0 j).isSome = true)
```

**同步交付物。** 票面与材料包第 74 行要求同步修订 Verso 蓝图与 Challenge 的命题与极性。main 与四个 W2 提交里现在没有这两样的载体，落在哪个目录取决于 W1 定稿的设施。本文给出须同步的内容清单，第二阶段移植工位按设施落位；设施没有载体时，这张表原样进 `formalization.yaml` 的对应条目，不得省略。

| 命题 | 极性 | 归属 |
|---|---|---|
| 四段形态上 `thirdShapeAt` 为真而 `thirdAt` 为假 | 正 | B-11，#2296 |
| 五段正例与镜像上 `thirdAt` 为真 | 正 | B-11，#2296 |
| 扫描器与 `departureIndex?` 同输入同输出 | 正 | B-11，FM-22 |
| 标准上涨折线不判升级，`classifyTrend` 为上涨 | 正 | B-38，#2296 |
| `b9_standardizedStrokeSegsAlwaysConnectedLiteral` 与 `b9_standardizedAlwaysConnectedLiteral` | 负 | B-9，FM-81 |
| `∃ m, ¬ ReturnUnderBudgetStmt m 0 1 0 0` | 负极性的具名否证 | B-31，FM-52b |
| `DecompExistsSpec` 新式对一切规则成立 | 正 | B-24，FM-50 |
| B-23 无限命题、B-37 去升级条件命题 | 负，证书已有 | FM-83、FM-84 |
| M14 逐点同号加强命题 | 负，代数证明已有 | FM-84 |

## 五、行为见证表

全部数值是求值所得。OLD 一列在四个 W2 提交原样的树上求值，NEW2 一列在本版修订的树上求值。r1 原表的 25 行在 NEW 与 NEW2 上逐行相同；独审在自己的目录独立复算了其中 16 行。折线用端点链表示，相邻端点定一段。T、F 表示 `requireThird` 取真、取假。

| 编号 | 输入 | 待求值 | OLD | NEW2 |
|---|---|---|---|---|
| V3-1 | 0→1→0→3→2，枢取前三段 | `thirdAt .up xs 2` | 真 | 假 |
| V3-1 | 同上 | `thirdShapeAt .up xs 2` | 无此名 | 真 |
| V3-1 | 同上 | `departureIndex? .up`、`destroyed` | `some 2`、真 | `none`、假 |
| V3-2 | 3→2→3→0→1，枢取前三段 | `thirdAt .down xs 2` | 真 | 假 |
| V3-3 | 2→0→1→0→3→2，枢取前四段 | `thirdAt .up xs 3` | 真 | 真 |
| V3-4 | 同上，枢改取第 2 至第 4 段 | `thirdAt .up xs 3` | 真 | 假 |
| V3-5 | 1→3→2→3→0→1，枢取前四段 | `thirdAt .down xs 3` | 真 | 真 |
| V3-6 | 三段 `[0,1]` 后接上 `[2,3]`、下 `[2,3]`，枢取前三段 | `thirdAt .up xs 3` | 真 | 真 |
| V3-7 | 0→1→0→3→2→5→4 | `firstBreakOrExpand? xs 0`，T 与 F | 都是 `some (3, false)` | 都是 `none` |
| V3-8 | 同上，只加时序下界、不调用共享判据的对照扫描器（仅测试用） | 对照扫描器，T | 不适用 | `some (4, false)`，即回填会发生 |
| V3-9 | 0→1→0→3→2→3→0→3→2，枢取前三段 | `firstBreakOrExpand? xs 0`，T 与 F | 都是 `some (3, true)` | `none`、`some (3, true)` |
| V3-9 | 同上 | `thirdAt .up xs 6`、`departureIndex? .up`、`destroyed` | 假、`some 2`、真 | 假、`none`、假 |
| V3-10 | 0→1→0→2→3→4→2 | `firstBreakOrExpand? xs 0`，T 与 F | 都是 `some (4, false)` | 都是 `none` |
| V3-11 | 下 `[0,2]`、上 `[0,1]`、下 `[0,1]`、上 `[0,3]`、下 `[2,3]`、下 `[2,3]`，枢取前四段 | `thirdAt .up xs 3`、`thirdAt .up xs 4` | 真、真 | 真、假 |
| V3-12 | 上 `[0,1]`、下 `[0,1]`、上 `[0,3]`、下 `[2,3]`、下 `[2,3]`，枢取前三段 | `thirdAt .up xs 2`、`thirdAt .up xs 3` | 真、真 | 假、假 |
| V3-12 | 同上，正层深同枢账本 | `isThirdBuy` 在切点 4、5 | 真、真 | 假、假 |
| V3-13 | 2→0→1→0→3→1，枢取前四段 | `thirdAt .up xs 3` | 假 | 假 |
| V3-14 | 0→1→0→3→2 的正层深账本，跨度 `[0,3]`，上侧，`thirdOnly` 取假 | `subBreak`，`earliest` 取 3、4 | 真、真 | 真、假 |
| V3-15 | 下、上、下三段 `[2,3]`，接上 `[0,5]`（实际起价 0）、下 `[4,5]`，前四段成枢 | `thirdAt`、`destroyed`、`thirdGeometry`、`isThirdBuy` | 真、真、假、假 | 真、真、假、假 |
| V4-1 | 下 `[0,1]`、上 `[0,2]`、下 `[0,1]`、上 `[0,3]`、三段 `[2,3]`，两枢各取三段 | `relPos` 读 `zone` | `expansionUp` | `expansionUp`，不再被分类消费 |
| V4-1 | 同上 | `relPos` 读 `zZone` | 无此名 | `separatedUp` |
| V4-2 | 10→6→9→7→20→16→19→17，前枢取前四段，后枢取后三段 | `expandsWith` | 真 | 假 |
| V4-2 | 同上 | `earlyTimingPullback xs 0 7` | 真 | 假 |
| V4-2 | 同上，默认九段参数 | `carryClass … 0 7`、`carryClass … 0 4` | `some 1`、`some 0` | `none`、`some 0` |
| V4-2 | 同上，含这两个枢的 `Finished` | `classifyTrend`、`trendSide .up` | `none`、假 | `some uptrend`、真 |
| V4-3 | 10→6→9→7→14→10→13→11，同样取枢 | `expandsWith`、`carryClass … 0 7` | 真、`some 1` | 真、`some 1` |
| V4-4 | 10→6→9→7→20→16→30→25→32→26，两枢取 `[0,4)` 与 `[6,9)` | 前枢 `thirdAt .up xs 3`、`relPos` 读 `zone`、`classifyTrend` | 真、`separatedUp`、`some uptrend` | 真、`separatedUp`、`some uptrend` |
| V4-5 | 上 `[10,25]`、下 `[5,20]`、上 `[10,20]`、下 `[8,20]`、上 `[6,20]`，枢取全部五段 | 核下沿、`zone` 外缘下沿、`zZone` 外缘下沿 | 10、5、无此名 | 10、5、6 |
| V4-6 | 1→0→1→0→3→2→3→2 | `firstBreakOrExpand? xs 0`，T 与 F | 都是 `some (4, true)` | 都是 `some (4, false)` |
| V5-1 | 笔端点 0,1,0,2,1,3,0 | 主线是否在 2 处切段 | 否 | 否 |
| V5-2 | 同上 | 字面版破坏判定与标准化接缝 | 成立，2 对 3 | 成立，2 对 3 |
| V5-3 | 笔端点 0,1,0,2,1,2,0 | 主线是否在 2 处确认 | 是 | 是 |
| V6-1 | 3.4 的二周期模型 | `ReturnUnderBudgetStmt cycle 0 1 0 0` | 假 | 假 |
| V6-2 | 核外回复力恒零的静止模型 | 把结论换成越沿 | 假，任意期限 | 假，任意期限 |
| V7-1 | 底层三段 `[0,2]`，同级别规则，空塔 | 是否合格作 `DecompExistsSpec` 的见证 | 合格 | 不合格 |
| V7-2 | 同上，首行 `[0,3]` 的单层塔 | 同上 | 合格 | 合格 |
| V7-3 | 同上输入，默认九段规则，空塔 | 同上 | 合格 | 合格 |
| V7-4 | `sameLevelRule 0 noCapRule`，5→6→0→2→1 | 底层 `ends` 在起点 0、1 | `[]`、`[(4, 0)]` | `[]`、`[(4, 0)]` |

说明：

- V7-1 至 V7-3 比较的是指定塔是否合格，不是全局存在命题的真假。
- V4-6 取自差分例子表，其余 r2 新增行取自工位的新增见证表。
- V3、V4、V7 各行须在 #2296 的 PR 里以 `ChanTest` 落地。V3-12 的账本行与 V3-14、V3-15、V4-2 的 `Finished` 行需要正层深账本夹具，独审与见证工位各有一份可用的写法。V5、V6 的被测定义不改，入库放在 FM-33、FM-81、FM-52b。

## 六、台账修订

以 L 的 `HISTORY.md` 与 `formalization.yaml` 为底。`HISTORY.md` 的每一行与 yaml 里非空的 `history_revision` 须逐字相同，下面每一项两处同步改。逐字相同只能防两份不一致，防不住两份一起写错，所以内容本身须由独审对照源码核对（见 G-9）。

| 条目 | 修订 |
|---|---|
| B-9 | 改写修订理由：主线改用方向交替区间序列的依据是 070:48 与 078:42。字面版的断开见证只否证两个字面命题，不描述主线。主线标准化后是否仍为折线另立命题归 FM-33。`exact_proposition` 写明字面版无缺口分支两个析取项各读什么 |
| B-11 | 写明正式判据的三个条件（几何定位、时序下界、首个位置）；扫描器调用同一判据；四段形态只留诊断名 `thirdShapeAt`；054:24 末句登记为审计分离；Signal 层另有阶段与起价条件，破坏与信号不全域同判；上级层非候选位置不再承认是选择。引文增列 054:24 与 020:62。把 `ThirdBuy(d, Z)`、`ThirdBuyLike`、`BreakRetest` 改成真实声明名 `isThirdBuy`、`isPseudoThirdBuy`、`BreakoutRetest` |
| B-20 | 现文写连续逐级严格收缩，与主线 `NestedDivChain`（允许跳层、非严格嵌套）不符。改为：主档允许跳层与非严格嵌套，字面档 `StrictNestedDivChain` 另列（独审指出） |
| B-24 | 补：存在命题改为有条件的首块承诺，不带接口律前件；旧式由空塔平凡满足，登记为同义反复审计条目；新式不推出规范塔存在 |
| B-31 | 补：M19b D2 的落核命题已有显式反例，按止损规则登记否定结果，原声明保留作否证靶 |
| B-32 | 现文用进位公理说明规范唯一。按 #2318 的结论，进位有界对唯一性既不充分也不必要。改为：规范唯一的前提待 FM-21 定，现有负面结果是 `sameLevelRule` 在首段不成核输入上没有规范塔（独审指出） |
| B-38 | 改写：主线并设 `zZone` 与 `zone`，前者按 020:52 只取与成核首段同向的段，是相对位置分类的输入；后者只供几何查询与整块粗化。上级层按起笔方向筛选是模型选择。注明更正 #2320 旧裁定的相关表述 |
| B-6 | 补 P1-1 的分离登记与须在 FM-33 开工前专裁的挂注 |
| B-7 | 补 P1-2 的三名分立、两条样例、字面版冗余条件 |
| B-17 | 备注：越沿式已有纸面证明（#2322 第 7.2 节），只用衰竭与回复两个前提；与 D2 的落核式不是同一个命题 |
| B-18 | 备注：`.reverseThird` 不能由四段位置触发 |
| B-1 | 备注：不设上限的对照规则在四段突破输入上不再闭块 |

**`target_modules`。** 46 条台账去掉票号后共用了 19 个模块名，只有 4 个（四个 Literal 模块）真实存在，其余 15 个须改正（实读；r1 写成 12 个，独审指出）。改法见下表，由第二阶段移植工位对照最终落入 main 的校验器逐项落地（调度已确认）。

| 台账现名 | 改为 |
|---|---|
| `Chan.Defs.Signals` | `Chan.Defs.Signal.Points`，涉及阶段的另加 `Chan.Defs.Signal.Phase` |
| `Chan.Defs.Segment` | `Chan.Defs.Base.Segment` |
| `Chan.Defs.Pen` | `Chan.Defs.Base.Pen` |
| `Chan.Defs.Base` | `Chan.Defs.Base.Instance` |
| `Chan.Defs.Divergence`、`Chan.Defs.Nesting` | `Chan.Defs.Dynamics.Divergence` |
| `Chan.Defs.Trend` | `Chan.Defs.Level.TrendType` |
| `Chan.Defs.Level` | 按条目内容取 `Chan.Defs.Level.Rule`、`CarryNine`、`NoCap`、`SameLevel` 中的实际模块 |
| `Chan.Defs.Center` | `Chan.Defs.Center.Center` |
| `Chan.Defs.Order` | `Chan.Defs.Order.Bar` 或 `Chan.Defs.Order.IntervalAlg` |
| `Chan.Defs.Decomposition` | `Chan.Defs.Level.Canonical`、`Chan.Defs.Level.Tower`，涉及分解参数的另加 `Chan.Defs.Signal.Phase` |
| `Chan.Defs.Axioms` | `Chan.Hypotheses.Dynamics`、`Chan.Defs.Limits.Liveness` |
| `Chan.Defs.Glossary`、`Chan.Audit.Ledger`、`Chan.Audit.Cases` | 不是现有模块，按校验器允许的写法处理 |
| `#2323` | 移出模块列表，放进校验器允许的票号字段 |

## 七、声明锁验收口径

1. **移植保真。** 39 个模块落到 W1 定稿的 main 之上，不做修订，空锁跑一次。`LOCK_UNLISTED` 条数须等于 Mac 预演的 3,420（转述），且只覆盖 32 个受锁模块。对不上先查移植。
2. **修订后生成全锁。** 按 R1 至 R8 改完，从最终候选生成全锁，七步全绿。
3. **锁差分受控。** 修订前后两份全锁的差分只允许下列声明及其由 Lean 自动生成的辅助常量出现差异：
   - 新增：`thirdShapeAt`、`firstShapeIndex?`、`zSegs`、`zZone`。
   - 变更：`thirdAt`、`firstBreakOrExpand?`、`expandsWith`、`classifyTrend`、`thirdGeometry`、`thirdPoint`、`DivGeometry.trendSide`、`DecompExistsSpec`。
   
   本版的修订不含任何手写引理，r1 示范实现里的私有引理已经去掉。定义体引用了上列常量的下游声明，其锁条目是否随之变化取决于设施的编码方式，起草人没有在 R28 上核过；若有变化，逐条列出并说明原因，由独审判定。名单与说明之外的任何差异按 BLOCK 处理。
4. **非锁域。** 3 个 Proxy 与 4 个 ChanDyn 模块零告警编译。
5. **锁文件只由设施生成。**

## 八、非作者独审验收门

#2296 的 PR 在进入 `deepagents/review` 之前，须在精确 head 上过下列各门。G-4 至 G-7 与 G-9 由 Astra `max` 在 Mac 上独立进程执行。

| 门 | 内容 |
|---|---|
| G-1 | 最终 R28 `run.py` 七步全绿 |
| G-2 | `pytest -q tests/test_retired_references.py` 通过 |
| G-3 | DevSkim 零新增告警 |
| G-4 | 四步引文核验，覆盖新增与改动的全部文档串、`HISTORY.md` 与 yaml 的改动行 |
| G-5 | 行为见证复验：第五节 V3、V4、V7 各行在候选 head 的真实定义上逐条复算，OLD 值在四个 W2 提交上复算。另做扫描器差分与对拍，判据见表后 |
| G-6 | 声明独审清单（总计划 3.6）：量词与严格性、等号口径、垃圾值、前提可满足、抽象测试、结论形状、`module` 合规、导入边界 |
| G-7 | 判据单一性走读：`firstBreakOrExpand?` 里除调用 `thirdAt` 外没有第二份第三类几何条件；`zone` 没有任何分类消费者，也没有接在任何失败分支上；`thirdShapeAt` 只被 `firstShapeIndex?` 消费 |
| G-8 | 锁差分符合第七节第 3 条 |
| G-9 | `HISTORY.md` 与 yaml 的 `history_revision` 逐字对应；第六节所列条目的内容对照源码核对属实；`target_modules` 全部对上真实模块；第四节的同步交付物清单已落位 |

**G-5 的差分与对拍判据。** 枚举空间取价位 0 到 4、长度不超过 7 段的全部端点相接路径，seed 取 0，每档 109,225 条。OLD 与候选的 `firstBreakOrExpand?` 逐条比较，差异按 OLD 实际命中的分支与下标归类，顺序判定：

1. 四段：OLD 的结果来自 `k` 等于成核起点加 2 的第三类事件。
2. 非候选位置：OLD 的结果来自 `k` 大于最大延伸枢的 `stop` 的第三类事件。
3. 仅扩展标志变：切点相同，标志不同。
4. 切点由有变无且不属前两类。
5. 其他。

第 4、5 类必须为空。回归基准（求值，NEW2）：

| 档 | 子集 | 总差异 | 1 四段 | 2 非候选位置 | 3 仅标志 | 4 | 5 |
|---|---|---:|---:|---:|---:|---:|---:|
| T | 严格交替 | 306 | 276 | 0 | 30 | 0 | 0 |
| T | 含相邻同向段 | 7112 | 6184 | 872 | 56 | 0 | 0 |
| F | 严格交替 | 62 | 32 | 0 | 30 | 0 | 0 |
| F | 含相邻同向段 | 2148 | 1760 | 304 | 84 | 0 | 0 |

对拍：同一枚举空间上，候选扫描器在 T 档有值，当且仅当从 seed 起的最大延伸枢的 `departureIndex?`（上侧或下侧）有值，且切点等于按该下标与 `gap` 规则算出的值。基准是 109,225 条 0 反例。

同一道门两次 BLOCK 即熔断，不再修补，改查两次修补共用的前提（总计划 3.6）。

## 九、解除围栏之后的派发序列

| 步 | 工位 | 内容 |
|---|---|---|
| T0 | 主控 | 把裁定书与随附材料推到证据分支。r1 在 `evidence/2296-ruling-r1`，r2 在 `evidence/2296-ruling-r2` |
| T1 | Astra `max`，Mac，只读 | 对裁定书做异家族独审 |
| T2 | Sol，Mac，新工作树，基线为 W1 定稿的 main | 按清单移植 39 个模块与两份台账，跑第七节第 1 条 |
| T3 | Sol，同一工作树 | 按 R1 至 R8 修订，落第五节见证，改台账，落同步交付物 |
| T4 | Sol，同一工作树 | 生成全锁，跑 G-1 至 G-3 与 G-8 |
| T5 | Astra `max`，Mac，独立进程 | G-4 至 G-7、G-9 |
| T6 | 主控 | 开 PR，过 `deepagents/review` 与 `ci-ok`，strict 追平后合入，在 #2296 写 resolution 并关票 |

T0 与 T1 已获调度批准，在围栏解除之前进行。T2 起各步须等围栏解除。T2 与 T3 可以对照见证工位 NEW2 树的统一差异，但须在 W1 定稿的 main 之上重做，不得把临时树当作候选。

给 T3 修订工位的写入授权须包含：6 个被修订的 `Chan/Defs` 模块、`ChanTest`（见证）、`ChanExplore`（差分与对拍，`#eval` 只许在这里）、`statement-lock.json`、`HISTORY.md`、`formalization.yaml`，以及设施提供的 Verso 与 Challenge 载体。其余照总计划 3.9 的十四条。r1 漏列了 `ChanTest`，独审指出。

## 十、已知未决事项

下列各条都有读数，都不在 #2296 里改，写在这里是为了不让冻结看起来比实际干净。

| 事项 | 读数来源 | 去向 |
|---|---|---|
| 破坏与正式信号不全域同判（Signal 层另有阶段与起价条件） | V3-15 | FM-25 待裁 |
| `noCapRule` 在四段突破输入上不闭块 | V3-7、差分第 1 类 | FM-23 |
| `sameLevelRule` 在首段不成核输入上没有规范塔，`CanonicalUniqueSpec` 对它为假 | V7-4 与独审论证 | FM-21、FM-23 |
| 上级层按起笔方向筛 Z 段、上级层非候选位置不承认，都是模型选择 | 3.1、3.2 | 台账 B-11、B-38；FM-80 给分离见证 |
| 裁定四（M15 只判出核）的论证须重做 | 3.2 | FM-25 |
| B-17 的三个前件没有被纸面证明用到 | 3.4 | FM-51 开工前的声明评审 |
| P1-1 特征序列合并方向 | 3.7 | FM-33 开工前专裁，可能改锁 |
| 成核三段方向与走势方向的关系主线未承载 | 3.7 | FM-24、FM-85 |
| 第三类点五段条款不在教义正本 | 3.1 | FM-73 移交清单 |
| 阶段不是单向推进：同一枢上可由离开回到震荡 | 独审：0→1→0→3→2→3→0 的切点 3、4、6 | FM-25 |

## 十一、对 r1 独审各项的处置

| 独审项 | 结论 | 处置 |
|---|---|---|
| 1 引文 | PASS | 引文不变 |
| 2 P0-3 | BLOCK | 撤回反向离开承接的说法与终结三分的过宽说法，改为 3.1 的精确登记；`.strongest` 只称几何强档 |
| 3 A-1 | BLOCK | A-1 作废。判据改为单一的 `thirdAt`（加首个位置条件），扫描器调用它。V3-9 至 V3-12 与对拍为证 |
| 4 P0-4 | BLOCK | 撤回全称论断，改为 3.2 的范围说明，V4-4 入表；按起笔方向筛选写明是模型选择 |
| 5 #2320 更正 | BLOCK | 采纳独审对三条理由的重算，不再称旧理由证明裁定四，接口约定作为既定设计保留 |
| 6 P0-5、P0-6 | BLOCK | B-17 改为纸面已证；字面版分支的描述改准；FM-81 交两个否证靶 |
| 7 P1-3、B-1 | PASS | 不变，另补不推出规范塔存在 |
| 8 其余 P1 | BLOCK | P1-4 改为主线未承载；平移不变的错误说法随 P1-5 表移到附录并改正 |
| 9 证书 | PASS | 采信，写入 3.8 |
| 10 R1 至 R8 | BLOCK | 取消五处纯文档串修改，33 个字节不变成立；删去 `thirdSellAt` 的旧半句；补正层深信号、恰触核、`classifyTrend` 与 `trendSide` 的见证；补同步交付物清单 |
| 11 见证 | BLOCK | V3-8 更正为对照扫描器的实际值 |
| 12 台账、锁、九门 | BLOCK | G-5 换成按 OLD 命中分支归类的五类与基准；G-7 改为判据单一性走读并有全枚举对拍；私有引理去掉；补 B-20、B-32；模块名数字更正为 15 |
| 13 W3 至 W6 | BLOCK | 计划移到附录并逐条改正，不再属本文受审面 |
| 14 规则符合性 | BLOCK | 扫描器与 `thirdAt` 合一，消除同枢两份判定；破坏与信号的差异如实登记，不再宣称同判 |
| 15 其他 | BLOCK | 写入授权补 `ChanTest` 等；更正 Mathlib 导入的说法 |

## 十二、未核事项与原件摘要

**没有核验的事。**

- 第五节与 G-5 的数值是从见证工位的回复转抄的，起草机读不到原件。独审须对照原件复核。
- 差分与对拍只覆盖价位 0 到 4、长度不超过 7 段、seed 取 0 的端点相接路径。端点不相接的抽象序列、更长的路径、其他 seed 没有枚举。
- V7-4 的不存在性没有 Lean 证书，只有独审的论证与两个 `ends` 读数。
- 第七节第 3 条里下游锁条目是否变化，没有在 R28 上核过。
- Mac 预演读数（3,420 条等）与 R28 设施内容是转述。
- 3.7 的 P1-2 两条样例由起草机只读工位手工代入、独审确认成立，没有经见证工位求值。这是本文唯一没有求值读数的行为断言。
- #2324 的 80 条引文没有重跑。
- NEW2 树为通过全包构建补了一个 R28 的空根文件 `ChanExplore.lean`，这是临时树的事，不是修订的一部分。

**Mac 见证工位原件摘要（求值，工位回贴）。** 目录 `/Volumes/AgentStorage/fm/tmp/2296-witness-r1/`。

| 文件 | sha256 |
|---|---|
| `REPORT.md`（r1 的 25 行） | `6153a732862a7339ffb1bacc3d8c07f40d850e5020d1ce011e8c725c7e6c8914` |
| `REPORT-r1b.md` | `c5339f0b9ff82990988b38e3f5b289592e8774e86fef63f56dee7811dcc2135f` |
| `REPORT-r2.md`（NEW2） | `7cb1efc4d37f336a8741c55f7d7df3cecc45964a4f7168f86505b9fbfacd7b95` |
| `NEW2-vs-OLD.diff` | `39100bbfa5a6af50f6ac01b934b8101377fa390121e85f314edabc2ad2c73761` |
| `witness-r2.tsv` | `a962e245bb952e271ad336fe02dbb78c8da271aa95cec29f33b0f8fd7862a4bd` |
| `differential-r2.tsv` | `fb6206af93d331170751e2e6ea5ec7b0b47c5f6666a8ed667c0e9c2bb12bfce6` |
| `examples-r2.tsv` | `ba1948396647089ce31d72341d3fb645849016d7e8873f63cdb535a3625ddb08` |
| `summary-r2.json` | `fc09349109add9b783470cc1e9ec9b593ef9a86cd043cc6f83160a649db9ddd3` |
| `module-sha256.tsv` | `dc748fcc397af1cb8bca2a79ba396fee556e3c9c2067449e7616a1eb7b4fec0f` |

r1 独审报告在 `/Volumes/AgentStorage/fm/tmp/2296-ruling-review-r1/REVIEW.md`，独审的四份 Lean 文件在同目录。

## 修订记录

**r1 到 r2。** 五道裁决题的结论没有变。

1. A-1 作废。正式判据加首个位置条件，扫描器改为调用 `thirdAt`。
2. `zZone` 改为与 `zone` 同构的折叠，不带引理。
3. 撤回四处过宽或错误的论断：四段落到反向离开一支；全覆盖外缘永远相交；旧裁定四由理由二、三独立支撑；B-17 既无证明也无反例。
4. 取消五处纯文档串修改。
5. 见证表全部换成求值，更正 V3-8，新增若干行。
6. G-5、G-7、G-9 重写，锁差分名单更新。
7. 补同步交付物清单、已知未决事项表、对 r1 独审的处置表。
8. W3 至 W6 的分解与 P1-5 读法表移到计划附录。
