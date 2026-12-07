# 票 #2323 收口盘点报告独立审阅与核验（AUDIT）

- 审阅人角色：独立非作者审阅（`gemini-4-neon`）
- 被审报告：`/Volumes/AgentStorage/fm/tmp/fm-close-2323/CLOSEOUT.md` 及同目录 `evidence/`（镜像分支 `wip/fm-pre-research-mirror` 提交 `1c1be3c95033763bf050b0ba8e4c02034a118c99` 的 `pre-research/fm-close-2323/`），作者 `gpt-6.2-astra`
- 工作目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-close-2323-audit/`
- 实核基线提交：`f6012b17cb9b1f208b95c1fd444daa80a5776e47`（开工时对 `/Users/silencehan/Projects/NewChanlun` 只读执行 `git rev-parse origin/main` 与 `git ls-remote origin refs/heads/main` 均得此 SHA；盘点基线 `55337a31d0c7a8e8c32a77a78b2c1ce4126cf8df` 至本头仅差 `#2550`，`git log --stat` 实核仅修改 `.github/workflows/ci.yml`，未触及 `formal_math/` 或 `docs/chanlun/text/blog/`）
- 对照 R8 提交：`af2362c01ea618b004fc177a7395c225f821e844`
- 引文规则依据：`docs/agents/doctrine-rules.md`（全文已读，重点核验第 126 至 130 行：博文正本路径钉死 `docs/chanlun/text/blog/`，核行号、逐字连续子串、作者归属即 `↑正文` 分界加行首注标记、以及目视避开行内注）

---

## 第一部分：逐项独立核验结论

### 第 1 项：三处硬差异

**判定：成立。**

逐字核对博文正本 `docs/chanlun/text/blog/` 对应行与仓库交付文本，三处均把正本单行内不连续的两段字符直接拼成一句：

1. **B-5，`formal_math/formalization.yaml:292`（`quote` 在第 296 行，准入 `admit_id: 137`），课行 `017:40`**
   - 交付引文：`这里有一个递归的问题，就是这次级别不能无限下去，就像有些半吊子哲学胡诌什么，而“分”不是无限的，按照量子力学，物质之分是有极限的，同样，级别之次也不可能无限，在实际之中，对最后不能分解的级别，其缠中说禅走势中枢就不能用“至少三个连续次级别走势类型所重叠”定义，而定义为至少三个该级别单位K线重叠部分。`
   - 正本整行相关片段（`docs/chanlun/text/blog/017-第17课.md:40`，处于 `↑正文` 分界前，无行首注）：`换言之，缠中说禅走势中枢就是至少三个连续次级别走势类型重叠部分所构成。这里有一个递归的问题，就是这次级别不能无限下去，就像有些半吊子哲学胡诌什么“一分为二”，而“分”不是无限的，按照量子力学，物质之分是有极限的，同样，级别之次也不可能无限，在实际之中，对最后不能分解的级别，其缠中说禅走势中枢就不能用“至少三个连续次级别走势类型所重叠”定义，而定义为至少三个该级别单位K线重叠部分。一般来说，对实际操作，都把这最低的不可分解级别设定为1分钟或5分钟线，当然，也可以设定为1秒种线，但这都没有太大区别。`
   - 核验差异：交付文本删去中间的 `“一分为二”`（该词在 `formal_math/sources/admit/candidate/tier1_candidate.jsonl` 的 `id: 137` 被切分为两段 `author_spans: [[35, 72], [78, 191]]`），将两段直接拼接，不再是正本该行的连续子串。

2. **B-14，`formal_math/formalization.yaml:1036`（`quote` 在第 1040 行，准入 `admit_id: 877`），课行 `054:60`**
   - 交付引文：`注意，并不是说一定要形成该级别第三类卖点后才能大幅度下跌，完全可以用该级别以下小级别的第三类卖点就突破中枢，但有一点是肯定的，就是只要足够长时间，该级别的这第三类卖点一定会出现的，当然，在最极端的情况下，这个卖点离中枢很远的位置了，但有一点是肯定的，就是该卖点后一定继续向下。`
   - 正本整行相关片段（`docs/chanlun/text/blog/054-第54课.md:60`，处于 `↑正文` 分界前，无行首注）：`注意，*并不是说一定要形成该级别第三类卖点后才能大幅度下跌，完全可以用该级别以下小级别的第三类卖点就突破中枢，但有一点是肯定的，就是只要足够长时间，该级别的这第三类卖点一定会出现的，当然，在最极端的情况下，这个卖点离中枢很远的位置了，但有一点是肯定的，就是该卖点后一定继续向下。而上涨的情况相反……`
   - 核验差异：交付文本删去 `注意，` 与 `并不是说` 之间的星号 `*`（准入表 `id: 877` 记为两段 `author_spans: [[0, 3], [4, 139]]`），拼接后不再是正本该行的连续子串。

3. **B-14，`formal_math/Chan/Audit/Literal/SignalsAndLevels.lean:218`（紧接第 219 行 `b14_nextLegBreaksPriorLow` 前的文档串），课行 `054:60`**
   - 交付引文与正本差异同上条（删去 `注意，` 后的 `*`），属于同一原句在 Lean 文档串中的副本。

---

### 第 2 项：指定引文全量复核

**判定：成立。**

独立编写脚本 `scripts/verify_designated_quotes.py`（未复用作者脚本），覆盖 `formal_math/formalization.yaml` 全部 `citations[*].quote` 字段与 `formal_math/Chan/Audit/Literal/` 四个文件文档串（`/-- ... -/`）内全部 `[NNN:L]「...」` 指定引文（并单独确认文档串之外的块注释与行注释中不存在 `[NNN:L]「...」` 指定引文，且文档串内所有带 `引文：` 或 `旁证：` 前缀的行均匹配该格式）。

- 复核范围与总计：**673 条**指定引文（与盘点报告 673 条完全一致）：
  - `formal_math/formalization.yaml`：379 条（一级 238 条，二级 141 条）
  - `formal_math/Chan/Audit/Literal/*.lean`：294 条（一级 273 条，二级 21 条；分文件：`DynamicsAndAudit.lean` 47、`OrderAndCenter.lean` 127、`PenAndSegment.lean` 55、`SignalsAndLevels.lean` 65）
- 归属与注检查：511 条一级引文全部位于对应课的 `↑正文` 分界之前、零行首注；全部 673 条指定引文内容内部均零行内注标记（`（注：`/`(注：`/`（娇注：`/`(娇注：`/`（娇：`/`(娇：`）。
- 非连续子串清单：恰好 **3 条**（与盘点报告 3 处完全一致）：
  1. `formal_math/formalization.yaml:296`（B-5，一级，`017:40`，`admit_id: 137`）：跳过 `“一分为二”` 拼接
  2. `formal_math/formalization.yaml:1040`（B-14，一级，`054:60`，`admit_id: 877`）：跳过 `*` 拼接
  3. `formal_math/Chan/Audit/Literal/SignalsAndLevels.lean:218`（B-14，一级，`054:60`）：跳过 `*` 拼接
- 其余 670 条均为对应正本课行的精确连续子串。日志存 `logs/designated_quotes.log` 与 `logs/designated_quotes.json`。

---

### 第 3 项：叙述里的引号片段

**判定：部分成立（报告列出的 39 处 29 种写法逐一核实均确实非正本连续原话；但同等条件下报告漏报 2 处归属作者的引号转述，另发现 1 处跨课行归属细节与引号总计数 161 对 160 的 1 条嵌套引号差异）。**

独立编写 `scripts/scan_narrative_quotes.py` 扫描 `formalization.yaml`（非 `quote:` 行）、`HISTORY.md` 与 `Chan/Audit/Literal/*.lean`（去除已核的 `[NNN:L]「...」` 指定引文）所有含课行号的叙述行，共检出引号片段 161 个（含 `formalization.yaml:1058` 嵌套引号导致的 +1，其余与报告 160 个吻合），其中 72 个命中同行正本连续子串，89 个未命中。经人工逐条筛除项目概念名、修订前旧称、反事实描述与被订正写法后，核验结果如下：

#### 3.1 报告所列 39 处（29 种写法）逐位置核对与分类

分类口径：(a) 只差空格、全角半角或标点形态；(b) 缩写、改写或把不相邻的词拼在一起；(c) 明示省略号的节引。

| 序号 | 位置 | 引号内文字 | 对应课行 | 正本该行实际相关文字 | 分类 |
|---:|---|---|---|---|---|
| 1 | `formalization.yaml:140` | 三段相连必有重叠 | `019:1058` | 三段是互相连着的，三段必然有重叠 | (b) |
| 2 | `HISTORY.md:6` | 三段相连必有重叠 | `019:1058` | 三段是互相连着的，三段必然有重叠 | (b) |
| 3 | `OrderAndCenter.lean:391` | 三段相连必有重叠 | `019:1058` | 三段是互相连着的，三段必然有重叠 | (b) |
| 4 | `formalization.yaml:153` | 低点不跌破 ZG | `020:60` | 其低点不跌破ZG | (a) 多空格 |
| 5 | `formalization.yaml:290` | 如何设计都不影响唯一分解证明 | `101:58` | 如何设计都不会影响到唯一分解定理的证明 | (b) |
| 6 | `formalization.yaml:290` | 笔作基底稳定性极差 | `083:14` | 也就是用笔当成构成最小中枢的零件，但这样构造出来的系统，其稳定性极差。 | (b) |
| 7 | `formalization.yaml:552` | 按哪种精度都没有任何实质影响 | `059:36` | 至于按哪种精度，都没有任何实质影响。 | (a) 缺逗号 |
| 8 | `formalization.yaml:729` | 跌破前面男上位最低位则在反弹中出清 | `013:26` | 一旦该缠绕中出现跌破前面男上位的最低位（注：创新低），就意味着买入程序出现问题，必须在任何一个反弹中把股票出清 | (b) |
| 9 | `formalization.yaml:729` | 不破第一类买点就介入 | `086:80` | 只要不破第一类买点的位置，就介入 | (b) |
| 10 | `formalization.yaml:729` | 必成更大中枢 | `053:30` | 其意义就是必然要形成更大级别的中枢 | (b) |
| 11 | `formalization.yaml:798` | 必成更大级别中枢 | `053:30` | 其意义就是必然要形成更大级别的中枢 | (b) |
| 12 | `HISTORY.md:14` | 必成更大级别中枢 | `053:30` | 其意义就是必然要形成更大级别的中枢 | (b) |
| 13 | `formalization.yaml:968` | 100% 获利 | `053:151` | 100%获利 | (a) 多空格 |
| 14 | `HISTORY.md:16` | 100% 获利 | `053:151` | 100%获利 | (a) 多空格 |
| 15 | `formalization.yaml:979` | 必然赢利 | `021:62` | 市场必然产生赢利的买卖点，只有第一、二、三类。 | (b) |
| 16 | `formalization.yaml:1145` | 一旦这次的下跌最终完成……必然回到2990点之上 | `105:518` | 一旦这次的下跌最终完成，针对6124点下来的最低反弹理论确保幅度是必然回到2990点之上 | (c) |
| 17 | `formalization.yaml:1340` | 可以通过逐级定位 | `027:44` | 定理：某大级别的转折点，可以通过不同级别背驰段的逐级收缩范围而确定。 | (b) |
| 18 | `HISTORY.md:24` | 可以通过逐级定位 | `027:44` | 定理：某大级别的转折点，可以通过不同级别背驰段的逐级收缩范围而确定。 | (b) |
| 19 | `formalization.yaml:1503` | 至少大一级别中枢震荡 | `099:30` | 一个走势级别完成后必然面临至少大一级别的中枢震荡 | (b) 缺“的” |
| 20 | `HISTORY.md:27` | 至少大一级别中枢震荡 | `099:30` | 一个走势级别完成后必然面临至少大一级别的中枢震荡 | (b) 缺“的” |
| 21 | `formalization.yaml:1570` | 技术高点完全可以在背驰的情况下介入 | `103:32` | 当然，如果你技术高点，完全可以在背驰的情况下介入 | (a) 缺逗号 |
| 22 | `formalization.yaml:1655` | 60 分钟图上连 1 分钟中枢都没形成 | `102:346` | 这次下来，目前只走了4个线段，连一个1分钟的中枢都没形成，注意，这是60分钟图上的1分钟中枢。 | (b) |
| 23 | `formalization.yaml:1838` | 纯公理化类几何系统 | `105:622` | 而且是一个纯公理化的类几何系统 | (b) 缺“的” |
| 24 | `formalization.yaml:1886` | 比……弱 | `033:26` | 向上离开比向下离开要弱 | (c) |
| 25 | `DynamicsAndAudit.lean:141` | 比……弱 | `033:26` | 向上离开比向下离开要弱 | (c) |
| 26 | `formalization.yaml:2131` | 1、形成笔；2、不形成笔 | `080:30` | 1、形成笔，也就是构成一个底分型与顶分型间有不共用的K线。2、不形成笔，也就是构成的底分型与这顶分型之间只有共用的K线。 | (b) |
| 27 | `PenAndSegment.lean:480` | 1、形成笔；2、不形成笔 | `080:30` | 1、形成笔，也就是构成一个底分型与顶分型间有不共用的K线。2、不形成笔，也就是构成的底分型与这顶分型之间只有共用的K线。 | (b) |
| 28 | `formalization.yaml:2164` | 所有顶点必然是顶分型 | `080:28` | 一、所有的顶点都必然是顶分型。 | (b) |
| 29 | `HISTORY.md:36` | 所有顶点必然是顶分型 | `080:28` | 一、所有的顶点都必然是顶分型。 | (b) |
| 30 | `formalization.yaml:2221` | 有两种可能的情形，一、…… | `093:26` | （1，0）的出现，有两种可能的情形，一、该对应的上涨出现明确的背驰完全地确认结束 | (c) |
| 31 | `formalization.yaml:2221` | 三、…… | `093:30` | 三、如果市场最终选择（1，1），那么这个（1，0）区间就有着极为重要的意义。 | (c) |
| 32 | `formalization.yaml:2301` | 按通常的情况下……是必然的事情 | `102:428` | 不过，按通常的情况下，最终回拉图中3的位置是必然的事情 | (c) |
| 33 | `formalization.yaml:2301` | 基本就是必然的，至少 90% 多以上的把握 | `108:192` | 因此，出现更大级别的反弹基本就是必然的，至少90%多以上的把握。 | (a) 多空格 |
| 34 | `formalization.yaml:2330` | 最安全的底线 / 几乎绝对安全的标准 | `006:22`、`006:42` | `006:22`：认购权证最安全的底线；`006:42`：所以你就有了一个几乎绝对安全的标准 | (b) 跨行拼接 |
| 35 | `formalization.yaml:2510` | 背驰级别不小于转折级别 | `052:22` | 而背驰的级别一定不小于转折的级别 | (b) |
| 36 | `HISTORY.md:39` | 背驰级别不小于转折级别 | `052:22` | 而背驰的级别一定不小于转折的级别 | (b) |
| 37 | `DynamicsAndAudit.lean:393` | 超过 9 次即升级切换 | `092:22` | 不过Zn的数量不会过于庞大，不会超过9个数据，超过了，次级别就要升级了 | (b) |
| 38 | `OrderAndCenter.lean:393` | N 字 | `019:1058` | 你自己画一个N字 | (a) 多空格 |
| 39 | `OrderAndCenter.lean:452` | 画一个 N 字无论怎么画都画不出一个没重合的 | `019:1058` | 你自己画一个N字，上、下、上，无论你怎么画都画不出一个没重合的。 | (b) |

分类汇总（报告原 39 处）：(a) 类 7 处（6 种写法）；(b) 类 26 处（18 种写法）；(c) 类 6 处（5 种写法）。

#### 3.2 报告漏报的同条件非连续原话引号片段（2 处归属作者的引号转述 + 1 处跨课行归属细节）

| 序号 | 位置 | 引号内文字 | 对应课行 | 正本该行实际相关文字 | 分类与说明 |
|---:|---|---|---|---|---|
| 漏-1 | `formalization.yaml:2648`（B-46 `exact_proposition`） | 非本 ID 理论 / 经验预测辅助 | `080:314`、`096:174`、`105:566` | `080:314`：“没有用本ID的理论分析”；`096:174`：“因为点位和时间涉及预测”；`105:566`：“都是一些经验性的东西，和本ID的理论没什么关系，但可以辅助性应用” | **(b) 漏报**：原句写作「均属作者在二级旁证 080:314/096:174/105:566 自认的“非本 ID 理论 / 经验预测辅助”」，明确归属作者且以斜杠拼接概括，与报告纳入的 `YAML:2330` 同型却被漏报 |
| 漏-2 | `formalization.yaml:1846`（B-30 `exact_proposition`） | 公理化是纯数学证明前提 | `105:438` | `105:438`：“没有数学公理化，哪里会有什么纯数学的证明？” | **(b) 漏报**：原句写作「此处仅作作者本人关于“公理化是纯数学证明前提”的方法论旁证」，带作者归属引号但非原句逐字 |
| 细节 | `formalization.yaml:1351`（B-21 `exact_proposition`） | 小级别转大级别 | `043:34`、`044:24`、`105:452` | `105:452` 确有“小级别转大级别”，但 `043:34` 与 `044:24` 二行均不含该七字词组（`044:24` 写“小级别顶背驰引发大级别向下”） | 该句前半写作「一级正文 043:34 与 044:24 将“小级别转大级别”界定为……」，因同行末引 `105:452` 使机械扫描命中而未报警；属术语统称，非 `043:34`/`044:24` 逐字原话 |

---

### 第 4 项：过时句子

**判定：成立，且需将每条精确归入「确实过时」「时态问题」「没有问题」三档（盘点报告第 6 节把它们混称为「容易误判的文字」，未对 B-21 与三处小标题定性为确实过时）。**

逐条核对今天主干（`f6012b17cb`）声明与同条目修订段：

1. **B-21（`formalization.yaml:1351`）**：原文「二者语义定义不同，主线先分立为两个独立谓词，待后续形式化厘清其具体逻辑蕴含关系（不提前作无据的“互不蕴含”断言）。」
   - 判定：**确实过时**。
   - 依据：主干 `Chan/Defs/Dynamics/Divergence.lean:490` 实落 `SmallDivTriggersBigTurn`，`:356` (`DivGeometry.confirmedCase?`) 与 `:390` (`trendEndClassify`) 实落 `.reverseThird`（旧草拟名 `TrendEndByThirdBuy` 未交付）；同条目修订段 `formalization.yaml:1369` / `HISTORY.md:25` 已明确记录 `#2479` 在抽象分析器上证得二者相交且互不蕴含（同一行情经现行规则生成两层规范塔的情形尚待核实）。原句仍停留在「先分立、待后续厘清、不提前作互不蕴含断言」状态，与今天主干和同条目修订段直接矛盾。

2. **B-4（`formalization.yaml:221`）**：原文「固定规则下规范分解的存在性与唯一性仍须独立证明」
   - 判定：**时态问题**。
   - 依据：作为一般规则的证明义务该句逻辑不误，但主干 `Chan/Proofs/CanonicalTowerExistence.lean:222-258,293-335`（`#2475`/`#2486`/`#2490`）已对 `carryNineRule`、`noCapRule`、`sameLevelRule`（带对应前提）给出规范塔存在与切点唯一性定理（`localCanonical_carry_param_unique`、`localCanonical_nocap_unique`、`localCanonical_sameLevel_unique` 及 `canonicalUniqueSpec_*`），`Chan/Proofs/CleanSplitLaws.lean:550`（`#2515`）与 `Chan/Proofs/SameLevelSearchLead.lean:596,604`（`#2539`）亦补齐新增规则证明，同条目修订段 `formalization.yaml:279` 已记录该范围。「仍须独立证明」的未完成时态容易被误读为三条现行规则均未获证，应改写区分已证具体规则与一般规则义务。

3. **B-11（`formalization.yaml:811`）**：原文「需在主线中统一收束并与 BreakoutRetest 分离，且明确同侧结构事件 Center.thirdAt 与正式信号 isThirdBuy/isThirdSell 不全域同判。」
   - 判定：**时态问题**。
   - 依据：主干 `Chan/Defs/Center/Center.lean:122,134,138,146,152` 已落 `thirdShapeAt`、`firstShapeIndex?`、`thirdAt`、`thirdBuyAt`、`thirdSellAt`，`Chan/Defs/Signal/Points.lean:35,106,160,168,174,180,186` 已落 `BreakoutRetest` 与信号分层（`thirdGeometry`、`thirdPoint`、`isThirdBuy`、`isThirdSell`、`isPseudoThirdBuy`、`isPseudoThirdSell`），修订段 `formalization.yaml:899`（`#2296`）已写明交付完成。原句仍用「需在主线中……」的计划时态。

4. **B-1（`YAML:87`/`HISTORY:5`）、B-11（`YAML:899`/`HISTORY:15`）、B-38（`YAML:2290`/`HISTORY:38`）修订段小标题「未裁事项登记（本次不改代码）」及 B-1 句首「保留三套独立 BlockRule 实例」**
   - 判定：三处「未裁事项登记（本次不改代码）」小标题均**确实过时**；B-1 句首「保留三套独立 BlockRule 实例」属**时态问题**。
   - 依据：
     - B-1 项（3）已由 `#2475`/`#2486`/`#2487` 结项，项（7）已由 `#2477` 结项，项（9）等价定理已由 `#2480` / PR `#2501` 入 `Chan/Proofs/ScanLoopTight.lean`；且主干在冻结三套之外已于 `#2515` 新增 `Chan/Defs/Level/CleanSplit.lean:158` (`cleanSplitRule`)、于 `#2539` 新增 `Chan/Defs/Level/SameLevelSearchLead.lean:21` (`sameLevelSearchLeadRule`)。
     - B-38 项（7）已由 `#2477` 结项，项（8）已由 `#2481` 实际修改 `Chan/Defs/Center/Center.lean` 文档串（已改代码，不再符合「未裁」与「本次不改代码」）。
     - B-11 项（2）语义已由 `#2296` 语义裁定第 5 项裁定，仅教义正本同步留待 FM-73，不应继续挂在「未裁事项登记（本次不改代码）」标题下。

5. **B-24（`formalization.yaml:1559` / `HISTORY.md:28`）**：原文「明确区分已在所列模块定义的 Lean 规格命题（均非已证定理）」
   - 判定：**时态问题**。
   - 依据：按 `Chan/Defs/Limits/Liveness.lean:41,52,65` 的声明类型，`DecompExistsSpec`、`CanonicalUniqueSpec`、`BoundedTerminationSpec` 与 `LivenessHyp` 自身确实是 `def ... : Prop` 而非 `theorem`；但主干 `Chan/Proofs/CanonicalTowerExistence.lean:293-335`（`#2486`/`#2490`）、`Chan/Proofs/CleanSplitLaws.lean:550`（`#2515`）、`Chan/Proofs/SameLevelSearchLead.lean:596,604`（`#2539`）已为五套具体规则证出 `CanonicalUniqueSpec` 实例。单写「（均非已证定理）」易被误读为所有规格至今全无已证实例，应加注区分定义层声明类型与 `Chan/Proofs/` 已证实例。

6. **B-6（`formalization.yaml:458` / `HISTORY.md:10`）**：原文「线段划分在 Chan/Defs/Base/Segment.lean 以“笔序列 + 起点”为输入」
   - 判定：**没有问题**。
   - 依据：`Chan/Defs/Base/Segment.lean:414` 签名为 `def segmentTrace (cfg : SegRuleConfig) (pens : List (Pen P)) (start : Nat) : List (Segment P)`，其中 `cfg` 为规则配置参数（同段紧接后文即详述主配置 `.main` 与另三种非主配置），`pens` 与 `start` 正是数据输入「笔序列 + 起点」，无过时或错误，不入替换清单。

---

### 第 5 项：否证证书与 11 个靶命题可行性探测

**判定：主干缺少 11 个靶命题绑定否定定理的结论成立；可行性探测 11/11 全部证出。**

#### 5.1 主干检索核验

检索 `formal_math/Chan/Proofs/`（19 个文件）、`formal_math/Chan/Audit/Separation/CenterChoice.lean`、`formal_math/ChanTest/`（12 个文件）以及 `ChanChallenge/`、`ChanDyn/`、`ChanExplore/`：
- 除 `Chan/Audit/Literal/` 自身四文件与 `verification/` 框架引用外，没有任何生产或测试 Lean 文件 `import Chan.Audit.Literal.*`，也没有任何声明提及这 11 个靶命题名。
- 逐一检查上述目录内所有以 `¬` 或 `False` 为结论的 `theorem`/`example`（集中在 `Fm10bExpandBranch.lean`、`CanonicalTowerExistence.lean:589`、`Fm10bParity.lean:234`、`Fm10bChoiceCases.lean:63,125`），均针对 `noCapRule`、`InterfaceLaws` 或 `Fm10b` 协议陈述，无一以这 11 个字面靶命题的否定为结论或在陈述中使用它们。

#### 5.2 11 个靶命题独立可行性探测（Lean 4.36.0，工作目录 `probes/`，不进仓库）

将主干只读副本的 4 个 `Chan/Audit/Literal/*.lean` 编译到临时目录 `build/olean/` 后（四文件均无任何外部导入，自包含编译退出码 0），对全部 11 个靶命题逐一编写独立否定定理文件，经 `leanprover/lean4:v4.36.0` 编译验证。全部 **11/11 均证出否定定理**，编译退出码均为 `0`，无 `sorryAx`，公理全部位于白名单内（`[]`、`[propext]` 或 `[propext, Classical.choice, Quot.sound]`），编译日志存 `logs/probes.log`。

| 组 | 靶命题（前缀 `Chan.Audit.Literal.`） | 探测结果 | 定理陈述 | 见证数据摘要 | 文件与 sha256 | 退出码 | `#print axioms` |
|---|---|---|---|---|---|---:|---|
| B-2 | `b2_reply019ConnectedThreeAlwaysOverlapLiteral` | 证出 | `¬ b2_reply019ConnectedThreeAlwaysOverlapLiteral` | `a=up 10->20`, `b=down 20->0`, `c=up 0->5`（三段闭交空） | `probes/probe_01_b2_overlap.lean` `cc124d29277cdd9528a10648db87c16a8f82a68309a30e79be42452947e2916e` | 0 | 无公理 |
| B-2 | `b2_reply019NoBoundaryOnlyOverlapLiteral` | 证出 | `¬ b2_reply019NoBoundaryOnlyOverlapLiteral` | `a=up 10->20`, `b=down 20->0`, `c=up 0->10`（三段仅在单点 10 相触） | `probes/probe_02_b2_strict.lean` `d45300748d53b7ca8b2935bb8e4bf058932f87c9631654dff34242bfbe7ba6e2` | 0 | 无公理 |
| B-2 | `b2_lesson67SameUpSegAlwaysOverlapsLiteral` | 证出 | `¬ b2_lesson67SameUpSegAlwaysOverlapsLiteral` | `strokes=[0->10, 10->4, 4->12, 12->1, 1->3, 3->2, 2->15]`, `segLen=7`, `k=1`（`S1=[4,12]` 与 `S2=[1,3]` 不相交） | `probes/probe_03_b2_lesson67.lean` `bd229ab4f5048ce895c4afb0ca98b619b036d1f3b088f0efd866817271652d63` | 0 | `[propext]` |
| B-3 | `b3_literalThirdDisjointFromOscillation` | 证出 | `¬ b3_literalThirdDisjointFromOscillation` | `coreZ=[10,20]`, `segs=[up 15->30, down 30->20]`, `i=0`（回试低点 20 恰等于 `ZG`，字面三买与震荡同真） | `probes/probe_04_b3_disjoint.lean` `35b8fe3484030eb8a7d2ceb63d3e9d5e41bb926b24816dbdd1e51374f435f107` | 0 | `[propext]` |
| B-9 | `b9_standardizedStrokeSegsAlwaysConnectedLiteral` | 证出 | `¬ b9_standardizedStrokeSegsAlwaysConnectedLiteral` | `d1=.up`, `st1=[0->15, 15->10, 10->16]`, `st2=[16->8, 8->20, 20->6]`, `confirmTail=[]`（标准化后 `16 != 20` 断开） | `probes/probe_05_b9_strokes.lean` `9b6864af0d09203dbcc95cdd0bcda5f38b8e430d7399fbc9f2b9dda76f2c1ef0` | 0 | `[propext]` |
| B-9 | `b9_standardizedAlwaysConnectedLiteral` | 证出 | `¬ b9_standardizedAlwaysConnectedLiteral` | `s1=up 0->16 [0,16]`, `s2=down 16->6 [6,20]`（标准化后 `16 != 20` 断开） | `probes/probe_06_b9_abstract.lean` `7bbeb671bb78d9a504a72a3743f2bd7a8f495bef4b6123a1a741c88decaab1be` | 0 | 无公理 |
| B-23 | `b23_unconditionalHigherCenterWithoutLivenessLiteral` | 证出 | `¬ b23_unconditionalHigherCenterWithoutLivenessLiteral` | `t1=up [0,10]`, `base n = -10*(n+1)`, `centerAt n` 由 `s1=[base n-5, base n-1]`, `s2=[base n-4, base n-1]`, `s3=[base n-4, base n-2]` 组成，全程无缺口 `.subWave` 向下连接（每对相邻中枢 `[dd,gg]` 严格分离，且 `centers 0` 在 `t1` 下方） | `probes/probe_07_b23_liveness.lean` `359694e816ca33093ba6351660620707b915f407843d79a39cb773a165a054fd` | 0 | `[propext, Classical.choice, Quot.sound]` |
| B-36 | `b36_standAboveEdgeEnsuresPenBeforeFailureLiteral` | 证出 | `¬ b36_standAboveEdgeEnsuresPenBeforeFailureLiteral` | 底分型 `[10,20],[5,15],[8,18]`（`upperEdge=20`），`confirmBars=[[21,30]]`，`followUp=[[0,25]]`（首次破底截断后 `drop 3` 仅余 2 根 K 线，无法构成顶分型） | `probes/probe_08_b36_stand.lean` `1da4e4ff2a1b6ea4d1f5b5c145221d5358fff4a5129c28e8fd12f0bba95522d6` | 0 | `[propext]` |
| B-38 | `b38_centerTheorem2ExhaustiveLiteral` | 证出 | `¬ b38_centerTheorem2ExhaustiveLiteral` | `c1=[10,20]`（`down 20->10, up 10->20, down 20->10`），`bridge=[up 10->30]`，`c2` 由 `down 30->20, up 20->25, down 25->18` 得 `dd=18,zd=20,zg=25,gg=30`（`c2.zd = c1.zg = 20`，三分支全假） | `probes/probe_09_b38_literal.lean` `d9d6ea022ef37f9b1f8f3d108e5bb8673a3cdf4d8d9664b840c9c3694cafebf8` | 0 | `[propext]` |
| B-38 | `b38_centerTheorem2ExhaustiveSameLevelDecompLiteral` | 证出 | `¬ b38_centerTheorem2ExhaustiveSameLevelDecompLiteral` | 六段直连 `bridge=[]`，`c1`（`up 10->20, down 20->10, up 10->20`）接 `c2`（`down 20->10, up 10->20, down 20->10`），`c1=c2=[10,20]`（核心重合，三分支全假） | `probes/probe_10_b38_samelevel.lean` `e7cf15a3b20d50bd0245e9cb274440bc2f4adb8ff6a495cb339ce00a8c744dbd` | 0 | `[propext]` |
| B-42 | `b42_penProofCasesPartitionLiteral` | 证出 | `¬ b42_penProofCasesPartitionLiteral` | `d1 = 0, d2 = 1`（`0 > 1` 与 `0 ≥ 1` 均不成立，违反穷尽性） | `probes/probe_11_b42_partition.lean` `021411707e0a4811cc756e21e0024e4d104f2b913a5845398ea2146a0193461c` | 0 | 无公理 |

注：上述探测文件仅供后续证明票估量，未修改仓库任何文件；所有 11 个靶命题在今天主干定义下均非真命题，且均可用极小具体见证或线性代数构造在数秒内完成内核校验。

---

### 第 6 项：问答同行

**判定：不成立（漏计 1 个课行 1 次出现；报告称 16 行 20 次，实为 17 行 21 次）。**

1. **原报告 16 行 20 次核对**：`031:912`（1）、`032:100`（1）、`032:165`（2）、`047:116`（1）、`054:168`（1）、`054:172`（1）、`054:198`（1）、`064:393`（2）、`064:468`（1）、`069:302`（1）、`075:105`（3）、`075:137`（1）、`075:175`（1）、`076:138`（1）、`078:206`（1）、`080:436`（1），合计 20 次，均确属问者与答者同处一个物理行（以 `==` 或 `=` 分隔），在指定引文中均标为二级旁证并摘取答者侧文字。
2. **独立扫描发现的漏计项（第 17 行，第 21 次）**：
   - 课行：`054:213`（位于 `formal_math/formalization.yaml:1294`，B-19，`tier: 2`，`source_tag: "[二级旁证]"`）
   - 正本原行：`缠中说禅2007-05-28 16:04:26 [举报]雪狼2007-05-28 15:54:37博主你好 辛苦了！“当行情当下走到d4点时，根据上面的原则，无非有下面两种可能的分解：....请问博主：当行情当下走到d4点时，该选择g3d4和那段比去判断盘整背驰没有？.....----------对的，这里，无论是哪个，最终的结论都是d4点是背驰点，因此该点的意义就大了。有时候会出现两种情况不一致，也就是后一段的力度刚好是前两段的中间，这时候，可能的情况就是拉回满足那种分解的最低幅度，而不一定到达不满足那种分解的最低幅度。`
   - 交付引文（答者侧）：`有时候会出现两种情况不一致，也就是后一段的力度刚好是前两段的中间，这时候，可能的情况就是拉回满足那种分解的最低幅度，而不一定到达不满足那种分解的最低幅度。`
   - 漏报原因：该行问答分隔符为 `----------` 而非 `==` 或 `=`。其余全部 102 个答疑区课行均已逐一复核，无其他问答同行情况。
3. **两份权威/历史文本原话摘录（只摆原文，不替主控裁）**：
   - **`gh issue view 2316 -R Newchanlun/NewChanlun --comments` 结项评论（2026-11-26，用户裁定）**：
     - 第 1 条：「`1. **结论不改判。** 登记册三轮抽审均为 BLOCK，本票以 BLOCK 定案。登记册主册与总计划手册定性为未过审的过程证据，不得作为权威引用。`」
     - 第 3 条：「`3. **原票面「BLOCK 时不启动任何声明包」换成：** 声明包只能把准入表内的条目当硬证据引用；答疑、课间、解盘区的引文一律标二级旁证，逐条提升走 #2336，在那之前不得升级。已在 #2320 至 #2323 留言。`」
     - 附：`#2316` 评论（日志第 438 行）在复审记录中曾写：「`二审偏严的一处 | 040:34 是一行一问一答，归属无歧义；「合并行禁引」需要机械地区分这类行与多帖合并行。`」
   - **计划手册（分支 `evidence/2310-fm09-register` 提交 `4b75e60e9e` 的 `fm09-register/FM-MASTER-PLAN-v2.md:364`）**：
     - 第 364 行原话（2.3 节「机械门禁十六道」表格第 11 项「出处逐字校验」）：「`| 11 | 出处逐字校验 | 引文按三种括号。逐字子串。不与编者注区间重叠。不在人工登记的非作者区间。归属与正文答疑分界一致。答疑区引文须落在已复核台账内。合并行禁引。语料指纹不等于基线时整门判红 | 每个 PR |`」
     - 上下文与适用层级说明：`FM-MASTER-PLAN-v2.md:364` 写于 `#2316` 结项拆分「一级硬证据 / 二级旁证」之前，当时门禁 11 把正文引文与「答疑区引文须落在已复核台账内」合并作为单一准入硬门，并未区隔一级硬证据与二级旁证；该条「合并行禁引」处于当时面向全量准入引文（含答疑区台账）的门禁 11 规格中。`#2316` 结项后，总计划手册本身被定性为未过审的过程证据（不得作为权威引用），硬证据收窄为正文区 790 条准入表，答疑、课间、解盘区统一降为二级旁证（升级须走 `#2336`）。

---

### 第 7 项：`history_revision` 与 `target_modules`

**判定：成立。**

- **(a) `history_revision` 与 `HISTORY.md` 对拍**：
  - 在 `formal_math/verification/` 与 `scripts/` 全量检索 `history_revision`、`formalization.yaml`、`HISTORY.md`：仅 `formal_math/verification/precheck/precheck.py:31-32,45`（及对应 `selftest.py`、`ci/selftest_ci.py`）将两个文件名列为 `decl` 角色的允许路径，**不存在任何读取或比对 `history_revision` 字段的主干检查脚本**。
  - 独立比对 `origin/main`（`f6012b17cb`）的 `formalization.yaml`（35 条非空 `history_revision`，11 条为 `null`）与 `HISTORY.md`（35 条）：按原始字符比恰有 **16 条不同**（`B-3, B-7, B-10, B-12, B-14, B-16, B-19, B-20, B-23, B-26, B-27, B-30, B-31, B-36, B-37, B-42`），差异全部来自 `HISTORY.md` 中的行内代码反引号 `` ` `` 与加粗标记 `**`；去除反引号与加粗标记后 **35/35 完全一致**。
- **(b) `target_modules`**：
  - 独立统计 `formalization.yaml` 的 `target_modules`：去重后共 35 个 `Chan.*` 名称，其中 22 个存在同名 `.lean` 文件，**13 个没有同名 `.lean` 文件**（`Chan.Audit.Cases`、`Chan.Audit.Ledger`、`Chan.Defs.Axioms`、`Chan.Defs.Base`、`Chan.Defs.Center`、`Chan.Defs.Decomposition`、`Chan.Defs.Divergence`、`Chan.Defs.Glossary`、`Chan.Defs.Level`、`Chan.Defs.Nesting`、`Chan.Defs.Order`、`Chan.Defs.Pen`、`Chan.Defs.Signals`）；另有 **33 组**把 `#2323` 放在该字段。
  - 在 `formal_math/verification/`、`scripts/`、`.github/` 及 `formal_math/` 其余全部文件中检索 `target_modules`：**零命中**（当前主干亦不存在 `formal_math/blueprint/` 目录或任何读取该字段的门禁/蓝图工具）。因此这些不存在同名 `.lean` 的模块名与 `#2323` 占位不会让当前主干任何门禁或工具报错。

---

### 第 8 项：其余数字抽核

**判定：成立。**

1. **46 组两版状态字段逐组比对**（R8 `af2362c01ea618b004fc177a7395c225f821e844` vs `origin/main` `f6012b17cb9b1f208b95c1fd444daa80a5776e47`）：
   - 核对字段：`id`、`disposition`、`delivery_state`、`audit_status`、`target_audit_status`。
   - 输出：`R8 count=46, main count=46`，`Status field diffs across 46 groups: []`（46/46 逐组完全相同）。
2. **`Chan/Audit/Literal/` 四个文件字节比对**（R8 vs `origin/main`）：
   - 命令：`cmp -s` 与 `shasum -a 256`。
   - 输出（全部 `SAME`）：
     - `DynamicsAndAudit.lean`：`131c8e0b7cb45126945e98a72ecde543f00fab5ef630698c73da18331a42d658`
     - `OrderAndCenter.lean`：`c8f0d5758910f3b0b5053e32a766980d40326a769f0f143f76eee048382ea7b7`
     - `PenAndSegment.lean`：`8f2c932f6f925b650144cfecd807e5f4c192de1b11d08508cf7392d537409533`
     - `SignalsAndLevels.lean`：`823d2dccea37269ea18ed8bb9a8cd3ca67382a49463905da3fcd710a280f6758`
3. **门 11 身份检查**：
   - 命令：`python3 -I build/repo/formal_math/verification/gate11/check_admit_identity.py --root /Users/silencehan/Projects/NewChanlun --rev f6012b17cb9b1f208b95c1fd444daa80a5776e47`
   - 输出：`GATE11 身份检查 GREEN：提交 f6012b17cb，准入材料 49 个文件与钉选相同，语料 110 个文件指纹等于基线`
   - 退出码：`0`

---

## 主控写关票结论时不能照抄盘点报告的句子（逐句列出）

1. **`CLOSEOUT.md:3`：「主干：55337a31d0c7a8e8c32a77a78b2c1ce4126cf8df。」**
   - 不可照抄原因：`origin/main` 当前头已前进到 `f6012b17cb9b1f208b95c1fd444daa80a5776e47`（后续 `#2550` 仅改 `.github/workflows/ci.yml`），关票结论应写实核当前头并说明增量范围。
2. **`CLOSEOUT.md:24`：「本次定位到 16 个问者和答者同处物理行的课行，在指定引文中出现 20 次：031:912、032:100、032:165、047:116、054:168、054:172、054:198、064:393、064:468、069:302、075:105、075:137、075:175、076:138、078:206、080:436。」**
   - 不可照抄原因：漏计 `054:213`（`formalization.yaml:1294`，B-19，二级旁证，分隔符 `----------`），实数为 **17 个课行、21 次出现**。
3. **`CLOSEOUT.md:24`：「按原计划逐字执行仍有冲突。#2316 修订和 #2323 首评允许二级旁证、禁止当硬证据；没有就这条禁则找到明文豁免。」**
   - 不可照抄原因：遗漏了 `#2316` 结项条款第 1 条已将总计划手册定性为「未过审的过程证据，不得作为权威引用」的事实；照抄会让人误以为 `FM-MASTER-PLAN-v2.md:364` 仍是有效强制规范。
4. **`CLOSEOUT.md:26`：「evidence/叙述全部引号.txt 枚举这些行上的 160 个引号片段……至少应将 YAML:153 的「字面写作“低点不跌破 ZG”」改为不另加空格的「低点不跌破ZG」；其余转述可去引号并标概括。」**
   - 不可照抄原因：其一，带课行号的叙述行漏报 2 处归属作者的引号转述（`formalization.yaml:2648` B-46「非本 ID 理论 / 经验预测辅助」与 `formalization.yaml:1846` B-30「公理化是纯数学证明前提」；另含嵌套引号实计 161 处）；其二，除 `YAML:153` 外还有 6 处仅差空格或逗号的 (a) 类位置（`YAML:552`、`YAML:968`/`HISTORY:16`、`YAML:1570`、`YAML:2301`、`OrderAndCenter.lean:393`）可直接恢复原话，不应统称「其余转述可去引号」。
5. **`CLOSEOUT.md:52-57`（第 6 节将 B-21 `:1351` 与三处「未裁事项登记（本次不改代码）」小标题归入「容易误判的文字」并仅温和提示）**
   - 不可照抄原因：B-21（`YAML:1351`）称「待后续形式化厘清其具体逻辑蕴含关系（不提前作无据的“互不蕴含”断言）」与 `#2479` 已证结论直接矛盾；B-1/B-11/B-38 的「未裁事项登记（本次不改代码）」小标题下事项均已结项或语义已裁定，且 B-38 项（8）已由 `#2481` 实改文档串。这些属于**确实过时**的缺口，不能照抄成「容易误判的提示文字」。

---

## 未做完或未核实的事项

1. 未运行仓库全套七步 CI 门禁（`precheck`/`fetch`/`auditor`/`headers`/`shape`/`build`/`env`）与 `lake check`（本任务范围限于独立事实核验、11 靶命题否定可行性探测与替换清单草稿，且主干不改）。
2. 未核验盘点报告第 4 节关于 312 个 `#check` 声明解析的逐条日志（该项不在第一部分 8 项核验清单内）；本审阅仅独立编译了 4 个 `Chan/Audit/Literal/*.lean` 与 11 个探测文件（全部退出码 0）及核对了 `target_modules` 对应的 35 个模块名文件存在性。
3. 未核验 `formalization.yaml` 中不含课行号的纯 `title` 行（如 B-12/B-15/B-17/B-28/B-29 等）是否需进一步与正本逐字对齐（第一部分第 3 项限定为「带课行号的叙述行」；该类标题行未纳入本次替换清单，如需统一收紧可另行处理）。
4. 磁盘与镜像说明：为避免将主干只读副本（601 MiB）与临时 `.olean` 同步进镜像分支，同步前已清除 `build/` 目录；本次镜像同步脚本 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh` 会重建 `pre-research/` 并仅枚举 `fm-pre-*` 与 `fm33-pre-*`（不含 `fm-close-2323`），被审报告仍保留在分支历史提交 `1c1be3c95033763bf050b0ba8e4c02034a118c99`。
