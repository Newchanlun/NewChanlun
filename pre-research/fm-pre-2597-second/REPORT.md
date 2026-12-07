# 票 #2597 研究报告：没有本级第一类买卖点时的第二类买卖点在 `formal_math/` 中的表达

## 基本信息

- 对应议题：`Newchanlun/NewChanlun#2597`（承接 `#2296` 封闸审计乙 9、`#2556` 小转大研究与 `#2555` 规则及方向读取器结论）
- 基线提交：`origin/main` `4f151271be6c716cac7cea797d02f02b5a54b4cd`（读源码或原文得出）
- 工具链：`leanprover/lean4:v4.36.0`，严控 `-DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.unusedVariables=true`
- 交付文件清单：
  - `lean/Research2597/Defs.lean`（3 条定理）
  - `lean/Research2597/Structure.lean`（38 条一般性结构定理）
  - `lean/Research2597/CasesAndWitnesses.lean`（15 条判例内核求值与分歧、可达见证定理）
  - `lean/Research2597/AxiomsCheck.lean`（全部 56 条公开定理 `#print axioms` 核验）
  - `logs/compile-{Defs,Structure,CasesAndWitnesses,AxiomsCheck}.log`（逐文件独立编译与公理日志）
- 证据分级标记：本文每条结论均标注「内核已证（完整定理名）」、「读源码或原文得出」或「未核实」。

---

## 一、博文正文检索与四步核验

### 1.1 检索范围与四步核验口径

在博文正本 `docs/chanlun/text/blog/`（共 110 课文件）中全文检索「第二类」「二买」「二卖」「小转大」「小级别转大级别」等关键词，共得正文区命中 97 条、答疑区命中 167 条（读源码或原文得出）。依据 `docs/agents/doctrine-rules.md`，所有引文均执行四步核验：

1. 行号未漂移（以 `docs/chanlun/text/blog/` 正本文件实际行号为准）；
2. 逐字核对原句；
3. 作者归属核验（检查位于该课 `↑正文` 分界线之前，且排除行首「（注：」「（娇注：」「(娇：」类编者注）；
4. 行内注目视剥离（凡句内夹带编者注，在表中明确标出剥离位置，不将编者注混作缠师正文）。

### 1.2 核心引文四步核验表（一级正文与二级旁证）

以下表格均来自博文正本核对（读源码或原文得出）。

| 课行 | 是否正文区（含 `↑正文` 行号与注记核验） | 逐字原文（已目视核查并标明剥离的行内注） | 说的是什么 |
| :--- | :--- | :--- | :--- |
| `013:26` | 正文区（`↑正文` L32；句内含行内注「（注：创新低）」，下引已标出剥离） | 「而对于上一章所说的第二个买点，一旦该缠绕中出现跌破前面男上位的最低位[原行此处含行内编者注，已剥离]，就意味着买入程序出现问题，必须在任何一个反弹中把股票出清」 | 均线期对二买的操作退出保护（台账 B-10 已与定义分离）。 |
| `014:28` | 正文区（`↑正文` L62；无注） | 「第二类买点：女上位第一吻后出现的下跌构成。」 | 均线期二买定义。 |
| `014:34` | 正文区（`↑正文` L62；无注） | 「由于在周线女上位后第一吻的调整不构成明显的下跌走势，因此对于第一类买点的背弛走法就无法出现，这时候就要降低K线级别，从日线图上寻找最佳买点，这里给出一个缠中说禅买点定律：大级别的第二类买点由次一级别相应走势的第一类买点构成」 | 买点定律的最初陈述：大级二买本身由次级一买构成。 |
| `017:60` | 正文区（`↑正文` L98；无注） | 「所以在第一类买点出现后第一次次级别回调制造的低点，是市场中第二有利的位置，为什么？因为上涨和盘整必然要在图形上完成，而上涨和盘整在图形上的要求，是必须包含三个以上的次级别运动，因此后面必须还至少有一个向上的次级别运动，这样的买点是绝对安全的，其安全性由走势的“不患”而保证，这，就是在前面反复强调的第二类买点。买点的情况说了，卖点的情况反之亦然。」 | 走势分类体系下最早的二类点阐述（以本级一类点之后第一次次级别回调为例），并明确买卖镜像对称。 |
| `017:66` | 正文区（`↑正文` L98；无注） | 「“缠中说禅买卖点定律一”：任何级别的第二类买卖点都由次级别相应走势的第一类买点构成。」 | 二类买卖点自身在次级别上表现为次级第一类点（此处原文末句字面写作「第一类买点」，买卖对称见 `017:60`）。 |
| `017:70` | 正文区（`↑正文` L98；无注） | 「“缠中说禅趋势转折定律”：任何级别的上涨转折都是由某级别的第一类卖点构成的；任何的下跌转折都是由某级别的第一类买点构成的。」 | 任何转折必由某级别（不必是本级或直接次级）一类点引发。 |
| `017:72` | 正文区（`↑正文` L98；无注） | 「注意，这某级别不一定是次级别，因为次级别里可以是第二类买卖点，而且还有这种情况，就是不同级别同时出现第一类买卖点，也就是出现不同级别的同步共振，所以这里只说是某级别。」 | 明确转折源级别不必是直接次级别，允许小级别一类点或次级二类点触发转折。 |
| `021:40` | 正文区（`↑正文` L74；无注） | 「换言之，一个上涨趋势确定后，不可能再有第一类与第二类买点，只可能有第三类买点。」 | 上涨趋势确立后不再存在一、二类买点，与阶段约束一致。 |
| `021:44` | 正文区（`↑正文` L74；无注） | 「第二类买点，不必然出现在中枢的上或下，可以在任何位置出现，中枢下出现的，其后的力度就值得怀疑了，出现扩张性中枢的可能性极大，在中枢中出现的，出现中枢扩张与新生的机会对半，在中枢上出现，中枢新生的机会就很大了。」 | 二买与原末枢的相对位置不限（枢下、枢中、枢上皆可）；否定了「必须回拉至末枢」作为全称定义。 |
| `021:48` | 正文区（`↑正文` L74；无注） | 「只有第二类买点与第三类买点是可能产生重合的，这种情况就是：但第一类买点出现后，一个次级别的走势凌厉地直接上破前面下跌的最后一个中枢，然后在其上产生一个次级别的回抽不触及该中枢，这时候，就会出现第二类买点与第三类买点重合的情况，也只有这种情况才会出现两者的重合。」 | 二三类买点重合的精确几何条件：首段反弹突破原末枢且回试不触及该中枢。 |
| `038:36` | 正文区（`↑正文` L44；无注） | 「必然首先出现向上的第一段走势类型，根据其内部结构可以判断其背驰或盘整背驰结束点，先卖出，然后必然有向下的第二段，这里有两种情况：1、不跌破第一段低点，重新买入，2、跌破第一段低点，如果与第一段前的向下段形成盘整背驰，也重新买入，否则继续观望，直到出现新的下跌背驰。」 | 同级别分解机械程式：回试段若跌破前低且不与前向同向段形成盘整背驰，则不买入（继续观望）。 |
| `044:22-24` | 正文区（`↑正文` L66；无注） | 「缠中说禅小背驰-大转折定理：小级别顶背驰引发大级别向下的必要条件是该级别走势的最后一个次级别中枢出现第三类卖点；」 | 小转大在大级构成转折的必要条件（注意第 43 课 L14 与第 44 课 L52、L54 为编者注，不入正文依据）。 |
| `053:28` | 正文区（`↑正文` L36；无注） | 「第一类买卖点，就是该级别的背驰点，这足以应付最大多数的情况，但有一种情况是不可以的，就是前面反复强调的小级别转大级别的情况。为什么？因为当小级别背驰时，并未触及该级别的第一类买卖点，所以就无须操作。对这种情况，就需要第二类买卖点来补充。该买卖点，不是专门针对这小转大情况的，一般说，高点一次级别向下后一次级别向上，如果不创新高或盘整背驰，都构成第二类卖点，而买点的情况反过来就是了。所以，在有第一类买卖点的情况下，第一类买卖点是最佳的，第二类只是一个补充；但在小级别转大级别的情况下，第二类买卖点就是最佳的，因为在这种情况下，没有该级别的第一类买卖点。」 | 本票最核心硬证据：明确小转大下没有本级第一类买卖点，第二类买卖点此时是最佳买/卖点；并给出一般表述「高/低点后一次级别离去再一次级别回试，不创新高/低或盘整背驰」。 |
| `053:30` | 正文区（`↑正文` L36；无注） | 「第二类买卖点，站在中枢形成的角度，其意义就是必然要形成更大级别的中枢，因为后面至少还有一段次级别且必然与前两段有重叠。」 | 二类点的中枢意义（台账 B-10 已记需补重叠前提）。 |
| `054:24` | 正文区（`↑正文` L76；无注） | 「我们就从g0开始，当下地进入图形中。显然，当下走到g1时，由于只有两段，所以不形成任何中枢，当然，如果你是一个分笔操作者，那么g1就构成一个第二类卖点了。」 | 最低可分析级别（无前枢、从起手极值 `g0` 仅走两段）在当下即可构成第二类卖点。 |
| `056:50` | 正文区（`↑正文` L74；无注） | 「第二类卖点除了在小级别转大级别上比第一类卖点优越，在一些特殊的突发情况下，就是最佳的卖点……这时候，第一类卖点已经不可能在实际操作中存在，那么，唯一可以进行操作的，只能是第二或第三类卖点。」 | 突发跳空等无法存在本级一类卖点的情形下，二类卖点仍独立成立。 |
| `056:56` | 正文区（`↑正文` L74；无注） | 「根据第二类卖点的定义，就知道，一旦一个1分钟以下级别的向上过程不能创新高或背驰，都将构成第二类卖点。因此，当图中A段走势出现时，一个构成第二类卖点的走势就当下地形成中。」 | 强调「不能创新高或背驰」与「当下地形成」（在线判定）。 |
| `056:58` | 正文区（`↑正文` L74；无注） | 「就是看A段的内部结构，一旦内部出现背驰而当时位置没创新高或与前面走势产生盘整顶背驰，那么就一定是第二类卖点……因此，这个第二类卖点，可以用理论完全明确地确认，一点含糊的地方都不会有。」 | 明确在线可确认性，并指出判断回试段结束看其内部背驰，且结合「没创新高或与前面走势产生盘整顶背驰」。 |
| `057:40` | 正文区（`↑正文` L48；无注） | 「如果那7当成是第一类买点，那么9就是第二类买点了，这符合次级别上，次级别下，不创新低或盘整背驰的定义，对比一下2点和9点，一卖一买，都是第二类的。」 | 实盘图解中以单枢盘整背驰低点 7 类比一买，并以「次级别上、次级别下、不创新低或盘整背驰」确认 9 为二买，且可当下分析。 |
| `059:30` | 正文区（`↑正文` L50；无注） | 「在趋势中用背驰来确认，其他情况用盘整背驰来确认，如果有突发性事件，就要看第二类的买卖点，其道理是一样的，只是所用到的级别特别小而已。」 | 突发性无本级背驰时以第二类买卖点确认转折，且可下探极小级别。 |
| `060:50` | 正文区（`↑正文` L60；无注） | 「如果把55当成第一类买点（严格来说，盘整背驰无所谓第一类买点，只是这样来类比），57就是一个第二类买点。」 | 明确盘整背驰点严格不算第一类买点，但之后仍可产生第二类买点。 |
| `061:44-46` | 正文区（`↑正文` L56；无注） | 「也就是说，74点既是一个第二类卖点，又是一个第三类卖点，以前的课程已经说过，一旦出现二、三类买卖点同时出现的情况，往往后面的力度值得关注。」 | 实盘图解中二三卖重合的例证。 |
| `072:42` | 正文区（`↑正文` L78；无注） | 「其实，光用形态学，就足以形成一套有效的操作体系。只是在形态学中，由于没有背驰的概念，所以第一买卖点是抓不住了，但第二买卖点是肯定没问题的。单纯用形态学去操作，就是任何对最后一个中枢的回拉后第一个与回拉反向的不创新高或新低的中枢同级别离开，就是买卖段。」 | 纯形态学无背驰概念，抓不到一类点但二类点一定成立；给出了基于最后一个中枢回拉加首次反向不创新高/新低的纯形态操作刻画。 |
| `072:44` | 正文区（`↑正文` L78；句尾含行内编者注「（不知在何方解读：...）」，已剥离） | 「那么，其后的卖点就是，万一回拉4335点之下，任何第一次向4335点上的与回拉级别相同的不创新高的反抽都是卖点。」 | `072:42` 的实例说明，反抽与回拉同级别且不创新高即为卖点。 |
| `086:80` | 正文区（`↑正文` L84；无注） | 「实际操作中，你可以完全不管第二类买点形成中的背驰问题，反正第一类买点次级别上去后，次级别回跌，只要不破第一类买点的位置，就介入。」 | 明确将「只要不破一买位置、不管背驰」定性为稳妥操作办法，而非唯一理论定义。 |
| `101:22` | 正文区（`↑正文` L68；无注） | 「其实，所谓第二类买点，就是第一类买点的次级别回抽结束后再次探底或回试的那个次级别走势的结束点。这个定义在前面说得很清楚。」 | 有本级一买情形下的版本四纯位置刻画（现行 `secondStrength?` 所采口径）。 |
| `101:28` | 正文区（`↑正文` L68；无注） | 「第二类买点刚好构成原来下跌的最后一个中枢开始的震荡走势的第三类买点，也就是第二、三类买点合一了，这是最强的走势」 | 最强档（`SecondStrength.strongest`）定义。 |
| `101:32` | 正文区（`↑正文` L68；句内含行内注「（娇：扩张ABC 或者顺势ABC）」，已剥离） | 「第二类买点跌破第一类买点，也就是第二类买点比第一类买点低，这是完全可以的，这里一般都构成盘整背驰，后面对应这从顺势平台到扩张平台等不同的走势[原行此处含行内编者注，已剥离]，这在后面的课程里会说到。」 | 最弱档（`SecondStrength.weak`）：允许二买跌破一买；注意原文说「这里一般都构成盘整背驰」，而非强制绝对无例外，亦未否认无背驰时需区分。 |
| `101:38` | 正文区（`↑正文` L68；无注） | 「也就是前面两者之间的走势。这种情况下，第一、二、三买点，是依次向上，一个比一个高。」 | 中间档（`SecondStrength.intermediate`）。 |
| `101:40` | 正文区（`↑正文` L68；无注） | 「那第二类与第三类买点之间的震荡买点，一般就不给特别的名称了，当然，也可以看成是第二类买点，这样，并没有多大的影响。」 | 二三类买点之间的过渡震荡买点在口语上可宽称，但下一行随即给出阶段硬界。 |
| `101:42` | 正文区（`↑正文` L68；无注） | 「注意，只有在这回升的中阴状态下才有第一、二类买点，中阴状态结束后，所有的中枢震荡只存在第三类买卖点以及中枢震荡的买卖点，就不存在第一、二类买卖点了。」 | 硬性阶段边界：中阴状态结束后，不再存在第一、二类买卖点，只存在三类点与中枢震荡买卖点。 |
| `052:516` | 答疑区（`↑正文` L26；二级旁证） | 「第二类买点的定义很明确，就是例如一个30分钟的第一类买点，一个5分钟次级别上去后，一个5分钟回试不破低点，那就是第二类买点」 | 早期答疑中的不破低点版本（二级旁证，不可压过正文 `053:28`/`101:32`）。 |
| `054:168` | 答疑区（`↑正文` L76；二级旁证） | 「如高点一次级别向下后一次级别向上，创新高但形成盘整背驰了，这时就应该是一个高于第一卖点的第二卖点吧。==当然有可能，虽然很少见。」 | 印证二卖可高于前高且伴随盘整背驰（二级旁证）。 |

此外核查并排除的常见编者注（不作为缠师正文依据，读源码或原文得出）：`043:14`（行首「（注：」）、`044:52` 与 `044:54`（行首「(娇：」「(娇注：」）、`101:34`（行首「（娇注：」）。

### 1.3 原文明说了什么 vs 原文未说清什么

以下归纳均由上述四步核验正文得出（读源码或原文得出）：

**原文明说了什么：**

1. **没有本级一类点时，本级二类点依然存在且常常是最佳买卖点**：小级别转大级别（`053:28`）、突发跳空缺口导致无法在转折点操作（`056:50`、`059:30`）、纯形态学无背驰概念（`072:42`）、盘整背驰低点而非严格趋势一买之后（`057:40`、`060:50`）、以及最低分析级别起手无前枢时（`054:24`），均存在第二类买卖点。
2. **结构骨架**：在一个转折高/低点之后，经历一次反向的次级别离开段（反弹/回抽）与一次同向的次级别回试段，回试段结束点（其内部自身对应次级一类点，`014:34`、`017:66`）构成第二类买卖点（`053:28`、`056:56-58`、`101:22`）。
3. **无本级一类点时的回试判据（`053:28`、`056:56-58`、`057:40`）**：不创新高/新低，或者创新高/新低但与前段构成盘整背驰。
4. **纯形态学充分条件（`072:42`）**：不引入任何背驰概念时，对最后一个中枢回拉后的首次反向且不创新高/新低的离开仍能抓住第二类买卖段。
5. **在线当下可确认（`054:24`、`056:56-58`、`057:40`）**：第二类买卖点在回试段结束当下即可确认，不依赖转折之后等待未来整个大级别新趋势或大中枢走完再事后倒推。
6. **阶段硬界（`021:40`、`101:42`）**：一、二类买卖点只存在于转折后的中阴状态；中阴结束进入新中枢震荡后，只存在第三类买卖点与中枢震荡买卖点，不再存在一、二类买卖点。
7. **位置与重合（`021:44`、`021:48`、`061:44-46`、`101:28-38`）**：二买相对原末枢可在枢下、枢中、枢上任意位置；仅当反弹突破原末枢且回试不触及原末枢时与原末枢第三类买点重合（最强档）。
8. **买卖镜像对称（`017:60`、`053:28`）**：买点与卖点严格反序对称。

**原文未说清什么（不能替原文擅自裁断）：**

1. **没有本级一类点时，那个「高点/低点」锚点本身的唯一充要条件**：正文分别提到小级别背驰点（`053:28`、`017:70-72`）、突发缺口或单枢盘整背驰点（`056:50`、`057:40`、`060:50`）、对末枢的回拉起点（`072:42`）与起手局域极值点（`054:24`），但从未给出统一的单一充要公式。
2. **无本级一类点且回试跌破前低、同时又不构成盘整背驰时，是否仍算第二类买点**：`053:28`、`056:56-58`、`057:40` 写「不创新低或盘整背驰」，`038:36` 同级别分解程式明确不买而观望；而 `101:22`、`101:32` 在有本级一买前提下将跌破一买称作「一般都构成盘整背驰」而非强制全称条件，主干 `secondStrength?` 采取版本四纯位置放行。无本级一类点时是否延续版本四纯位置放行（对应 `C6`）还是严格执行 `053:28` 析取门（对应 `C5a`），原文没有统一收口。
3. **`072:42`「中枢同级别离开」的级别读法**：字面存在「与回拉段同级（次级别）」还是「与中枢同级（本级别）」的歧义（`072:44` 的括号解读为编者注，不能作正文依据）。
4. **不存在前置同级中枢时的强弱分级归属（如 `054:24` 深度 0 起手两段）**：`101:28-38` 三分法依赖原末枢核沿判断是否达到 `strongest`，无原末枢时应归为「仅能分 `intermediate` / `weak`」还是「无先导枢即不算」，原文未明说。
5. **正深度下反弹段、回试段与前段的方向读取口径**：主干 `secondStrength?` 读 `rebound.dir` 与 `test.dir`（起笔方向 `Seg.dir`），而 `#2555` 已裁定正深度多段块上起笔方向、收笔方向与净价格方向的选型属原文未定。

---

## 二、候选方案清单与参数化设计

为覆盖「保留现行作子情形」「按锚点逐一展开独立入口」「参数化入口族」三类空间，研究在 `lean/Research2597/Defs.lean` 中将二类点拆为四个正交轴：

1. **锚点策略（`CoreAnchorPolicy` / `FullAnchorPolicy`）**：
   - `sameLevelFirst`：要求 `firstPoint d judge side (cut - 2) = true`（即现行主干）。
   - `smallToBigRetro`：调用主干 `Chan.Defs.Dynamics.SmallDivTriggersBigTurn`（事后大级转折谓词）。
   - `turnNoDivRetro`：调用主干 `Chan.Defs.Dynamics.TurnWithoutSameLevelDiv`（事后无本级背驰转折谓词）。
   - `subLevelFirst`：显式给定次级分解 `SubFirstCtx` 且满足 `d.depth > 0 ∧ ctx.dSub.depth + 1 = d.depth ∧ firstPoint ctx.dSub ctx.subJudge side ctx.subCut = true`（以及同时间界限对齐）。
   - `subLevelDivOnline`：在 `d.depth > 0` 且 `ctx.small < d.depth` 下，调用主干在线小级背驰 `DivOccursAt ctx.rule ctx.analyse ctx.small ctx.subSince (ctx.h.take (turn + 1)) side.flip ctx.subSpec ctx.mode`（兼容小级单枢盘整背驰与双枢趋势背驰，仅看 `turn` 及之前前缀）。
   - `completedTurnNoDiv`：本级存在结束于 `cut - 2` 的反向趋势完成块且末段收笔同向、末价出核（即 `firstPoint` 去掉本级背驰 `judge` 门）。
   - `morphPullback`：`072:42` 形态学锚点，要求存在原末枢 `z = d.recent 0 (cut - 2)` 且反弹段 `rebound` 回拉触及或进入 `z.core`（或与前段相对核沿形成回拉）。
   - `localTurnExtreme`：最弱局域转折极值锚点，仅要求 `d.origin = cut - 2` 且前段 `cut - 3` 方向为 `side.flip`（与反弹 `side`、回试 `side.flip` 构成局部极值拐点）。
2. **回试条件策略（`RetestPolicy`）**：
   - `positionOnly`：版本四纯位置，允许跌破锚点极值（`101:22`、`101:32`）。
   - `noNewExtremeOrConsolDiv`：不创新极值，或创新极值但与前段构成盘整背驰（`053:28`、`056:56-58`、`057:40`、`038:36`）。
   - `noNewExtremeOnly`：严格不创新极值（`072:42`、`086:80`）。
3. **阶段门策略（`PhasePolicy`）**：
   - `requireTransition`：要求 `phaseAt d cut = some .transition`（`101:42`）。
   - `noPhaseGate`：不设阶段门（用于检验放宽阶段门后的反例）。
4. **先导中枢策略（`CenterPolicy`）**：
   - `requirePriorCenter`：要求 `d.recent 0 (cut - 2) = some z`（现行主干）。
   - `optionalPriorCenter`：有原末枢时可判 `strongest`，无原末枢时仍可按回试端价与锚点端价判 `intermediate` / `weak`（兼容 `054:24` 深度 0 起手两段）。

完整候选清单如下（均已在 `Defs.lean` 给出精确定义，读源码或原文得出）：

| 编号 | Lean 配置名 | 锚点策略 | 回试策略 | 阶段门 | 先导中枢 | 对应语义与来源 |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `C0` | `cfgC0`（与主干 `secondStrength?` 逐点相等，内核已证 `Research2597.c0_eq_main`） | `sameLevelFirst` | `positionOnly` | `requireTransition` | `requirePriorCenter` | 现行主干版本四（区分「作为有本级一类点的子情形」与「作为全称二类定义」两种主张）。 |
| `C1a` | `cfgC1a` | `smallToBigRetro` | `noNewExtremeOrConsolDiv` | `requireTransition` | `requirePriorCenter` | 复用主干 `SmallDivTriggersBigTurn` 作为锚点。 |
| `C1b` | `cfgC1b` | `turnNoDivRetro` | `noNewExtremeOrConsolDiv` | `requireTransition` | `requirePriorCenter` | 复用主干 `TurnWithoutSameLevelDiv` 作为锚点。 |
| `C2a` | `cfgC2a` | `subLevelFirst` | `noNewExtremeOrConsolDiv` | `requireTransition` | `requirePriorCenter` | 显式次级一类点锚点 + `053:28` 回试门。 |
| `C2aPos` | `cfgC2aPos` | `subLevelFirst` | `positionOnly` | `requireTransition` | `requirePriorCenter` | 显式次级一类点锚点 + `101:22` 纯位置。 |
| `C2b` | `cfgC2b` | `subLevelDivOnline` | `noNewExtremeOrConsolDiv` | `requireTransition` | `requirePriorCenter` | 在线小级背驰 `DivOccursAt`（含单枢盘整背驰与更小级别）+ `053:28` 回试门。 |
| `C3` | `cfgC3` | `completedTurnNoDiv` | `noNewExtremeOrConsolDiv` | `requireTransition` | `requirePriorCenter` | 本级已完成反向趋势块（不要求本级背驰）+ `053:28` 回试门。 |
| `C4a` | `cfgC4a` | `morphPullback` | `noNewExtremeOnly` | `requireTransition` | `requirePriorCenter` | `072:42` 纯形态学回拉末枢 + 不创新极值 + 中阴门。 |
| `C4b` | `cfgC4b` | `morphPullback` | `noNewExtremeOnly` | `noPhaseGate` | `requirePriorCenter` | `072:42` 纯形态学但去掉中阴门。 |
| `C5a` | `cfgC5a` | `localTurnExtreme` | `noNewExtremeOrConsolDiv` | `requireTransition` | `optionalPriorCenter` | 局域转折极值 + `053:28` 不创新极值或盘整背驰 + 中阴门 + 可选先导枢。 |
| `C5b` | `cfgC5b` | `localTurnExtreme` | `noNewExtremeOrConsolDiv` | `noPhaseGate` | `optionalPriorCenter` | `C5a` 去掉中阴门。 |
| `C6` | `cfgC6` | `localTurnExtreme` | `positionOnly` | `requireTransition` | `optionalPriorCenter` | 局域转折极值 + `101:22` 纯位置 + 中阴门 + 可选先导枢。 |
| `C7` | `secondStrengthCore` / `secondStrengthWith` / `secondStrengthCombined` | 四轴参数化族 / 组合入口 | 参数化 | 参数化 | 参数化 | 统一承载全部策略组合，不替原文拍板；`secondStrengthCombined` 先试主干 `secondStrength?`，为 `none` 时才进入指定的无本级一类补入口。 |

说明：`Research2597.secondStrengthCore` 保持宇宙多态 `{P : Type u}`（仅用 `match` 而不用落入 `Type 0` 的 `Option` `do` 语法），与 `Research2597.secondStrengthWith` 在纯序配置上的恒等关系已由内核证得（内核已证 `Research2597.secondStrengthWith_core_eq`）。

---

## 三、原文判例数字化与 Lean 内核求值对照

> **构造数字声明**：`lean/Research2597/CasesAndWitnesses.lean` 中全部判例采用的具体有理数价格序列、线段区间与 `ForceRecipe` 参数（`recipe2597`）均为**保序构造选择**，仅用于保持原文所陈述的相对高低、中枢区间包含与离开、以及盘整背驰或无背驰的力度大小关系，**不是对原文实盘行情图的复算或数值还原**。全部判例求值结果均由 Lean 内核 `decide +kernel` 逐项验证，无 `native_decide`。

### 3.1 八组判例概况

| 判例 | 对应正文 | 构造情形与关键序关系（保序构造，非实盘复算） | 原文陈述结果 | 内核定理名 |
| :--- | :--- | :--- | :--- | :--- |
| **T1a** | `053:28`、`056:56-58` | 深度 1 下跌完成两枢趋势但本级无背驰（`firstPoint = false`）；深度 0 存在真实两枢下跌底背驰一买；转折后反弹回拉原末枢核内，回试不破低点（枢内中档）。同时测试当场前缀 `tail = []` 与补足未来大级完成块 `tailT1a` 两种后缀。 | 当下（`tail = []`）即应构成第二类买点（且无本级一买）；未来后缀不得翻盘原本当下判断。 | `Research2597.eval_T1a_053_smallToBig_and_c1_flip` |
| **T1b** | `021:44` | 同一小转大骨架，反弹未触及原末枢下沿、回试不破低点且位于原末枢核下。 | 原文 `021:44` 明确「中枢下出现的」仍构成第二类买点（仅力度较弱）。 | `Research2597.eval_T1b_below_center` |
| **T2** | `053:28`、`056:58`、`057:40`、`101:32` | 同一小转大骨架，回试段跌破转折低点，但与前段比较真实盘整背驰成立（`realConsolRetestJudge = true`）。 | 明确构成第二类买点（最弱档 `weak`）。 | `Research2597.eval_T2_break_with_consolDiv` |
| **T3** | `072:42` | 深度 1 单枢上涨结构，无任何本级或次级背驰（`emptyAnalyse`、`alwaysFalseJudge`、`alwaysFalseConsol`），回拉原末枢后首次反向离开不创新高。 | 原文 `072:42` 明确纯形态学无背驰时二类卖点仍成立。 | `Research2597.eval_T3_072_pure_morphology` |
| **T4** | `101:42`、`021:40` | 中阴已结束，围绕中枢处于震荡阶段（`phaseAt = some .oscillation` 且 `oscillationPoint = true`）。 | 原文 `101:42` 明确中阴结束后不存在第一、二类买卖点，仅存三类点与震荡点。 | `Research2597.eval_T4_101_oscillation_eliminates_noPhase` |
| **T5** | `053:28`、`038:36` vs `101:22, 32` | 同一小转大骨架，回试段跌破转折低点，且真实盘整背驰不成立（`realConsolRetestJudge = false`）。 | **原文未统一**：按 `053:28`/`038:36` 不构成买点；按 `101:22` 纯位置放行为 `weak`。用作并列分歧用例而非淘汰依据。 | `Research2597.eval_T5_break_without_consolDiv_split` |
| **T6** | `021:48`、`061:44-46`、`101:28` | 小转大后反弹直接上破原末枢、回试全段严格留在原末枢核上沿之上。同一段表设两个观察视角：新中阴视角 `dT6New`（`origin = 8`）与原末枢视角 `dT6OldWithExt`（`origin = 0`）。 | 应构成最强档（`strongest`）二买，并与原末枢视角的第三类买点重合。 | `Research2597.eval_T6_strongest_and_third_relation` |
| **T7** | `054:24` | 深度 0、无任何前置中枢（`centers = []`），从高点起手经下降段与不创新高回抽段共 3 段（`cut = 3`）。 | 原文 `054:24` 明确对最低级（分笔）操作者，当下 `g1` 构成第二类卖点。 | `Research2597.eval_T7_054_depth0_no_prior_center` |

### 3.2 各候选在全部判例上的内核求值矩阵

表中全部格点均为**内核已证**（定理见上表 3.1；`I` = `some .intermediate`，`W` = `some .weak`，`S` = `some .strongest`，`-` = `none`）。

| 候选 | T1a (当下 `tail=[]`) | T1a (事后 `+tailT1a`) | T1b (枢下) | T2 (破低+盘背) | T3 (072纯形态) | T4 (101震荡) | T5 (破低无盘背) | T6 (新视角/原视角) | T7 (054深0无枢) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `C0` (`secondStrength?`) | `-` | `-` | `-` | `-` | `-` | `-` | `-` | `-` / `-` | `-` |
| `C1a` (`smallToBigRetro`) | **`-`** | **`I`** (翻盘) | 未单测 | 未单测 | `-` | 未单测 | 未单测 | 未单测 | 未单测 |
| `C1b` (`turnNoDivRetro`) | **`-`** | **`I`** (翻盘) | 未单测 | 未单测 | `-` | 未单测 | 未单测 | 未单测 | 未单测 |
| `C2a` (`subFirst+053`) | `I` | `I` | `I` | `W` | `-` | `-` | `-` | `S` / `-` | `-` |
| `C2aPos` (`subFirst+101`) | `I` | `I` | `I` | `W` | `-` | `-` | `W` | 未单测 | `-` |
| `C2b` (`subDivOnline+053`) | `I` | `I` | `I` | `W` | `-` | `-` | `-` | `S` / `-` | `-` |
| `C3` (`completedTurnNoDiv`) | `I` | `I` | `I` | `W` | `-` | `-` | `-` | `S` / `-` | `-` |
| `C4a` (`morphPullback+不破`) | `I` | `I` | **`-`** | **`-`** | `I` | `-` | `-` | `S` / `-` | `-` |
| `C4b` (`morphPullback`无阶段门) | 未单测 | 未单测 | 未单测 | 未单测 | `I` | **`I` (违规)** | 未单测 | 未单测 / **`S` (重合三买)** | 未单测 |
| `C5a` (`localTurn+053`) | `I` | `I` | `I` | `W` | `I` | `-` | `-` | `S` / `-` | `I` |
| `C5b` (`localTurn`无阶段门) | 未单测 | 未单测 | 未单测 | 未单测 | `I` | **`I` (违规)** | 未单测 | 未单测 / **`S` (重合三买)** | 未单测 |
| `C6` (`localTurn+101`) | `I` | `I` | `I` | `W` | `I` | `-` | `W` | `S` / `-` | `I` |

注：`C1a`、`C1b` 在 T1a 当下（`tail = []`）直接为 `none` 且附加未来块后翻转为 `some .intermediate`，不仅由 T1a 实例证明（内核已证 `Research2597.eval_T1a_053_smallToBig_and_c1_flip`），还由一般定理证明只要转折后未完成大级块便恒为空（内核已证 `Research2597.c1a_empty_tail_at_turn_none`、`Research2597.c1a_c1b_no_post_turn_block_none`），故无需重复枚举 T1b/T2/T5/T6/T7。T6 中 `C2aPos` 在新视角 `dT6New` 上因回试不破极值与 `C2a` 同值，未额外放入 T6 合取项（已列入未核实事项注记）。

---

## 四、结构性质逐候选核验

以下五组性质均在 `lean/Research2597/Structure.lean` 与 `CasesAndWitnesses.lean` 中完成形式化证明。

### 4.1 买卖镜像等变

- **纯序核心族 `secondStrengthCore`（含 `C0`、`C2a`、`C2aPos`、`C3`、`C4a`、`C4b`、`C5a`、`C5b`、`C6`）**：在将分解价格映射到 `OrderDual P` 且满足对偶关系 `IsDualDecomp d d'`，以及传入的 `StrengthJudge`、`RetestConsolJudge`、`SubFirstCtx` 对偶等变的前提下，任意配置 `cfg` 严格满足 `secondStrengthCore cfg d' jD cD subD side.flip cut = secondStrengthCore cfg d jP cP subP side cut`（内核已证 `Research2597.secondStrengthCore_mirror`，各锚点子引理见 `Research2597.firstPoint_mirror`、`Research2597.completedTurnNoDiv_mirror`、`Research2597.subFirstAnchor_mirror`、`Research2597.morphPullbackAnchor_mirror`、`Research2597.localTurnAnchor_mirror`）。
- **主干 `secondStrength?`**：作为 `C0` 的推论，在 `OrderDual P` 下严格买卖镜像等变（内核已证 `Research2597.secondStrength_main_mirror`）。
- **含动力学上下文的完整族 `secondStrengthWith`（含 `C1a`、`C1b`、`C2b`）**：在 `ℚ` 取反价格镜像下，当方向、阶段、端价取反、先导枢核沿取反、盘整回试判定及锚点本身镜像等变时，外层 `secondStrengthWith` 保持严格镜像等变（内核已证 `Research2597.secondStrengthWith_mirror_of_anchor`）。**需严格限定**：该定理将动力学锚点 `evalFullAnchor` 本身（即 `DivAnalysis` / `ForceRecipe` 在价格取反下的对称性）列为显式前提 `hanchor`，因为主干 `DivAnalysis` 是外部抽象回调（与 `#2296` 审计丙 2 第 1 项现状一致，不越权宣称对任意用户回调自动镜像）。

### 4.2 在线性（只依赖当下及之前前缀）与事后非因果性

- **主干力度与盘整回试判定的前缀因果性**：`divJudge` 在切点 `j` 只依赖历史 `h` 截至 `cSeg.source.last + 1` 的前缀（内核已证 `Research2597.divJudge_prefix_causal`）；真实盘整回试判定 `realConsolRetestJudge` 在回试段 `testIdx` 只依赖历史截至 `testSeg.source.last + 1` 的前缀（内核已证 `Research2597.realConsolRetestJudge_causal`）。
- **纯序核心族全部候选（`C0`、`C2a`、`C2aPos`、`C3`、`C4a`、`C4b`、`C5a`、`C5b`、`C6`）**：接入主干 `divJudge` 与 `realConsolRetestJudge` 后，结果严格由截至 `prevSeg.source.last + 1` 与 `testSeg.source.last + 1` 的前缀决定，对任何未来后缀与 `dyn` 上下文不敏感（内核已证 `Research2597.secondStrengthWith_core_causal`，对 `subLevelFirst` 附带次级锚点前缀不变前提 `hsubEq`）。
- **在线小级背驰入口 `C2b`**：无论 `h` 之后的未来价格如何变化，也不论 `ctx.tail` 取何值，结果严格只依赖 `h` 截至 `prevSeg.source.last + 1` 与 `testSeg.source.last + 1` 的前缀（内核已证 `Research2597.c2b_prefix_causal`）。
- **事后转折入口 `C1a`、`C1b` 的结构性非因果（事后描述而非在线判定）**：
  1. 主干 `SmallDivTriggersBigTurn` 与 `TurnWithoutSameLevelDiv` 均以 `oldTrend?` 找回转折后在大级形成已完成块的转折（内核已证 `Research2597.smallDivTriggersBigTurn_false_of_oldTrend_none`、`Research2597.turnWithoutSameLevelDiv_false_of_oldTrend_none`）。
  2. 因此，在转折点刚完成而未来后缀为空时 `C1a` 必为 `none`（内核已证 `Research2597.c1a_empty_tail_at_turn_none`）；更一般地，只要截至当前 `ctx.h ++ ctx.tail` 在大级尚无覆盖转折后的已完成块（`oldTrend? = none`），`C1a` 与 `C1b` 在二类点切点 `cut` 双双恒为 `none`（内核已证 `Research2597.c1a_c1b_no_post_turn_block_none`）。
  3. 配合 T1a 见证：同一分解 `dT1a` 在当下 `tail = []` 时 `C1a = C1b = none`，而在附加未来大级完成块 `tailT1a` 后二者同时翻转为 `some .intermediate`（内核已证 `Research2597.eval_T1a_053_smallToBig_and_c1_flip`）。这证明 `C1a`、`C1b` 是事后历史描述，不能作为当下在线二类点入口。

### 4.3 与现行 `secondStrength?` 在 `firstPoint = true` 下的一致域

当 `firstPoint d judge side (cut - 2) = true` 时，主干前置结构自动推出无背驰完成趋势锚点成立、局域极值锚点成立、且先导中枢存在（内核已证 `Research2597.firstPoint_implies_completedTurnNoDiv`、`Research2597.firstPoint_implies_localTurnAnchor`、`Research2597.firstPoint_implies_recent_some`）。由此得到各候选与现行 `secondStrength?` 的精确一致域定理（全部均为充分条件）：

| 候选 | 在 `firstPoint d judge side (cut - 2) = true` 时的精确一致条件 | 内核定理名 |
| :--- | :--- | :--- |
| `C0` | 全域无条件逐点相等（与 `firstPoint` 真假无关） | `Research2597.c0_eq_main` |
| `C6` | **仅需 `firstPoint = true`，无任何附加条件**，与 `secondStrength?` 逐点相等 | `Research2597.c6_eq_main_of_firstPoint` |
| `C5a` | `firstPoint = true` 且回试满足 `053:28` 析取门（不创新极值或盘整背驰） | `Research2597.c5a_eq_main_of_firstPoint_and_retest` |
| `C3` | `firstPoint = true` 且回试满足 `053:28` 析取门 | `Research2597.c3_eq_main_of_firstPoint_and_retest` |
| `C4a` | `firstPoint = true` 且满足回拉末枢 `morphPullbackAnchor = true` 且不创新极值 | `Research2597.c4a_eq_main_of_firstPoint_and_pullback` |
| `C2aPos` | `firstPoint = true` 且次级一类点锚点 `subFirstAnchor = true` | `Research2597.c2aPos_eq_main_of_firstPoint_and_subFirst` |
| `secondStrengthCombined altCfg` | 当现行 `secondStrength? = some s` 时无条件保持 `some s`（覆盖任意 `altCfg`） | `Research2597.secondStrengthCombined_eq_main_of_some` |

注：当 `firstPoint = true` 但回试跌破一类点且不构成盘整背驰时，现行 `secondStrength?` 与 `C6` 返回 `some .weak`，而带 `053:28` 回试门的 `C5a`、`C3`、`C2a`、`C2b` 返回 `none`（见 T5 与 3 段最短见证 `Research2597.wit_shortest_3seg_c5a_vs_c6`）。若落地要求「凡现行 `secondStrength?` 有值则绝对不改值」，可选 `C6` 或组合入口 `secondStrengthCombined`。

### 4.4 与 `thirdPoint`、`oscillationPoint` 的互斥与重合，及深度 0 行为

- **同一分解 `d` 上（固定 `d.origin`）的严格互斥**：凡启用 `PhasePolicy.requireTransition` 的候选（`C0`、`C1a`、`C1b`、`C2a`、`C2aPos`、`C2b`、`C3`、`C4a`、`C5a`、`C6`），只要在切点 `cut` 返回非空，必有 `phaseAt d cut = some .transition`（内核已证 `Research2597.secondPointCore_requireTransition_phase`、`Research2597.secondPointWith_requireTransition_phase`）；而 `thirdPoint` 要求 `.departure`、`oscillationPoint` 要求 `.oscillation`，因此在同一 `d` 上对任意方向 `s'` 必有 `thirdPoint d s' cut = false` 且 `oscillationPoint d s' cut = false`（内核已证 `Research2597.secondPointCore_requireTransition_disjoint_thirdPoint`、`Research2597.secondPointCore_requireTransition_disjoint_oscillationPoint`、`Research2597.secondPointWith_requireTransition_disjoint_third_and_osc`）。
- **跨观察起点的「二三合一」重合（忠实再现 `021:48`、`061:44-46`、`101:28`）**：在判例 T6 中，同一段表 `dT6Steps` 上，以转折点作起点的中阴视图 `dT6New`（`origin = 8`）上 `C2a`、`C2b`、`C3`、`C4a`、`C5a`、`C6` 全为 `some .strongest` 且 `thirdPoint dT6New .up 10 = false`；而以原末枢所在走势起点作观察起点的 `dT6OldWithExt`（`origin = 0`）上 `thirdPoint dT6OldWithExt .up 10 = true`（内核已证 `Research2597.eval_T6_strongest_and_third_relation`）。这解释了为什么 `formal_math/` 中「同一 `d` 上阶段互斥」与原文「二三合一」并不矛盾：两者对应同一走势段表上的两个不同 `origin` 视图。
- **去掉中阴门的反例**：无阶段门的 `C4b`、`C5b` 在同一 `dT6OldWithExt` 上与 `thirdPoint` 直接重合为 `some .strongest`（内核已证 `Research2597.eval_T6_strongest_and_third_relation`），同时在 `dT4`（中阴已结束、`phaseAt = some .oscillation`、`oscillationPoint = true`）上仍误报 `some .intermediate`，与 `101:42` 硬界直接冲突（内核已证 `Research2597.eval_T4_101_oscillation_eliminates_noPhase`）。
- **深度 0 行为**：依赖更小级别的 `C2a`、`C2aPos`、`C2b` 在 `d.depth = 0` 上恒返回 `none`（内核已证 `Research2597.c2_depth0_none`）；而 `C5a`、`C6` 在 T7（深度 0 无前枢 3 段）上返回 `some .intermediate`（内核已证 `Research2597.eval_T7_054_depth0_no_prior_center`）。

### 4.5 在 `#2555` 四条一类点恒假规则上的可达与不可达

`#2555` 已在主干 `Chan.Proofs.DirectionReadersReachability` 证明四条受锁规则上本级一类点恒假：`sameLevelRule 0 sub`（深度 1）、`sameLevelSearchLeadRule 0 sub`（深度 1）、`sameLevelSearchLeadRule 1 sub`（深度 1）与 `noCapRule`（任意深度，`P : Type`）。本研究进一步核清了全部二类点候选在这四条规则上的可达性：

| 候选 | `sameLevelRule 0 sub` (d=1) | `sameLevelSearchLeadRule 0 sub` (d=1) | `sameLevelSearchLeadRule 1 sub` (d=1) | `noCapRule` (任意 d) | 证据 |
| :--- | :---: | :---: | :---: | :---: | :--- |
| `C0` (`secondStrength?`) | 恒 `none` | 恒 `none` | 恒 `none` | 恒 `none` | 内核已证 `sameLevel0_d1_c0_c3_c1_none`、`sameLevelSearchLead0_d1_c0_c3_c1_none`、`sameLevelSearchLead1_d1_c0_c3_c1_none`、`noCap_c0_c3_c1_none` |
| `C3`、`C1a`、`C1b` | 恒 `none` | 恒 `none` | 恒 `none` | 恒 `none` | 同上四条定理（经引理 `completedTurnNoDiv_implies_firstPointWith_true` 与 `noCap_no_trend` 归约到 `#2555`） |
| `C2a`、`C2aPos`（同规则 `ctx.dSub.rule = d.rule`） | 恒 `none` | 恒 `none` | **可达**（层 0 委托 `sub` 可出双枢一类点） | 恒 `none` | 三条恒 `none`：内核已证 `sameRule_c2a_none_on_three_rules`；`sameLevelSearchLeadRule 1 ruleS` 可达：内核已证 `wit_reach_sameLevelSearchLead1_c2a_sameRule` |
| `C2b`（经层 0 单枢盘整背驰） | **可达** | **可达** | **可达** | **可达** | 内核已证 `wit_reach_four_rules_c2b_c4a_c5a_c6`（四条规则均构造出合法持证分解与 `DivFrame` 达 `some .intermediate`） |
| `C4a`、`C5a`、`C6` | **可达** | **可达** | **可达** | **可达** | 内核已证 `wit_reach_four_rules_c2b_c4a_c5a_c6` |

说明：`C2a` / `C2aPos` 的不可达定理带有「同规则 `ctx.dSub.rule = d.rule`」前提；若允许上层用 `noCapRule` 或 `sameLevelRule 0` 而次级另换可产双枢趋势的规则，则不受此不可达限制。

---

## 五、按 `#2293` 判法的裁定汇总与两两分歧见证

遵循 `#2293` 淘汰判法：只有当某候选在原文判例上的内核求值直接与原文明示结果相矛盾，或原文明确要求的结构性质被反例击穿时，才标为「淘汰」；凡原文未给出唯一判据或不同读法各覆盖正文合理片段者，标为「保留 / 并列」，并附一致域与分歧见证；原文静默处标为「未定」。

### 5.1 逐候选裁定表

| 候选 | 裁定 | 核心理由与证据 |
| :--- | :--- | :--- |
| `C0` 作为**全称**二类点定义 | **淘汰** | 在 T1a（`053:28` 小转大）与 T3（`072:42` 纯形态学）上内核求值均为 `none`（内核已证 `Research2597.main_none_of_not_firstPoint`、`eval_T1a_053_smallToBig_and_c1_flip`、`eval_T3_072_pure_morphology`），与正文明确断言「此时没有该级别第一类买卖点，第二类买卖点依然成立且最佳」直接冲突。 |
| `C0` 作为**有本级一类点后的子情形** | **保留（受限覆盖域）** | 忠实表达 `101:22-38` 有本级一买之后的版本四三分法，不与正文冲突；前提是冻结说明与文档必须明示其覆盖域仅限「存在本级一类点之后」，不得冒充全称定义（与 `#2296` 审计乙 9 一致，读源码或原文得出）。 |
| `C1a`、`C1b` 作为**在线二类点入口** | **淘汰** | 在 T1a 当下（`tail = []`）均返回 `none`，加入未来大级完成块 `tailT1a` 后翻转为 `some .intermediate`（内核已证 `eval_T1a_053_smallToBig_and_c1_flip`、`c1a_empty_tail_at_turn_none`、`c1a_c1b_no_post_turn_block_none`），与 `053:28`、`056:56-58`、`057:40` 的当下在线可确认性直接冲突。仅保留作事后历史描述，不作在线入口。 |
| `C4b`、`C5b`（无阶段门） | **淘汰** | 在 T4（中阴已结束、处于中枢震荡 `oscillationPoint = true`）上内核求值均误报 `some .intermediate`（内核已证 `eval_T4_101_oscillation_eliminates_noPhase`），且在同一分解 `dT6OldWithExt` 上与 `thirdPoint` 重合（内核已证 `eval_T6_strongest_and_third_relation`），与 `101:42` 硬界直接冲突。 |
| `C4a` 作为**单一全称**二类点定义 | **淘汰（作全称）；保留（作纯形态充分子条件）** | 在 T1b（`021:44` 中枢下二买）与 T2（`053:28`/`101:32` 破低点但盘整背驰）上均返回 `none`（内核已证 `eval_T1b_below_center`、`eval_T2_break_with_consolDiv`），不能覆盖正文已明示的这两类情形；但其在 T3 上准确刻画了 `072:42` 纯形态学回拉充分条件（内核已证 `eval_T3_072_pure_morphology`）。 |
| `C2a`、`C2aPos`、`C2b`（小级背驰锚点族） | **并列（正深度动力学专项入口）** | 均通过 T1a、T1b、T2、T4、T6，在线因果且与三类/震荡同分解互斥；但在 T3（纯形态无背驰）与 T7（深度 0，内核已证 `c2_depth0_none`）上为 `none`。适用域为 `d.depth > 0` 且具备动力学背驰读数的「小转大」场景。其中 `C2b` 较 `C2a` 更宽，兼容单枢盘整背驰与 `#2555` 四条规则。 |
| `C3`（本级无背驰趋势完成块锚点） | **并列（受限结构专项入口）** | 通过 T1a、T1b、T2、T4、T6，完全不依赖次级输入且在线因果；但无法覆盖单枢纯形态（T3）、深度 0（T7）及 `#2555` 四条恒假规则（四条规则上恒 `none`）。 |
| `C5a`（局域极值 + `053:28` 回试门 + 中阴门 + 可选先导枢） | **并列（最宽全通过 `053:28` 口径）** | 唯一与 `C6` 同级通过全部 7 个原文正负判例（T1a、T1b、T2、T3、T4、T6、T7）且在 `#2555` 四条规则上全可达的在线候选；严格执行 `053:28`/`038:36`「不创新极值或盘整背驰」门；镜像等变、前缀因果、同 `d` 与三类/震荡互斥。 |
| `C6`（局域极值 + `101:22` 纯位置 + 中阴门 + 可选先导枢） | **并列（最宽全通过 `101:22` 纯位置口径）** | 同样通过全部 7 个原文正负判例且在 `#2555` 四条规则上全可达；在 `firstPoint = true` 时**无条件**与现行 `secondStrength?` 逐点相等（内核已证 `c6_eq_main_of_firstPoint`）。与 `C5a` 仅在「破锚点极值且无盘整背驰」（T5 / 3 段见证）上分歧。 |
| `C7`（参数化族 `secondStrengthCore` / `secondStrengthWith` 与组合入口 `secondStrengthCombined`） | **并列（推荐工程承载层）** | 将锚点、回试、阶段门、先导枢四轴显式参数化，将所有并列读法归于同一接口家族，`cfgC0` 逐点还原主干（内核已证 `c0_eq_main`），`secondStrengthCombined` 在不改动现行分支语义的前提下补充无本级一类点入口（内核已证 `secondStrengthCombined_eq_main_of_some`、`wit_combined_c0_plus_c5a`）。 |

### 5.2 并列候选两两分歧见证汇总

全部见证均为**内核已证**：

| 并列对 | 分歧方向 | 内核见证定理名 | 简述 |
| :--- | :--- | :--- | :--- |
| `C5a` vs `C6` | `C5a = none`，`C6 = some .weak` | `Research2597.wit_shortest_3seg_c5a_vs_c6`（最短 3 段）与 `Research2597.eval_T5_break_without_consolDiv_split`（10 段小转大） | 回试突破转折极值且无盘整背驰。 |
| `C2a` vs `C2aPos` | `C2a = none`，`C2aPos = some .weak` | `Research2597.eval_T5_break_without_consolDiv_split` | 同为次级一买锚点，回试破低无盘整背驰时 `053:28` 门拒收、版本四纯位置放行。 |
| `C2b` vs `C2a`/`C2aPos` | `C2b = some .intermediate`，`C2a = C2aPos = none` | `Research2597.wit_div_c2b_vs_c2a_single_center_sub` | 次级仅形成单枢盘整背驰（非双枢趋势一类点）。 |
| `C3` vs `C2a`/`C5a`/`C6` | `C3 = none`，`C2a = C5a = C6 = some .intermediate` | `Research2597.wit_div_c3_vs_c2a_c5a` | 层 1 无完成趋势块（`sameLevelSearchLeadRule 1`），但次级有一买且存在局域转折。 |
| `C3` vs `C2a`/`C2b` | `C3 = some .intermediate`，`C2a = C2b = none` | `Research2597.wit_div_c3_vs_c2_no_sub` | 大级存在无背驰完成趋势块，但未提供次级背驰上下文。 |
| `C5a`/`C6` vs `C2a`/`C2b`/`C3` | `C5a = C6 = some .intermediate`，其余 `none` | `Research2597.eval_T3_072_pure_morphology`（单枢无背驰）与 `Research2597.eval_T7_054_depth0_no_prior_center`（深度 0 无前枢） | 纯形态无背驰与深度 0 起手两段。 |
| `C4a`（纯形态子条件）vs `C5a`/`C6`/`C2a`/`C2b`/`C3` | `C4a = none`，其余非空 | `Research2597.eval_T1b_below_center`（枢下二买）与 `Research2597.eval_T2_break_with_consolDiv`（破低加盘背） | 不回拉至原末枢或破低伴盘整背驰。 |
| `C0` vs 全部无本级一类补入口 | `C0 = none`，补入口 `some .intermediate` | `Research2597.eval_T1a_053_smallToBig_and_c1_flip`、`Research2597.wit_combined_c0_plus_c5a` | 无本级一类点的小转大场景。 |

### 5.3 原文未定事项清单

以下 5 项依正文核验标为**未定**（读源码或原文得出）：

1. 无本级一类点时锚点在 `C2a` / `C2b` / `C3` / `C5a` / `C6` 中的唯一选择；
2. 无本级一类点且回试跌破锚点极值、同时无盘整背驰时，是否允许算作二类点（`C5a` 与 `C6` 之分）；
3. `072:42` 中「中枢同级别离开」在段级模型中的精确级别归属；
4. 无先导同级中枢时（如 `054:24` 深度 0）是否直接允许归为 `intermediate` / `weak`（`optionalPriorCenter` 对 `requirePriorCenter`）；
5. 反弹段与回试段在正深度多段块上读取起笔、收笔还是净价格方向（承接 `#2555` 未定项）。

---

## 六、落地影响：受锁声明、签名与下游依赖分析

### 6.1 现行主干 `Chan.Defs.Signal.Points` 的精确现状（读源码或原文得出 + 内核类型核对）

1. **`formal_math/statement-lock.json` 中与二类点直接相关的受锁条目**：
   - `Chan.Defs.Signal.SecondStrength`（及其构造子与派生实例，L3328-3350、L3390-3392）
   - `Chan.Defs.Signal.secondStrength?`（L3410-3411）
   - `Chan.Defs.Signal.isSecondBuy`（L3401）
   - `Chan.Defs.Signal.isSecondSell`（L3402）
2. **宇宙层级差异（经 Lean 4 内核 `pp.universes true` 实测确认）**：
   - `Chan.Defs.Signal.firstPoint.{u_1}`、`thirdPoint.{u_1}`、`oscillationPoint.{u_1}` 均为宇宙多态 `{P : Type u_1}`；
   - 而 `Chan.Defs.Signal.secondStrength?`、`isSecondBuy`、`isSecondSell` 的实际内核类型均固定在 `Type`（`Type 0`）：
     `{P : Type} → [LinearOrder.{0} P] → Decomposition.{0} P → StrengthJudge.{0} P → Dir → ℕ → Option.{0} SecondStrength`
     原因是 `Points.lean:139` 在 `secondStrength?` 函数体使用了 `Option` 的 `do` 记法，而返回类型 `Option SecondStrength : Type 0` 将 `do` 块内绑定的 `Seg P`、`P`、`Center P` 一并压到了 `Type 0`（核实了 `#2296` 审计乙 9 的发现）。
3. **现行下游调用面清点（全库 grep `formal_math/Chan` 与 `formal_math/ChanTest`，读源码或原文得出）**：
   - `Chan/` 证明模块中**没有任何一条已证定理直接以 `secondStrength?`、`isSecondBuy` 或 `isSecondSell` 为前提或结论**（仅在 `Chan/Proofs/DirectionReadersCoupling.lean` 的文档注释中提及，不参与声明体）。
   - `ChanTest/` 中直接调用它们的仅有一处回归文件 `ChanTest/Closeout2320Regressions.lean` 中的 3 条回归定理（均在 `firstPoint = true` 的有本级一类点分解上测试）：`w17a_core_vs_hull_buy`（L303，`isSecondBuy = true`）、`w17a_core_vs_hull_sell`（L330，`isSecondSell = true`）、`w18_touch_zg_is_not_merged`（L357-358，`isSecondBuy = true ∧ secondStrength? = some .intermediate`）。
4. **现行 `secondStrength?` 的准确界定**：它是「存在本级一类点之后、处于中阴阶段、采用版本四纯位置分级且要求原末枢存在、限定 `P : Type 0`」的**受限子情形入口**；它本身自洽且有回归支持，但不覆盖无本级一类点的全部正文情形。

### 6.2 三条落地路径的受锁声明与下游影响比较

| 落地路径 | 是否改动受锁声明 `secondStrength?` / `isSecondBuy` / `isSecondSell` | 需新增的声明（推荐放 `Chan/Defs/Signal/` 或 `Chan/Proofs/`） | 对既有回归与 `#2296` 锁的影响 |
| :--- | :--- | :--- | :--- |
| **路径 A：保留 `C0` 为受限子入口，文档收紧覆盖域声明（不增新入口）** | **不改**（0 处锁变更，仅改文档串与台账 B-10 / 冻结说明） | 0 个新受锁定义；仅在文档与 `formalization.yaml` 明写 `secondStrength?` 仅覆盖「存在本级一类点之后」，无本级一类点留待后续专项冻结。 | 零锁变更、零回归破坏；代价是冻结期内仍无「无本级一类点」的正式 Lean 入口。 |
| **路径 B（增量最稳）：保留 `secondStrength?` 原签名不变，新增并行参数化族 `secondStrengthCore` / `secondStrengthWith`（或命名补入口如 `secondStrengthWithoutFirst?` / `secondStrengthCombined`）** | **不改旧声明**（`secondStrength?`、`isSecondBuy`、`isSecondSell` 哈希与回归全不变） | 新增：（1）策略枚举 `CoreAnchorPolicy` / `RetestPolicy` / `PhasePolicy` / `CenterPolicy` 与 `CoreSecondConfig`；（2）宇宙多态纯序入口 `secondStrengthCore.{u}`（避免 `do` 记法导致的 `Type 0` 锁定）及布尔封装；（3）可选 `ℚ` 动力学入口 `secondStrengthWith`（含 `C2b` 在线小级背驰）；（4）对齐与结构定理（`c0_eq_main`、镜像等变、前缀因果、与 `thirdPoint`/`oscillationPoint` 互斥、一致域定理）。若只放 `Chan/Proofs/`（参照 `#2555` 的 `DirectionReadersDefs` 做法），则 **0 处主干 Defs 锁变更**；若提升进 `Chan/Defs/Signal/`，则仅新增锁键、不修改旧锁键。 | 3 条 `Closeout2320Regressions` 回归全保活；既保留版本四子情形，又在内核中正式表达无本级一类点的全部并列候选，不替原文擅裁未定点。 |
| **路径 C：直接替换主干 `secondStrength?` 的定义（例如改为 `C6` 或 `C5a`）** | **必须修改**受锁声明 `secondStrength?`、`isSecondBuy`、`isSecondSell`（若改为 `C5a` 还需新增 `RetestConsolJudge` 参数，改签名；若顺带修 `Type 0` 为 `Type u` 亦改变锁哈希） | 若选 `C6`：签名可保持兼容（仍只需 `d`、`judge`、`side`、`cut`，实际甚至不再读取 `judge`），且在 `firstPoint = true` 上由 `c6_eq_main_of_firstPoint` 保证 3 条既有回归仍通过，但会把 `#2597` 未定的「是否要求盘整背驰门（`C5a` vs `C6`）」提前拍死。若选 `C5a`：需改签名增加盘整回试回调，且须重核无本级一类点之外的既有版本四假设。 | 会破坏 `#2296` 已证的「一类为假则现行二类必为 `none`」契约（`contract-tests.lean` 第 7 行）及锁哈希；在原文未唯一拍板锚点与回试门的前提下，风险高于路径 B。 |

---

## 七、独立编译与 `#print axioms` 核验记录

全部 4 个 Lean 源文件在独立原生 ext4 构建环境中使用 `lean v4.36.0` 逐一独立编译通过，退出码全为 `0`，无任何 warning，源码中零 `sorry`、零 `native_decide`、零自定义 `axiom`（日志存 `logs/compile-*.log`）：

1. `lean/Research2597/Defs.lean`：退出码 `0`，无告警（`logs/compile-Defs.log`）。
2. `lean/Research2597/Structure.lean`：退出码 `0`，无告警（`logs/compile-Structure.log`）。
3. `lean/Research2597/CasesAndWitnesses.lean`：退出码 `0`，无告警（`logs/compile-CasesAndWitnesses.log`）。
4. `lean/Research2597/AxiomsCheck.lean`：退出码 `0`，无告警（`logs/compile-AxiomsCheck.log`）。对全部 56 条公开定理逐一执行 `#print axioms`，全部定理仅依赖 Lean 标准公理子集（`[propext, Quot.sound]` 或 `[propext, Classical.choice, Quot.sound]`），无 `sorryAx`，无 `Lean.ofReduceBool`，无自定义公理。

---

## 八、未核实事项

1. **真实 `LevelTower` 自动抽取链路下的端到端正例**：本研究所构造的 `dT1a`、`dT3`、`dT4`、`dT6New`、`dT7`、`dSL1Big`、`mkRuleReachD1` 均为直接构造并满足全部不变量字段的合法 `Decomposition ℚ`（与主干 `Fm2556SmallToBigWitnesses` 及 `Closeout2320Regressions` 做法同构），尚未从一条底层的原始 K 线序列经 `LevelTower` 自动升层并通过 `Decomposition.ofTowerStage?` 抽取到 `dT1a` 等全部判例（未核实）。
2. **正深度多段块上反弹段、回试段的方向读取器耦合**：本研究沿用主干 `secondStrength?` 读取 `rebound.dir` 与 `test.dir`（即 `Seg.dir` 起笔方向），尚未把 `#2555` 的三类方向读取器（起笔、收笔、净价方向）与 `CoarseDirPolicy.firstSegment` 偶数块效应交叉展开到每个无本级一类二类点候选上（未核实）。
3. **`DivAnalysis` / `ForceRecipe` 在价格取反下的具体全等镜像证明**：`Research2597.secondStrengthWith_mirror_of_anchor` 已证明只要外部动力学锚点镜像等变则外层 `secondStrengthWith` 镜像等变，但未对 `C2b` 内部由具体 `ForceRecipe` 与 `DivAnalysis` 实例构成的小级背驰给出一般性价格取反镜像定理（与 `#2296` 审计丙 2 第 1 项主干现状同源，未核实）。
4. **`C1a`、`C1b` 在 T1b、T2、T4、T5、T6、T7 及 `C2aPos` 在 T6 上的逐例内核枚举**：`C1a`、`C1b` 已由一般定理 `c1a_c1b_no_post_turn_block_none` 与 T1a 翻盘见证作为在线入口淘汰，未对其余非核心判例重复求值；`C2aPos` 在 T6 新视角 `dT6New` 上因回试不破极值与 `C2a` 同分支，但未在 `eval_T6_strongest_and_third_relation` 合取中单列一项（未核实）。
5. **跨规则组合下 `C2a` 的可达边界**：`Research2597.sameRule_c2a_none_on_three_rules` 证明了当上下层采用同一规则 `ctx.dSub.rule = d.rule` 时，`C2a`/`C2aPos` 在 `sameLevelRule 0`、`sameLevelSearchLeadRule 0`（深度 1）与 `noCapRule` 上恒 `none`；若上下层刻意混配不同规则，未单独讨论其工程意义与可达性（未核实）。
6. **`053:30`「必然形成更大级别中枢」在无本级一类点候选下的条件定理重证**：台账 B-10 已记 `053:30` 需带重叠前提，本研究未对 `C5a`、`C6`、`C2b` 各自附加第三段重叠后的中枢必然形成定理作形式化证明（未核实）。
