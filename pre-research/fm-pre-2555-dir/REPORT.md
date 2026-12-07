# 票 #2555 研究报告：深度至少为 1 时连接段与触边段的方向读取

## 零、任务信息与基线核验

- 研究执行人：gemini-4-neon
- 任务目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-2555-dir/`
- 基线主干提交：`origin/main` = `f6012b17cb9b1f208b95c1fd444daa80a5776e47`（开工时实核，导出 `formal_math/` 至临时 `build/formal_math/` 只读编译，未修改主检出、只读 Mathlib 缓存或 `formal/`）
- 编译环境：`leanprover/lean4:v4.36.0`，统一编译参数 `lean -DautoImplicit=false -DwarningAsError=true`，只读依赖路径 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`
- 起点材料复编核验（来源分支 `wip/fm-pre-research-mirror` 提交 `5884d56ca20b911b724ae43faac7fbcdc3a7b903`）：
  1. `pre-research/fm-pre-close-2320-audit/Reachability.lean`（SHA-256：`ed2f594c2877523e5efe84f1d5d67bd568627e9e1358928b623a2cf9856088c0`）：对基线 `f6012b17cb` 编译命令 `python3 runlean.py build/BaselineReachability.lean`，退出码 `0`。见证 `fromTowerClosing` 与 `reachableOscillation` 在当前基线上继续成立。
  2. `pre-research/fm-pre-close-2320-audit/ReachableTrend.lean`（SHA-256：`fa6bbd1da30318ce95a234ddb38184cfb154ee02ba599dbd9cb88cd0aec64ad2`）：对基线 `f6012b17cb` 编译命令 `python3 runlean.py build/BaselineReachableTrend.lean`，退出码 `0`；`#print axioms` 显示 `Audit2320Trend.canon` 与 `Audit2320Trend.flipReachable` 均仅依赖 `[propext, Classical.choice, Quot.sound]`。见证在当前基线上继续成立。

---

## 一、并列候选 Lean 定义（验收项 1）

文件：`Research2555/Defs.lean`
SHA-256：`7055f0158346aa72b3a33e324038d79a03a22caff590666924993c7862d8273b`
编译命令：`python3 runlean.py --olean Research2555/Defs.lean`（退出码 `0`，日志 `logs/defs.log`）

### 1.1 方向读取器（`DirReader P := Decomposition P → Nat → Option Dir`）

在保留主干 `Seg.dir`、`Decomposition.closingDir?`、`Seg.priceDir?` 三个既有方向量的基础上，将自然衍生组合一并写成并列读取器：

| 候选编号 | Lean 名称 | 语义说明 |
|---|---|---|
| C1（起笔） | `readOpen` | 读取粗化段 `d.steps[i]?.map Seg.dir`（主干 `CoarseDirPolicy.firstSegment`） |
| C2（收笔） | `readClose` | 读取 `d.closingDir? i`（塔中该块对应底层末段方向） |
| C3（净价） | `readPrice` | 读取 `d.steps[i]?.bind Seg.priceDir?`（严格升取 `.up`，严格降取 `.down`，平端取 `none`） |
| C4（起收一致） | `readOpenClose` | 起笔与收笔均有值且相等时返回该方向，不一致返回 `none` |
| C5（起价一致） | `readOpenPrice` | 起笔与净价均有值且相等时返回该方向，否则返回 `none` |
| C6（收价一致） | `readClosePrice` | 收笔与净价均有值且相等时返回该方向，否则返回 `none` |
| C7（三者全一致） | `readAllThree` | 起笔、收笔、净价三者均有值且两两相等时返回该方向，否则返回 `none` |
| 对照反例（平端偏多） | `readPriceBiasUp` | `exit < entry` 取 `.down`，否则（含 `entry = exit`）取 `.up`，专用于第 3 节镜像等变反例 |

### 1.2 各读取点的参数化定义及与主干的关系

1. **一类买卖点连接段（`firstPoint`）**：
   - `firstPointWith (readLeave readConn : DirReader P)` 同时把离开段读取（主干 `d.closingDir? (cut-1)`）与连接段读取（主干 `connector.dir`）替换为参数；`firstPointConn readConn := firstPointWith readClose readConn` 固定离开段为主干收笔方向，仅参数化连接段，列出 `firstPoint_open` / `firstPoint_close` / `firstPoint_price` / `firstPoint_openClose` / `firstPoint_openPrice` / `firstPoint_closePrice` / `firstPoint_allThree` 七个并列定义。
   - 另增候选 C8 `firstPointNoConnDir readLeave`（简记 `firstPoint_noConnDir`）：不筛选单个连接段的方向，只在 `[prev.stop, z.start)` 范围内存有 `i` 使 `judge d z i (cut - 1)` 为真即放行，对应 `#2322` K-4 中 `divJudge` 把两枢间全部连接段合为单一 `b` 窗且与 `i` 无关的语义。
   - 与主干关系定理：`firstPointWith_main_eq` 证明 `firstPointWith readClose readOpen d judge side cut = firstPoint d judge side cut`（`#print axioms`：`[propext, Quot.sound]`）。
2. **中枢震荡买卖点触边段（`oscillationPoint`）与确认版**：
   - `oscillationPointWith (readTouch : DirReader P)` 将主干 `a.dir = side.flip` 替换为 `readTouch d (cut - 1) = some side.flip`，给出 `oscillationPoint_open` 至 `oscillationPoint_allThree` 七个并列定义。
   - 与主干关系定理：`oscillationPointWith_main_eq` 证明 `oscillationPointWith readOpen d side cut = oscillationPoint d side cut`（`#print axioms`：`[propext, Quot.sound]`）。
   - 另参数化确认版 `confirmedOscBuyWith` / `confirmedOscSellWith`，证明 `confirmedOscBuyWith_main_eq` 与 `confirmedOscSellWith_main_eq`（`#print axioms` 均为 `[propext, Quot.sound]`），用于第 5 节分析触边段与后继反转段的接缝耦合。
3. **活性假设成段方向（`LivenessHyp`）**：
   - `LivenessHypWith (readDir : DirReader Rat) (requirePathStrict : Bool)` 将 `s.dir = side` 替换为 `readDir d i.val = some side`，并保留对原始路径端点严格不等的开关。给出 `LivenessHyp_open`、`LivenessHyp_close`、`LivenessHyp_price`、`LivenessHyp_allThree` 四个并列候选。
   - 与主干关系定理：`livenessHypWith_main_iff` 证明 `LivenessHypWith readOpen true ↔ LivenessHyp`（`#print axioms`：`[propext, Classical.choice, Quot.sound]`）。注意：在历史绑定（`x s.source.first = s.entry` 且 `x s.source.last = s.exit`）下，主干 `LivenessHyp` 自身同时要求 `s.dir = side` 与路径严不等，本质上已等价于起价一致（`readOpenPrice`）。


---

## 二、正文判例核查与内核求值（验收项 2）

### 2.1 检索范围与关键词

按 `docs/agents/doctrine-rules.md` 规定，仅以博文正本 `docs/chanlun/text/blog/` 为硬证据来源，每条引文逐一核查四项（行号未漂、逐字无删改、位于该课 `↑正文` 标记之前且行首非 `（注：`/`(娇注：`、目视排除行内注）。

- **全量扫描**：扫描 `000-序篇.md` 至 `108-第108课.md` 全部正文，重点精读讲第一类买卖点、背驰、盘整背驰、中枢震荡与具体图解的课程：`014, 015, 017, 018, 020, 021, 022, 024, 025, 026, 027, 029, 032, 033, 035, 036, 037, 038, 039, 043, 044, 046, 047, 049, 053, 054, 056, 057, 061, 064, 072, 073, 079, 080, 082, 086, 088, 092, 094, 098, 099, 100, 101, 108`。
- **检索关键词**：`第一类买`、`第一类卖`、`背驰`、`盘整背驰`、`中枢震荡`、`连接`、`a+A+b+B+c`、`b+B+c`、`次级别走势`、`d1`/`g1`/`d2`/`g2`/`d7g7`、`4015`/`4087`、`55-60`/`60-65`、`偶数`/`4段`/`6段`/`8段`/`10个线段`/`上下上下`/`起笔`/`收笔`。

### 2.2 核实后的关键正文引文与不能区分候选的原因

| 课行（正文界） | 逐字原文（已目视剔除/标注行内注） | 归属核验 | 为何不能区分 C1 至 C7 |
|---|---|---|---|
| `018:52`（界 `:68`） | 「首先，这不必然是趋势，任何走势类型都可能，最极端的就是跳空缺口后形成新的“缠中说禅走势中枢”；其次，也不一定是次级别的，只要是次级别以下，例如跳空缺口，就属于最低级别」 | 正文本体，无行内注 | 明确连接段 `b` 可为盘整乃至跳空缺口，未规定偶数长粗块的起收笔分歧 |
| `033:24`（界 `:52`） | 「在最极端的情况下，在a+A+b+B+c的走势系列类型里，a和c并不是必然存在的，而b完全可以是一个跳空缺口，这样，整个走势就可以简化为两个孤零零的中枢。」 | 正文本体，无行内注 | 同上；反而提示严格要求单段连接方向可能过严，支撑将 `firstPoint_noConnDir`（C8）列为并列候选 |
| `033:26`（界 `:52`） | 「对a+A+b+B+c，背驰的大概意思就是c段的力度比b的小了。那么，站在B这个中枢的角度，不妨先假设b+B+c是一个向上的过程，那么b可以看成是向下离开中枢B，而c可以看成是向上离开中枢B。」 | 正文本体，无行内注 | 把 `b` 与 `c` 视为整体单向过程，未涉及深度 ≥ 1 偶数块起笔、收笔与净价相反的情形 |
| `054:24`（界 `:76`） | 「当走势发展到d2时，一个1分钟级别的中枢就形成，区间是[d1,g1]。后面出现的线段，就要以该区间来决定是中枢震荡还是第三类买卖点。由于d1=g2，那么d2g2这段就属于[d1,g1]中枢的震荡。」 | 正文本体，无行内注 | 深度 0 单线段（严格单调），三者恒一致 |
| `054:32`、`:34`（界 `:76`） | 「g0d3=(g0d1+d1g1+g1d2)+d2g2+g2d3=g0d1+(d1g1+g1d2+d2g2)+g2d3」「在后一式子看来，该中枢就是[d1，g2]，也就是一个价位」 | 正文本体，无行内注 | 深度 0 单线段 `d2g2`，起笔、收笔、净价均为 `.up` |
| `054:54`、`:58`（界 `:76`） | 「三个小括弧里的1分钟中枢重叠构成了大括弧里的5分钟高一级别中枢。中枢的区间是[d2，g5]」「d7g7……内部可以画出一个1分钟以下级别的三段来」「相应的5分钟中枢区间就是[d3，g5]，在这种情况下，d7g7也是一个中枢震荡，但不构成第三类卖点」 | 正文本体，无行内注 | 深度 1 每一 1 分钟粗块（含 `d7g7`）均为 3 段（奇数长）且净价同向，七候选全一致 |
| `057:42`（界 `:48`） | 「显然，这10个线段，已经组成了一个更高级别的5分钟中枢，结合方式如下：（12+23+34）+（45+56+67）+（78+89+910），该中枢的区间是[4015，4122]。」 | 正文本体，无行内注 | 三个 1 分钟粗块各为 3 段（奇数长），且该例仅演示中枢扩展，未构造连接段或触边段分歧 |
| `061:26`、`:38`（界 `:56`） | 「显然，对于60-65这个1分钟中枢，55-60与65开始的一段之间就可以比较。」「实际上，60-69就是一个5分钟中枢。」 | 正文本体，无行内注 | `55-60` 与 `65-72` 的内部段都在深度 0 逐段分析，`60-69` 为 9 段（奇数） |
| `054:68`（界 `:76`） | 「所以中枢震荡的操作，一定是向上时力度盘整背驰抛，向下力度盘整背驰回补」 | 正文本体，无行内注 | 只陈述单向震荡方向，未区分高阶偶数块的起笔、收笔与净价 |
| `080:42`（界 `:70`） | 「二、中枢震荡的卖点都是出现在向上离开中枢时」 | 正文本体，无行内注 | 同上，未触及高阶偶数块方向分裂 |
| `092:18-22`（界 `:44`） | 「一个中枢确立后，中枢区间的一半位置，称为震荡中轴Z。而每一个次级震荡区间的一半位置，依次用Zn表示……不过Zn的数量不会过于庞大，不会超过9个数据」 | 正文本体，无行内注 | 只用次级震荡区间中点 `Zn`，不读取次级块的起笔或收笔方向 |
| `108:20`（界 `:44`） | 「应该和中枢震荡的操作一样，在区间下探失败时买，这才是最好的买点」 | 正文本体，无行内注 | 描述价格下探中枢下沿失败，未区分起笔与收笔 |

**检索结论**：在 `docs/chanlun/text/blog/` 全套 108 课正文中，**不存在任何能区分起笔（C1）、收笔（C2）、净价（C3）及其交集变体（C4 至 C7）的具体走势判例**。原因在于：正文全部具体图解的底层段处于深度 0（单段严格单调），而深度 1 明确给出分段组合的图例（`054:52-58`、`057:42`、`061:38`）的每个次级别粗块都恰为 3 段（奇数长）且净价与起收笔一致，从未构造出偶数长粗块或平端粗块充当连接段或触边段。因此**正文判例层不淘汰 C1 至 C8 中任何候选**。

### 2.3 数字化判例与 Lean 内核求值

文件：`Research2555/Cases.lean`
SHA-256：`44bd07b1c9a298c767ac919df3448753454072df73a0d66694856b54fc0bf83b`
编译命令：`python3 runlean.py Research2555/Cases.lean`（退出码 `0`，日志 `logs/cases.log`）

| 判例 | 来源课行 | 数字化方式 | 内核求值结果（全候选对照） | 定理名与 `#print axioms` |
|---|---|---|---|---|
| 判例 1 | `054:20, 24, 32-34` | 深度 0 折线 `[185, 160, 170, 150, 160, 140, 155]`，中枢 `(d1g1+g1d2+d2g2)` 核 `[160, 160]`，检验 `cut = 4`（`d2g2`） | `oscillationPoint` C1 至 C7 卖侧全 `true`、买侧全 `false`，与原文 `d2g2` 为震荡一致 | `case054_d0_all_agree`；`[propext, Quot.sound]` |
| 判例 2 | `054:54-58` | 深度 1 规范塔（`sameLevelRule 0`，12 段折线切点 `[0,3,6,9,12]`），三块 3 段 1 分钟块成核 `[150, 165]`，第 4 块 3 段触核下沿 `148 ≤ 150` | `oscillationPoint` C1 至 C7 买侧全 `true`、卖侧全 `false`，与原文深度 1 震荡一致 | `case054_d1_all_agree`；`[propext, Classical.choice, Quot.sound]` |
| 判例 3 | `033:24-26` | 深度 1 合法塔（`carryNineRule CarryNineParams.default`，28 段折线切出 9 个长度均为 3 的奇数块，`[0,9)` 经途径二成块，含分离双枢 `A=[0,3)`、`B=[5,8)` 与连接段 `3,4`、离开段 `8`） | `firstPoint` C1 至 C8 买侧全 `true`、卖侧全 `false`，与原文下跌趋势一买一致 | `case033_d1_all_agree`；`[propext, Classical.choice, Quot.sound]` |


---

## 三、结构性质：镜像等变、深度 0 关系、一致域与最短分歧见证（验收项 3）

文件：`Research2555/Structure.lean`
SHA-256：`4ef5a133af41b9e5aeaad62a7239bf7ce4ff9a99cc519fe4f201c71f23971a05`
编译命令：`python3 runlean.py --olean Research2555/Structure.lean`（退出码 `0`，日志 `logs/structure.log`）

### 3.1 镜像等变性（`OrderDual P` 对偶）

- **全候选通过定理**：在 `IsDualDecomp d d'`（段列、中枢、完成块均取序对偶，且 `d'.closingDir? i = (d.closingDir? i).map Dir.flip`）下，证明了七个自然读取器全部满足 `ReaderMirrorEquiv`：
  `readOpen_mirror`、`readClose_mirror`、`readPrice_mirror`、`readOpenClose_mirror`、`readOpenPrice_mirror`、`readClosePrice_mirror`、`readAllThree_mirror`（`#print axioms` 均为 `[propext, Quot.sound]`）。
- **信号层提升定理**：
  - `oscillationPointWith_mirror`：任意满足 `ReaderMirrorEquiv` 的读取器，其 `oscillationPointWith` 严格镜像等变（`[propext, Quot.sound]`）。
  - `firstPointWith_mirror` 与 `firstPointNoConnDir_mirror`：任意满足 `ReaderMirrorEquiv` 的读取器配镜像等变 `judge`，其 `firstPointWith` 与 C8（`firstPointNoConnDir`）均严格镜像等变（`[propext, Classical.choice, Quot.sound]`）。
- **淘汰反例**：任何在平端（`entry = exit`）偏向一侧的非对称读法（如 `readPriceBiasUp` 将 `entry ≤ exit` 判为 `.up`）均不满足镜像等变，由 `readPriceBiasUp_not_mirror` 给出单段反例（`flatSeg`，`entry = exit = 10`，原序与对偶序均返回 `.up`）直接淘汰。

### 3.2 深度 0 上与主干现行读法的关系

| 候选 | 深度 0 一般 `Decomposition` | 深度 0 且满足 `s.priceDir? = some s.dir`（含所有 `Segment.toSeg`） | 证明定理 |
|---|---|---|---|
| C1（`readOpen`） | 主干现行 | 与主干逐点相等 | `firstPointWith_main_eq` / `oscillationPointWith_main_eq` |
| C2（`readClose`） | 恒等于 C1 | 恒等于 C1 | `depth0_close_eq_open`（由 `closingAtBase`） |
| C4（`readOpenClose`） | 恒等于 C1 | 恒等于 C1 | `depth0_openClose_eq_open` |
| C3（`readPrice`） | 可与 C1 分歧（平端或反端价段） | 恒等于 C1 | 充要条件 `seg_priceDir?_eq_open_iff`；线段自动满足 `segment_toSeg_priceDir?`；深度 0 平端反例 `depth0_flat_price_ne_open` |
| C5 / C6 / C7 | 可与 C1 分歧（随 C3） | 全部恒等于 C1 | `depth0_all_seven_agree_of_aligned` |

### 3.3 塔上两两一致域定理与重要纠偏

对任意块规则 `r`、任意线序载体 `P`、任意交替基底 `base : AltSeq P` 构成的几何塔 `t : LevelTower r .firstSegment base`，在任意正深度 `depth = n + 1` 由 `Decomposition.ofTowerStage?` 提取的分解 `d` 上：

1. **起笔与收笔的精确充要条件（`tower_open_close_iff_odd`）**：对任意有效段下标 `i < d.steps.length`，设该段对应的底层块边界为 `[r0, r1)`，则 `readOpen d i = readClose d i ↔ (r1 - r0) % 2 = 1`。因此 C1、C2、C4 在奇数底层块上精确一致，在偶数底层块上必然相反。
2. **塔上衔接交替律（`tower_seam_alternates`）**：对任意相邻两段 `i, i + 1 < d.steps.length`，恒有 `readClose d i = (readOpen d (i + 1)).map Dir.flip`，不依赖块长奇偶。
3. **七候选一致域充分定理（`tower_all_seven_agree_on_odd_aligned`）**：当块长 `(r1 - r0) % 2 = 1` 且粗化段满足 `(d.steps[i]).priceDir? = some (d.steps[i]).dir` 时，C1 至 C7 在该位置全部相等。
4. **对票面口语表述的数学纠偏（奇数长块不足以保证净价方向一致）**：票面「已知的事实」第四条曾以 `O1`/`O2` 推断「三个量在奇数长的块上一致，分歧出在偶数长的块」。经内核取证，该陈述仅对「起笔 vs 收笔」成立，对「净价方向 `priceDir?`」**不成立**，存在两类奇数长块反例：
   - **反例 A（平端 3 段奇数块，`odd3_zigzag_flat_price_ne_open`）**：在 `sameLevelRule 0` 规范塔上，3 段共端折线 `[10, 20, 5, 10]`（奇数长 3）产生粗块起笔 = 收笔 = `.up`，但 `entry = exit = 10`，故 `priceDir? = none`。
   - **反例 B（逆向 5 段奇数块，`odd5_zigzag_lead_price_opp_open`）**：在默认九段规则 `carryNineRule CarryNineParams.default` 规范塔上，6 段折线 `[20, 25, 10, 14, 11, 18, 16]` 切出 5 段奇数块 `[0, 5)`（1 段前导 + 3 段核 `[11,14]` + 1 段延伸，第 6 段 `[16,18]` 脱核），其起笔 = 收笔 = `.up`，但入口 20、出口 18，故 `priceDir? = some .down`（与起收笔严格相反）。

### 3.4 最短分歧见证（按底层段数计及精确下界）

以下「最短」均针对满足三段下界 `MinThree`（每合法块至少 3 段）的块规则在深度 1 塔上的情形，由精确算术下界定理与构造见证配对确立（非启发式猜测）：

| 分歧目标 | 理论下界（适用范围：`MinThree` 规则深度 1 塔） | 实达底层段数 | 见证定理与规则 |
|---|---|---|---|
| 单块 `open = close` vs `price`（`price = none`） | ≥ 3 段（任何合法块至少 3 段） | **3 段（精确最短）** | `odd3_zigzag_flat_price_ne_open`（`sameLevelRule 0`，折线 `[10,20,5,10]`） |
| 单块 `open` vs `close` | ≥ 4 段（`min_base_len_open_ne_close_block`：3 段为奇数必同向） | **4 段（精确最短）** | `shortest4_all_three_distinct` 与 `shortest4_open_eq_price_ne_close`（`carryNineRule {default with timing := .seeded, entry := .requireEntry}`） |
| 单块三者两两不同（`open=.up, close=.down, price=none`） | ≥ 4 段（同上） | **4 段（精确最短）** | `shortest4_all_three_distinct`（折线 `[5,20,12,18,5]`） |
| 单块 `open = price` vs `close`（`open=price=.up, close=.down`） | ≥ 4 段（同上） | **4 段（精确最短）** | `shortest4_open_eq_price_ne_close`（折线 `[4,20,12,18,5]`） |
| `oscillationPoint` 深度 1 `open = close` vs `price` | ≥ 9 段（成枢 3 块，每块 ≥ 3 段） | **9 段（精确最短）** | 第 4 节 `sameLevel0_osc_flat_9segs`（`sameLevelRule 0`） |
| `oscillationPoint` 深度 1 `open` vs `close` | ≥ 10 段（`min_base_len_oscillation_open_ne_close`：`3 + 3 + 4`） | **10 段（精确最短）** | 基线 `Audit2320.reachableOscillation`（`sameLevelSearchLeadRule 0 noCapRule`，折线 `[10,20,10,20,10,20,10,12,5,8,4]`） |


## 四、验收项 4：逐规则可达性（主干全部块规则，深度 1）

文件：`Research2555/Reachability.lean`
SHA-256：`548254caac09e319b525c5d46d87c9e6948f9ee898782de6731a15dc76a98a89`
编译命令：`python3 runlean.py --olean Research2555/Reachability.lean`（退出码 `0`，日志 `logs/reachability.log`）

### 4.1 逐规则总表（深度 1 规范塔 `ValidDecomp = true ∧ IsCanonical = true`）

| 块规则 | 参数配置 | 触边段 `oscillationPoint` 翻转可达性 | 连接段 `firstPoint` 翻转可达性 | 定理与见证 |
|---|---|---|---|---|
| `sameLevelRule` | `atDepth = 0`（任意 `sub`） | `open` vs `close` **不可达**（全塔恒等）；`open=close` vs `price` **可达**（9 段折线精确最短） | **不可达**（对任意读取器 `firstPointWith` 恒为 `false`） | `sameLevel0_open_eq_close`、`sameLevel0_osc_flat_9segs`、`sameLevel0_firstPoint_false` |
| `sameLevelSearchLeadRule` | `atDepth = 0`（任意 `sub`） | **可达**（10 段折线精确最短：`open=false, close=price=true`） | **不可达**（`rank 1 = none`，全读取器恒 `false`） | `sameLevelSearchLead0_osc_10segs`、`sameLevelSearchLead0_firstPoint_false` |
| `sameLevelSearchLeadRule` | `atDepth = 1`（任意 `sub`） | 随第 0 层委托规则 `sub` 决定（取可出偶块的 `sub` 即达） | **不可达**（单块 `[i, s+3)` 至多含 1 个中枢，不可能成趋势，全读取器恒 `false`） | `sameLevelSearchLead1_firstPoint_false` |
| `noCapRule` | 无参数 | **可达**（13 段折线规范塔：`open=false, close=price=true`） | **全深度不可达**（任意深度、任意价格载体、任意读取器下 `firstPointWith` 恒 `false`） | `noCap_osc_13segs`、`noCap_firstPoint_false` |
| `cleanSplitRule` | 无参数 | **可达**（11 段折线规范塔：`open=false, close=price=true`） | **可达**（33 段折线规范塔：`open=openClose=false, close=price=closePrice=noConnDir=true`） | `carryNine_all8_and_cleanSplit_osc_reachable`、`carryNine_default_and_cleanSplit_firstPoint_33segs` |
| `carryNineRule` 1（默认） | `coreBroken, afterNine, mayIncludeFirst, searchLead=true` | **可达**（11 段规范塔，买侧翻转） | **可达**（33 段规范塔，买侧翻转） | 同上两条 |
| `carryNineRule` 2 | `coreBroken, afterNine, mayIncludeFirst, searchLead=false` | **可达**（11 段规范塔，买侧翻转） | **可达**（33 段规范塔，买侧翻转） | 同上两条 |
| `carryNineRule` 3 | `coreBroken, afterNine, requireEntry, searchLead=true` | **可达**（13 段规范塔，买侧翻转） | **可达**（41 段规范塔，买侧翻转） | `carryNine_all8_and_cleanSplit_osc_reachable`、`carryNine_requireEntry_all4_firstPoint_41segs` |
| `carryNineRule` 4 | `coreBroken, afterNine, requireEntry, searchLead=false` | **可达**（13 段规范塔，买侧翻转） | **可达**（41 段规范塔，买侧翻转） | 同上两条 |
| `carryNineRule` 5 | `seeded, afterNine, requireEntry, searchLead=true` | **可达**（13 段规范塔，买侧翻转） | **可达**（41 段规范塔，买侧翻转） | 同上两条 |
| `carryNineRule` 6 | `seeded, afterNine, requireEntry, searchLead=false` | **可达**（13 段规范塔，买侧翻转） | **可达**（41 段规范塔，买侧翻转） | 同上两条 |
| `carryNineRule` 7 | `seeded, afterNine, mayIncludeFirst, searchLead=true` | **可达**（10 段双层规范塔 `marks=[0,3], origin=0`，买侧翻转） | **规范塔未核实**（非规范合法塔可由 `earlyTimingPullback` 达，见下方说明） | `carryNine_all8_and_cleanSplit_osc_reachable` |
| `carryNineRule` 8 | `seeded, afterNine, mayIncludeFirst, searchLead=false` | **可达**（14 段双层规范塔，途径二切出 8 段偶数块 `[6,14)`，卖侧翻转 `open=price=true, close=false`） | **规范塔未核实**（同上） | `carryNine_all8_and_cleanSplit_osc_reachable` |

### 4.2 重要结构发现（关于不可达定理与 `carryNineRule` 途径二）

1. **`noCapRule` 的全深度 `firstPoint` 不可达定理（`noCap_firstPoint_false`）**：此前容易直觉以为不设上限的块规则也能产出趋势完成块；实际经内核证明，对任意价格载体 `P : Type`、任意深度、任意读取器 `rL, rC`，在 `noCapRule` 的任何合法分解上 `firstPointWith` 恒为 `false`。根本原因在于 `noCapRule` 接受的任一完成块 `[b.first, b.stop)` 均满足 `b.stop ≤ z0.stop`（`z0` 为首核 `seed` 的最大连续延伸），从而首中枢 `c0` 的首段必为 `z0` 的三成核段之一（故 `z0.core ⊆ c0.zZone.hull`），而块内任意后续中枢 `c1` 的首段都落在 `z0` 覆盖内（故必与 `z0.core` 相交），导致 `c0.zZone.hull` 与 `c1.zZone.hull` 必相交，永不满足趋势定义 `gapUp` 或 `gapDown`。
2. **`sameLevelSearchLeadRule 1` 的深度 1 `firstPoint` 不可达定理（`sameLevelSearchLead1_firstPoint_false`）**：即使把 `atDepth` 抬到 `1` 使 `rank 1` 非空，目标层每个合法块 `[i, s + 3)` 在 `s` 之前不成核、之后仅余 3 段，至多容纳 1 个中枢，不可能产生双中枢趋势。
3. **`carryNineRule` 全部 8 组参数均可在深度 1 规范塔产生偶数块与 `oscillationPoint` 翻转**：即使在最容易被误认为「只会出 3 段奇数块」的 `⟨.seeded, .afterNine, .mayIncludeFirst, false⟩`（关闭前导搜索且三段即成核）上，途径二 `earlyTimingPullback` 仍可在 14 段折线规范塔上切出 8 段偶数块 `[6, 14)`，产生 `open = price = .up`、`close = .down` 的震荡卖翻转；且该 8 组中的第 7、8 组因第 1 层 3 段即满足 `seeded` 合法块，其规范塔需带第 2 行切点 `[0, 10]`/`[0, 14]`，同时在 `StageLedger` 中取 `origin = 0` 于 `cut = 3` 观察该中枢震荡。
4. **33 段 `firstPoint` 规范塔显著压缩基线见证**：基线 `ReachableTrend.lean` 在 `carryNineRule.default` 上给出 86 段折线见证；本报告的 `carryNine_default_and_cleanSplit_firstPoint_33segs` 将同一规范塔 `firstPoint` 翻转见证压缩到 33 段，并同时覆盖 `carryNineRule.default`、`carryNineRule {default with searchLead := false}` 与 `cleanSplitRule` 三条规则；`carryNine_requireEntry_all4_firstPoint_41segs` 进一步用 41 段规范塔同时覆盖全部 4 组 `requireEntry` 参数。对于 `seeded + mayIncludeFirst` 的第 7、8 组，深度 1 `rank 1` 经途径二 `earlyTimingPullback` 仍返回 `some 2`（优于 `some 0`），但同时满足第 0 层每块 `preferred = true` 的完整规范塔 `firstPoint` 见证尚未构造完成，照实记为「未核实」。
5. **`sameLevelRule 0` 的深度 1 精确刻画**：`sameLevel0_open_eq_close` 证明 `sameLevelRule 0` 的任意合法塔在深度 1 上每个底层块长恰为 3（奇数），故起笔与收笔永不分歧；但 `sameLevel0_osc_flat_9segs` 证明 `open = close` 与 `price` 仍在 9 段平端折线上分歧（精确最短）。

---

## 五、验收项 5：跨读点一致性（离开段、连接段、触边段与下游门）

文件：`Research2555/Consistency.lean`
SHA-256：`d801ba8883b657077abe77332364102c162f360139e283518c1432a15f892e9f`
编译命令：`python3 runlean.py --olean Research2555/Consistency.lean`（退出码 `0`，日志 `logs/consistency.log`）

### 5.1 全局互斥不变量（任意读取器组合均保持）

三个基本互斥性质已形式化证明，不会因三处读法的选择而被破坏：
1. `firstPoint_oscillation_disjoint`：对任意 `(rL, rC, rT)`，同一切点 `cut` 不可能同时触发 `firstPointWith` 与 `oscillationPointWith`（阶段门 `.transition` 与 `.oscillation` 互斥）。
2. `oscillation_buy_sell_disjoint`：对任意单一触边读取器 `rT`，同一切点 `cut` 不可能同时触发震荡买与震荡卖（`rT d (cut - 1)` 单值）。
3. `firstPoint_buy_sell_disjoint`：对任意单一离开读取器 `rL` 与任意连接读取器 `rC`，同一切点 `cut` 不可能同时触发一买与一卖（`rL d (cut - 1)` 单值）。

### 5.2 塔接缝交替律引发的三大结构耦合（核心发现）

由第 3 节的 `tower_seam_alternates`（深度 `n + 1` 的塔上相邻两粗段恒满足 `readClose d i = (readOpen d (i + 1)).map Dir.flip`），引申出 `tower_even_next_open_eq`（凡偶数块 `readOpen d i ≠ readClose d i`，其后继粗段的起笔必与本段起笔**同向**：`readOpen d (i + 1) = readOpen d i`）。这直接决定了下游检查后继段起笔方向的两道主干门（确认版震荡点与二类点反弹段）的相容性：

1. **发现 A：当前主干触边段用 `readOpen`，与主干确认版震荡点 `isConfirmedOscillationBuy`/`Sell`（`Points.lean:213-218`）在偶数块上结构性矛盾**
   - 定理 `oscillation_open_blocks_confirmation_on_even`：在任意深度 `n + 1` 的塔分解上，若触边段 `cut - 1` 为偶数块且后继段 `cut` 存在，只要主干在线版 `isOscillationBuy`/`Sell`（即 `oscillationPoint_open`）为真，后继段 `d.steps[cut].dir` 必然等于 `side.flip ≠ side`，从而主干确认版 `isConfirmedOscillationBuy`/`Sell` **必然为 `false`（结构性永假，无法被任何后续走势确认）**。
   - 规范塔见证 `osc_open_blocks_confirmed_witness`（见证 1a，18 段规范塔 `tOscBlock`）：在 `cut = 3` 处触边段 2 为 8 段偶数块（`open = .down, close = .up, price = .down`），主干在线 `isOscillationBuy = true`，且后继段 `d.steps[3]` 存在（`open = .down`），但主干确认版 `isConfirmedOscillationBuy = false`。
   - 对照定理 `oscillation_close_guarantees_confirmation` 与见证 1b（18 段规范塔 `tOscConfirm`）：触边段改读 `readClose`（或含收笔的 C4/C6/C7）时，只要 `oscillationPoint_close d side cut = true` 且后继段 `cut` 存在，塔接缝交替律**自动保证** `d.steps[cut].dir = side`，确认版无条件通过。
   - 推论（关于触边段读 `readPrice`）：`readPrice` 与接缝方向解耦。当偶数触边段满足 `price = open ≠ close`（如 `tOscBlock` 的段 2，或 `tCN_sd_may_f` 的 8 段块）时，`oscillationPoint_price` 同样会遇到 `d.steps[cut].dir = side.flip ≠ side` 而无法通过主干按 `steps[cut].dir` 判定的确认版；除非确认版自身也改读 `readPrice`（不再读 `s.dir`）。

2. **发现 B：离开段若改为 `readOpen`，会同时与主干二类点 `secondStrength?`（`Points.lean:137`）和主干 `divJudge`（`Divergence.lean:216`）发生双重结构冲突**
   - 与二类点的接缝冲突（定理 `firstPoint_leave_open_blocks_rebound_on_even`）：在偶数离开块上，若一类点离开段改读 `readOpen`，则一类点成立即强迫后继反弹段 `rebound = d.steps[cut]` 满足 `rebound.dir = side.flip ≠ side`，使 `secondStrength?` 的 `rebound.dir != side` 门恒拒绝。反之，主干的 `readClose` 由定理 `firstPoint_leave_close_guarantees_rebound` 自动保证 `rebound.dir = side`。
   - 与 `divJudge` 的极性反转冲突（见证 `leave_open_vs_divJudge_polarity_witness`，56 段 `ℚ` 规范塔 `tLeavePolQ`）：主干 `divJudge` 硬编码读取 `d.closingDir? j` 来判定创新高（`.up` 顶背驰）或创新低（`.down` 底背驰）。若一类点离开段改读 `readOpen` 而不改 `divJudge`，在偶数离开段 `open = .down, close = .up` 上，实测主干真实 `divJudge` 在一段「创新高但不创新低、上涨位移衰减」的价格序列 `hPol` 上判为顶背驰通过，竟然放行了 `firstPointWith readOpen readOpen ... .up 10 = true`（用顶背驰触发一买），而当前主干 `firstPoint_open`（离开段读 `closingDir?`）正确拒止（`false`）。
   - 结论：本项从形式化内部再次印证 `#2320` 裁定一的既有结论，即离开段保持 `readClose`（`d.closingDir?`）不应倒退回 `readOpen`。

3. **发现 C：连接段读法与主干 `divJudge`（K-4 全跨度 `b`）及离开段的耦合矩阵**
   - 在 `dFP33_def`（33 段规范塔）上，下跌趋势两枢之间的全部连接段都是偶数向下块（`open = .up, close = .down, price = .down`）：主干连接段读 `readOpen` 导致一买被误拒（`false`），而 `readClose`、`readPrice`、`closePrice`、`noConnDir` 全部放行（`true`）。
   - 反方向地，在 `conn_open_price_vs_close_witness`（49 段规范塔 `tConnOpenOnly`）上，下跌趋势两枢之间的两个连接段分别为段 4（9 段奇数块 `open = .up, close = .up, price = .up`）与段 5（8 段偶数块 `open = .down, close = .up, price = .down`）：此时两段收笔全部向上，故 `readClose`（及含收笔的 C4/C6/C7）全部拒绝一买（`false`），而 `readOpen`、`readPrice`、`openPrice`、`noConnDir` 全部放行（`true`）。
   - 与 `#2322` K-4（`divJudge` 的 `DivJudgeIndepOfIndex`）的结构张力：主干 `divJudge` 忽略 `firstPoint` 传入的连接段下标 `i`，总是将两枢之间 `[prev.stop, z.start)` 的全部粗段合成整体跨度 `b` 来比较力度。然而 `firstPoint` 现行定义仍要求存在某个单独下标 `i ∈ [prev.stop, z.start)` 满足 `rC d i = some closing`。这意味着，只要引入任何单段连接段方向门（无论 C1 至 C7），当所有连接段碰巧都不满足该单段方向门时（C1 见 `dFP33_def`，C2 见 `dConnOpenOnly`），即使整体 `b` 跨度明确向下且 `divJudge` 通过，一买仍会被连接段门拦截；而 C8（`firstPointNoConnDir`，去掉单段连接段方向门，只要求 `prev.stop < z.start` 与 `judge`）是唯一与 K-4 全跨度 `b` 语义零冲突的连接段方案。

### 5.3 跨读点组合一致性汇总表（固定离开段为 `readClose`，避免 B 节双重矛盾）

| 组合 `(离开段, 连接段, 触边段)` | 与 `divJudge` 极性/K-4 一致性 | 与 `secondStrength?` 反弹段接缝 | 与 `isConfirmedOscillation*` 接缝 | 平端/偶数块已知风险 |
|---|---|---|---|---|
| `(close, open, open)`（**当前主干**） | 离开段一致；连接段与 K-4 冲突（`dFP33_def` 误拒偶数向下连接段） | 一致（B2 定理） | **结构冲突**（A1 定理 + `osc_open_blocks_confirmed_witness`：偶块在线真但确认版永假） | 触边段与连接段均受偶数块翻转影响 |
| `(close, close, close)`（全收笔统一） | 离开段一致；连接段偶发拒绝对净下跌但收笔向上的连接段（`dConnOpenOnly`） | 一致（B2 定理） | **自动一致**（A2 定理：在线真且有后继必过确认版） | 偶数块连接段收笔与净价反向时被拒（`dConnOpenOnly`）；不拒绝平端触边段 |
| `(close, price, price)`（离开收笔 + 几何净价） | 离开段一致；连接段在共端折线下跌趋势中必有净跌连接段（不拒 `dFP33_def` 和 `dConnOpenOnly`）；与 `#2500` 的 `leaveAt`/`consolWindowPair` 读法一致 | 一致（B2 定理） | **不自动一致**（偶块 `price = open ≠ close` 时，仍与按 `s.dir` 判定的确认版冲突，除非确认版同步改读 `price`） | 平端段返回 `none` 静默抑制震荡点（`sameLevel0_osc_flat_9segs`） |
| `(close, noConnDir, close)`（C8 + 触边收笔） | 离开段一致；连接段与 K-4 全跨度 `b` 完全一致 | 一致（B2 定理） | **自动一致**（A2 定理） | 若接自定义读 `i` 的非 K-4 `judge`，C8 不再按方向预筛连接段下标 `i` |
| `(close, noConnDir, price)`（C8 + 触边净价） | 同上 | 一致（B2 定理） | 同 `(close, price, price)`，需同步明确确认版是否改读 `price` | 同上 + 平端震荡点被抑制 |
| `(close, closePrice, closePrice)`（收笔且净价） | 离开段一致；连接段比 `close` 更严，在 `dConnOpenOnly` 拒绝 | 一致（B2 定理） | **自动一致**（因隐含 `readClose`） | 双重否决：平端与 `close ≠ price` 偶块均被拒 |

---

## 六、验收项 6：`F2` 影响分析（`Decomposition.closingDir?` 自由字段问题）

在基线 `f6012b17cb9b1f208b95c1fd444daa80a5776e47` 上，对 `Chan/`、`ChanTest/` 与 `statement-lock.json` 做了全仓静态检索，逐项核实 `F2`（`Chan/Defs/Signal/Phase.lean:66-67` 中 `closingDir? : Nat → Option Dir` 在 `depth ≥ 1` 时仅由调用方自由提供、只有 `closingAtBase` 约束 `depth = 0`）的受影响面。

### 6.1 当前代码精确清点

1. **定义与构造点（共 5 处）**：
   - `Chan/Defs/Signal/Phase.lean:60-67`：`structure Decomposition` 定义 `closingDir?` 与 `closingAtBase`。
   - `Chan/Defs/Signal/Phase.lean:97-114`：`Decomposition.ofTowerStage?`（唯一从 `LevelTower` 派生的官方入口，将 `closingDir?` 绑定为 `t.closingDir? depth`）。
   - `Chan/Proofs/RealEndpoints.lean:493`：定理 `frame_iff` 内直接构造 `let de : Decomposition ℚ := ⟨d, r, xs, [0], l, fun i => xs[i]?.map Seg.dir, by simp⟩`（自由把任意深度 `d` 的 `closingDir?` 填成起笔 `xs[i]?.map Seg.dir`！）。
   - `ChanTest/DynamicsCrossingWitnesses.lean:95,170,527`：`plainDecomp`、`stageC`、`stageT` 三处测试辅助函数直接构造 `Decomposition ℚ`，同样填入 `xs[i]?.map Seg.dir`。
   - `ChanTest/Fm10bChoiceCases.lean`：第 88 行附近直接构造 `Decomposition` 见证（通过 `StageLedger` 组装，不走 `ofTowerStage?`）。
2. **读取与契约引用点（共 3 处）**：
   - `Chan/Defs/Signal/Points.lean:68`：`firstPoint` 读 `d.closingDir? (cut - 1)`。
   - `Chan/Defs/Dynamics/Divergence.lean:216`：`divJudge` 读 `d.closingDir? j`。
   - `Chan/Defs/Dynamics/Divergence.lean:235`：`DivJudgeMirrorEquiv` 显式带一条假设 `(∀ k, d'.closingDir? k = (d.closingDir? k).map Dir.flip)`。
3. **`statement-lock.json` 锁面统计**：
   - 含 `"Chan.Defs.Signal.Decomposition` 前缀的锁项共 **31 条**（含 `Decomposition.closingDir?`、`Decomposition.closingAtBase`、`Decomposition.ofTowerStage?` 及其内部 `_proof_*` / `match_*`）。
   - 若涉及修改 `Seg` 字段，还会波及 `Seg` 及其全部下游锁项；若仅收紧 `Decomposition`，则主要波及上述 31 条及引用 `Decomposition` 构造器的定理。

### 6.2 三种 `F2` 处置方案的精确对比

| 方案 | 具体改法 | 破坏面与需要改动的声明 | 收益与代价 |
|---|---|---|---|
| **方案 F2-A（收紧 `Decomposition`，把塔或底块信息并入结构体）** | 在 `Decomposition` 内保存塔或底层切点来源，将 `closingDir?` 改为派生 `def`，删除 `closingAtBase` 自由字段 | 必须改写 `Phase.lean:60-114`、`RealEndpoints.lean:493`、`DynamicsCrossingWitnesses.lean:95,170,527`、`Fm10bChoiceCases.lean`、`Liveness.lean:60`（`StageReader`）及 `DivJudgeMirrorEquiv`（`Divergence.lean:235`）；刷新全部 31 条 `Decomposition.*` 锁项 | 从类型上杜绝构造 `closingDir?` 伪造分解；但所有「仅凭单层 `xs` 与 `marks` 轻量化构造分解」的测试与 `DivFrame` 证明（如 `RealEndpoints.frame_iff`）都必须补构造整座 `LevelTower`，重构成本最高 |
| **方案 F2-B（把 `closingDir : Dir` 下沉为 `Seg P` 的字段，由 `coarsen` 自动派生）** | 给 `Seg P` 增加 `closingDir : Dir` 字段（底层段等于 `dir`，`BlockRule.coarsen` 填入块末段 `lastSeg.dir`），将 `Decomposition.closingDir?` 改为 `def`：`d.steps[i]?.map Seg.closingDir` | 必须修改 `Seg` 定义、`coarsen`、所有直接构造 `Seg` 的文件（`Order`/`Path`/`Alt`/`Center`/`Level`/`RealEndpoints`/`ChanTest` 等）与 `statement-lock.json` 大面积锁项 | `closingDir` 成为与 `entry`/`exit`（`#2500`）完全平级的段内几何事实，不再需要 `LevelTower` 才能构造诚实的 `Decomposition`，`DivJudgeMirrorEquiv` 的 `closingDir?` 假设自动归并入段级镜像条件；但修改 `Seg` 本身涉及全仓大面积结构升级（类似 `#2500` 规模） |
| **方案 F2-C（保持 `closingDir?` 自由字段不改结构体，在下游定理层显式加前提谓词）** | `Decomposition` 结构体不动；新增只读谓词 `FromTower d`（`∃ t cert, Decomposition.ofTowerStage? t d.depth cert = some d`）或两项更细前提 `ClosingSynced d` + `SeamAlternates d`（`∀ i, i + 1 < d.steps.length → d.closingDir? i = (d.steps[i+1]?.map (·.dir.flip))`） | 零破坏现有声明与 `statement-lock.json`；任何宣称「深度 ≥ 1 塔分解性质」的新定理（如接缝耦合定理 A1/A2/B1/B2、跨读点一致性定理、`LivenessHyp` 性质）必须显式携带 `FromTower d` 或 `SeamAlternates d` 前提 | 近期改动成本为零，不阻断方向读取裁定；但若不强制要求，下游调用方仍可像 `RealEndpoints.lean:493` 一样在 `depth ≥ 1` 处把 `closingDir?` 静默填成起笔方向而不触发编译错误 |

需要特别指出：若本次方向裁定最终在连接段或触边段选用 `readClose`（`d.closingDir?`），则 `F2` 问题的重要性显著上升（因为 `RealEndpoints.lean:493` 与测试辅助函数若继续在 `depth ≥ 1` 处把 `closingDir?` 填为 `Seg.dir`，会在测试层静默退化回起笔读法）；若选用 `readPrice`（`s.priceDir?`），则因为 `#2500` 已将 `entry`/`exit` 直接固化在 `Seg P` 中，`readPrice` 天然不受 `F2` 自由字段伪造的影响（离开段仍受 `F2` 约束）。

---

## 七、验收项 7：与 `#2493`、`#2500`、`#2487` 的关系

基于对三个票面与基线代码中对应实现的核对（`Chan/Proofs/RealEndpoints.lean`、`Chan/Defs/Dynamics/Divergence.lean`、`Chan/Defs/Level/SameLevelSearchLead.lean`、`Chan/Proofs/SameLevelSearchLead.lean`），三者与本票 `#2555` 的交互关系精确如下：

### 7.1 与 `#2493` / `#2500`（真实端点与 `Seg.priceDir?`）的关系

1. **已落地的语义事实**：`#2493` 与 `#2500` 已经把真实起止价 `entry`、`exit` 直接固化到 `Seg P`（由 `BlockRule.coarsen` 自动把块首段 `entry` 与块末段 `exit` 传递到粗段，并由 `tower_allStages_base_endpoints` 证明全塔各层端价恒等于对应基底块首末端价），并在 `Seg` 上引入净价格方向 `Seg.priceDir?`。
2. **主干动力学模块已先一步采用 `priceDir?`**：在基线 `Chan/Defs/Dynamics/Divergence.lean` 中，盘整背驰几何门 `DivGeometry.leaveAt`（第 143-149 行）与 `DivGeometry.consolWindowPair`（第 156-179 行）的文档注释与实现均已明确改读 `s.priceDir? == some side`（且显式写明「平端 `priceDir? = none` 不通过该方向门，不能充当有向离开或反向回拉的见证」）。
3. **本票 `#2555` 的三处读点形成明显割裂**：同一份代码库中，目前存在**三套并存的方向读取标准**：
   - `firstPoint` 离开段与 `divJudge`：读收笔方向 `d.closingDir?`（`#2320` 裁定一、`#2322` K-6）；
   - `DivGeometry.leaveAt` 与 `consolWindowPair`：读净价格方向 `s.priceDir?`（`#2500`）；
   - `firstPoint` 连接段、`oscillationPoint` 触边段、`isConfirmedOscillation*` 后继段、`secondStrength?` 反弹/回试段、`BreakoutRetest` 离开/回试段、`Center.zSegs` 同向筛选、`firstBreakOrExpand?` 回试段：全部仍在读起笔方向 `s.dir`。
4. **对候选评估的直接影响**：若本票在连接段或触边段采纳 `readPrice`（C3），则与 `#2500` 的 `leaveAt`/`consolWindowPair` 取得口径统一且免疫 `F2` 自由字段伪造，但必须直面两项代价：其一，平端块（`entry = exit`）在 3 段奇数块上即可静默抑制震荡点（`sameLevel0_osc_flat_9segs`）；其二，偶数块上 `readPrice` 不与塔接缝交替律绑定（在 `tOscBlock` 与 `tCN_sd_may_f` 上 `price = open ≠ close`），若确认版震荡点继续读 `steps[cut].dir`，仍会出现在线真而确认版永假的裂口。

### 7.2 与 `#2487`（`sameLevelSearchLeadRule` 前导搜索）的关系

1. **为什么 `#2487` 把方向读取问题推上台面**：原本的 `sameLevelRule 0` 每个底层块恒为 3 段奇数块，本报告定理 `sameLevel0_open_eq_close` 已证明在该规则深度 1 上起笔与收笔永不分歧。`#2487` 引入 `sameLevelSearchLeadRule` 允许首核前的前导段并入同一块，在共端折线 `Zigzag` 上由 `Chan.Proofs.SameLevelSearchLead.zigzag_firstSeedFrom_le_succ` 保证首核位置满足 `s ≤ i + 1`，从而每个底层块长只能是 **3 段（奇数）或 4 段（偶数）**。
2. **本报告新证的精确耦合定理（`searchLead_zigzag_len4_price_eq_close`）**：在 `Research2555/Reachability.lean` 中，我们对任意价格载体 `P` 上的共端折线 `z : Zigzag P` 证明了：凡由 `sameLevelSearchLeadRule 0` 切出的 4 段前导偶数块 `[i, i + 4)`（即前 3 段不成核、严格非退化且真实端价等于折线端点），其粗化段 `u` 的净价格方向**必然等于收笔方向，且必然与起笔方向严格相反**（`u.priceDir? = some close ∧ u.priceDir? = some u.dir.flip`）。
3. **几何直觉与直接推论**：前 3 段（如 `U, D, U`）之所以在共端折线上不成核，必然是因为第 3 段的高点仍严格低于第 1 段的起点（`p3 < p0`），于是紧随其后的第 4 段（`D`）必将终点进一步压低至 `p4 < p3 < p0`，导致整块净价方向强制向下（等于第 4 段收笔方向，且与第 1 段起笔方向相反）。因此：
   - 在 `sameLevelSearchLeadRule 0` 的共端折线深度 1 塔上，**`readClose`（C2）与 `readPrice`（C3）在所有 4 段偶数块上恒等**（绝不严格相反，两者只可能在平端 3 段奇数块上因 `price = none` 产生差异），而 **`readOpen`（C1）在每一个 4 段偶数块上都与收笔及净价方向同时相反**！
   - 这解释了为何 `sameLevelSearchLead0_osc_10segs`（以及基线 `Audit2320.reachableOscillation`）呈现 `open = false, close = true, price = true` 的固定三分格局。

---

## 八、幸存候选、淘汰清单、个人倾向（单列）与定理见证总表

### 8.1 逐读点淘汰清单与幸存候选

**一、通用淘汰（两处读点共同淘汰）**：
- **任何平端偏斜读法（以 `readPriceBiasUp` 为代表）**：已被 `readPriceBiasUp_not_mirror` 证伪，违反镜像等变硬门，直接淘汰。

**二、触边段（`oscillationPoint`）**：
- **淘汰或存在已证实结构硬伤的候选**：
  - **C1（`readOpen`，当前主干）**：存在已证结构性自相矛盾（`oscillation_open_blocks_confirmation_on_even` + `osc_open_blocks_confirmed_witness`）：深度 ≥ 1 的偶数触边块上，主干在线版为真时，主干确认版因塔接缝交替律结构性永假；且在 `sameLevelSearchLeadRule 0` 全部 4 段偶数块上与净价、收笔同时相反（`searchLead_zigzag_len4_price_eq_close`）。
  - **C4 / C5 / C7（含 `readOpen` 的合取读法）**：在全部 4 段前导偶数块及一般偶数块上恒返回 `none`，静默丢弃所有偶数触边块，无原文依据。
- **幸存候选（原文未决，均满足镜像等变且可自洽，各有明确权衡）**：
  - **C2（`readClose`）**：深度 0 恒等于主干；与主干离开段、`divJudge` 口径统一；由 `oscillation_close_guarantees_confirmation` 自动与主干确认版震荡点接缝一致；不抑制平端 3 段震荡块；代价是依赖 `F2`（需保证 `closingDir?` 诚实反映收笔），且在 8 段 `earlyTimingPullback` 等极端偶数块上可能出现收笔与净价方向相反（`tCN_sd_may_f`）。
  - **C3（`readPrice`）**：深度 0 在 `Segment.toSeg` 上恒等于主干；与 `#2500` 的 `leaveAt`/`consolWindowPair` 读法一致，天然免疫 `F2`；代价是平端块（含 3 段奇数块）返回 `none` 抑制震荡点（`sameLevel0_osc_flat_9segs`），且若确认版震荡点继续读 `steps[cut].dir` 而不同步改读 `priceDir?`，在 `price = open ≠ close` 的偶数块上仍有在线/确认裂口。
  - **C6（`readClosePrice`，收笔且净价一致）**：同时满足接缝一致与净价同向，但既抑制平端块又抑制 `close ≠ price` 的偶数块，严格度高于其余候选，无原文直接要求双重限制。

**三、连接段（`firstPoint`）**：
- **存在已证实显著缺陷的候选**：
  - **C1（`readOpen`，当前主干）**：在默认九段、`cleanSplitRule`、全部 4 组 `requireEntry` 规范塔上均会将全偶数向下连接段误判为反向而阻断一买（`carryNine_default_and_cleanSplit_firstPoint_33segs`、`carryNine_requireEntry_all4_firstPoint_41segs`）；且与离开段读 `closingDir?` 的同一函数内口径分裂。
  - **C4 / C5 / C6 / C7（两两或三者合取）**：在 `dConnOpenOnly` 或 `dFP33_def` 上均出现额外阻断，且叠加了与 K-4 全跨度 `b` 的张力，无原文要求连接段同时满足多重方向门。
- **幸存候选（原文未决，均满足镜像等变）**：
  - **C8（`firstPointNoConnDir`，去除连接段单段方向门，仅留 `prev.stop < z.start` 与 `judge`）**：唯一与 `#2322` K-4（`divJudge` 按全跨度 `b` 判背驰且忽略连接段下标 `i`）完全一致的方案，亦与缠师第 18 课第 52 行、第 33 课第 24 行「连接段 `b` 可为任意次级别盘整、趋势甚至跳空缺口」的原意最贴合；代价是当调用方传入依赖下标 `i` 的自定义 `judge` 时，不再提供方向预筛。
  - **C3（`readPrice`）**：与 `#2500` 的 `leaveAt`/`consolWindowPair` 统一，免疫 `F2`，且在共端折线下跌趋势中两枢间整体必有净下跌连接段（不误拒 `dFP33_def` 与 `dConnOpenOnly`）；代价是仅对非平端连接段放行，且在多连接段场景下若自定义 `judge` 依赖下标 `i`，仅筛到净价同向的那些段。
  - **C2（`readClose`）**：与离开段及 `divJudge` 共享同一字段 `d.closingDir?`，在 `dFP33_def` 与 `dFP41_*` 上放行；代价是依赖 `F2`，且在 `dConnOpenOnly`（全部连接段收笔向上、但其中有净下跌连接段）上仍会拒绝一买。

### 8.2 研究人个人倾向（仅作参考，不替代裁定）

在明确声明「缠师原博文未在幸存候选间作出区分，以下仅是综合形式化内部一致性的个人工程倾向，并非教义裁定」的前提下：
- **触边段**：倾向 **C2（`readClose`）**（或若决定连同确认版一起迁往 `#2500` 几何方向，则整体评估 C3 `readPrice`），理由是 C2 在不改动确认版定义的条件下即由 `oscillation_close_guarantees_confirmation` 彻底消除偶数块上的在线/确认结构裂口，且不误伤 3 段平端震荡；同时建议配套通过方案 **F2-B**（将 `closingDir` 下沉至 `Seg P`）或 **F2-C**（显式接缝前提）收敛 `F2`。
- **连接段**：倾向 **C8（`firstPointNoConnDir`）** 为第一选择、**C3（`readPrice`）** 为备选。理由是主干 `divJudge` 已按 `#2322` K-4 冻结为全跨度 `b` 比较，保留 `firstPoint` 里的单段连接段方向门只会引入与 K-4 脱节的假阴性（C1 见 `dFP33_def`，C2 见 `dConnOpenOnly`）；若裁定坚持保留连接段单段方向门，则 C3 比 C1/C2 更符合两枢间净位移方向且与 `#2500` 统一。
- **离开段**：强烈建议维持 `#2320` 裁定一的 **`readClose`（`d.closingDir?`）**，不动摇（否则同时破坏 `secondStrength?` 与 `divJudge` 极性，见第 5.2 节发现 B）。

### 8.3 定理、见证与文件总表（全量内核复验记录）

全部文件均以 `-DautoImplicit=false -DwarningAsError=true` 编译通过（退出码 `0`），零 `sorry`，零 `native_decide`，所有 `#print axioms` 仅含标准公理子集（`propext`、`Quot.sound`、可选 `Classical.choice`）。

| 文件 | SHA-256 | 编译命令与退出码 | 包含定理 / 见证清单与一句话声明 |
|---|---|---|---|
| `build/BaselineReachability.lean`（起点复验） | `ed2f594c2877523e5efe84f1d5d67bd568627e9e1358928b623a2cf9856088c0` | `python3 runlean.py build/BaselineReachability.lean`（退出码 `0`） | 基线独审见证 `Audit2320.reachableOscillation` 在当前基线仍成立 |
| `build/BaselineReachableTrend.lean`（起点复验） | `fa6bbd1da30318ce95a234ddb38184cfb154ee02ba599dbd9cb88cd0aec64ad2` | `python3 runlean.py build/BaselineReachableTrend.lean`（退出码 `0`） | 基线独审 86 段见证 `Audit2320.reachableFirstPoint` 在当前基线仍成立 |
| `Research2555/Defs.lean` | `7055f0158346aa72b3a33e324038d79a03a22caff590666924993c7862d8273b` | `python3 runlean.py --olean Research2555/Defs.lean`（退出码 `0`） | `firstPointWith_main_eq`、`oscillationPointWith_main_eq`、`confirmedOscBuyWith_main_eq`、`confirmedOscSellWith_main_eq`、`livenessHypWith_main_iff`：全部参数化候选定义与主干逐点等价 |
| `Research2555/Cases.lean` | `44bd07b1c9a298c767ac919df3448753454072df73a0d66694856b54fc0bf83b` | `python3 runlean.py Research2555/Cases.lean`（退出码 `0`） | `case054_d0_all_agree`、`case054_d1_all_agree`、`case033_d1_all_agree`：原博文 54 课与 33 课数字化实例上全部候选读法完全一致 |
| `Research2555/Structure.lean` | `4ef5a133af41b9e5aeaad62a7239bf7ce4ff9a99cc519fe4f201c71f23971a05` | `python3 runlean.py --olean Research2555/Structure.lean`（退出码 `0`） | 25 条结构定理：7 候选镜像等变定理、`oscillationPointWith_mirror`/`firstPointWith_mirror`/`firstPointNoConnDir_mirror`、`readPriceBiasUp_not_mirror` 淘汰反例；深度 0 关系 `depth0_close_eq_open`/`seg_priceDir?_eq_open_iff`/`segment_toSeg_priceDir?`/`depth0_all_seven_agree_of_aligned`/`depth0_flat_price_ne_open`；塔上充要 `tower_open_close_iff_odd`、接缝交替 `tower_seam_alternates`、7 候选一致域 `tower_all_seven_agree_on_odd_aligned`；奇数块反例 `odd3_zigzag_flat_price_ne_open` 与 `odd5_zigzag_lead_price_opp_open`；精确最短 4 段见证 `shortest4_all_three_distinct`/`shortest4_open_eq_price_ne_close` 及下界 `min_base_len_open_ne_close_block`/`min_base_len_oscillation_open_ne_close` |
| `Research2555/Reachability.lean` | `548254caac09e319b525c5d46d87c9e6948f9ee898782de6731a15dc76a98a89` | `python3 runlean.py --olean Research2555/Reachability.lean`（退出码 `0`） | 12 条可达/不可达定理：`sameLevel0_firstPoint_false`、`sameLevelSearchLead0_firstPoint_false`、`sameLevelSearchLead1_firstPoint_false`、`sameLevel0_open_eq_close`、`noCap_firstPoint_false`（全深度不可达）、`searchLead_zigzag_len4_price_eq_close`（`#2487` 共端折线 4 段块恒有 `price = close = open.flip`）、`sameLevel0_osc_flat_9segs`、`noCap_osc_13segs`、`sameLevelSearchLead0_osc_10segs`、`carryNine_all8_and_cleanSplit_osc_reachable`（全部 8 组 `carryNineRule` + `cleanSplitRule`）、`carryNine_default_and_cleanSplit_firstPoint_33segs`（33 段 3 规则）、`carryNine_requireEntry_all4_firstPoint_41segs`（41 段全部 4 组 `requireEntry`） |
| `Research2555/Consistency.lean` | `d801ba8883b657077abe77332364102c162f360139e283518c1432a15f892e9f` | `python3 runlean.py --olean Research2555/Consistency.lean`（退出码 `0`） | 11 条跨读点一致性定理与见证：`firstPoint_oscillation_disjoint`、`oscillation_buy_sell_disjoint`、`firstPoint_buy_sell_disjoint`、`tower_even_next_open_eq`、`oscillation_open_blocks_confirmation_on_even`、`oscillation_close_guarantees_confirmation`、`firstPoint_leave_open_blocks_rebound_on_even`、`firstPoint_leave_close_guarantees_rebound`、`osc_open_blocks_confirmed_witness`（18 段规范塔）、`conn_open_price_vs_close_witness`（49 段规范塔）、`leave_open_vs_divJudge_polarity_witness`（56 段 `ℚ` 规范塔实接 `divJudge`） |

### 8.4 未核实项显式清单

1. `carryNineRule` 第 7、8 组参数（`⟨.seeded, .afterNine, .mayIncludeFirst, true/false⟩`）在深度 1 **规范塔**（`IsCanonical = true`）上的 `firstPoint` 连接段翻转见证：第 1 层本身已核实途径二 `earlyTimingPullback` 返回 `rank = some 2, preferred = true`，但第 0 层全部子块同时满足 `preferred = true` 的完整规范塔尚未构造完成，故照实记为「未核实」。
2. 深度 `≥ 2`（如深度 2、深度 3）上各块规则的具体最短见证长度：本文第 3 节的通用定理（镜像等变、`tower_open_close_iff_odd`、`tower_seam_alternates`）及第 4 节的 `noCap_firstPoint_false`、第 5 节的全部接缝耦合定理均对任意正深度 `n + 1`（或全深度）成立，但深度 `≥ 2` 的具体构造见证与最短下界未展开穷举，记为「未核实」。
3. 生产引擎 `rust/` 中与本票对应的上层方向读取实现（仅按铁律只读不改，本次研究聚焦 `formal_math` 数学层，未对 `rust/` 做逐行比对，记为「未核实」）。
