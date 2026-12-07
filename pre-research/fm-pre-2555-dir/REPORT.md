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

