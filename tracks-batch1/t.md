# T 轨批次一：具名定理对照表（修订落稿）

**范围**：本表把原典 `docs/chanlun/text/blog/` 正文中带「缠中说禅」前缀的定理、定律、原则、原理、程序，以及另外几条无前缀但自称「定理」的断言，逐条对照到 Lean 声明或 Open 桩。共 33 条（NT-01 至 NT-33）。对应总计划 v3.1 草案（`/home/workspace/fm/FM-MASTER-PLAN-v3-draft.md`）的 D3「今天就能做的纯文本工作」，并按 §3.1 用户范围追溯表、§4.2–§4.4 的题组口径和 D2（扩展层防火墙）、D4（赋格边界）、D5（定价核范围）落位。

**依据与基线**：worktree HEAD `141987ba41`。`formal_math/Chan`、`docs/chanlun` 与 `origin/main` `3e405c318c` 无差异，所引 Lean 行号对 main 同样有效。本稿没有运行 lake、lean、cargo，所有 `Open` 桩与 `theorem` 草图都是 Lean 风格伪代码，**未经类型检查**；引用的现有 Lean 声明名都用 rg 核对过存在。词汇以 `CONTEXT.md` 为准：「重」= ⟨一个标的 S，一个操作级别 ℓ，一份专属筹码 Q⟩（`CONTEXT.md:24`），无专属筹码的短差属主重仓位（`:26`），本仓只做第一利润最大定理那一套（`:27`），重内单向不穿零（`:29`），规模 = 该级别容量（`:30`）。

**本稿是起草 → 两路反方 → 修订的第三步。** 反方甲 = 数学正确性复核（Lean 定义、反例重算）；反方乙 = 原典引文复核（逐字、归属、层级、限定词）。每条末尾的「反方意见的处置」逐项写明采纳、部分采纳或不采纳及理由。

## 0. 记号与通用约定

### 0.1 证据层级与归属

- **[T1]#n**：`formal_math/sources/admit/candidate/tier1_candidate.jsonl` 中 id = n 的条目，且被引字符落在其 `author_spans` 内。名称行准入不等于陈述片段准入，片段外的部分按 [二级] 计。
- **[增补]#n**：`formal_math/sources/admit-supplement/candidate/supplement_candidate.jsonl` 中的条目；verdict 为 reject 的按 [二级]。
- **[二级]**：其余原典行。
- 归属五值：缠师正文 / 缠师答疑回复 / 缠师课间与解盘 / 网友提问 / 编者注、娇注、附录、转载。后两类只登记，不作原文。
- 「课号:行号」只认博文正本；正文与答疑以各课「---------↑正文---------」分界行区分。

### 0.2 标签

U（对一切满足 `InterfaceLaws` 的规则成立）/ R(rule)（逐规则判定）/ M(model)（依赖度量或收益模型）/ N（不涉块规则）/ H（带命名假设）。「定义级」指结论只是定义展开或接口律的逆否，PR 中只能作别名，不能当作原典定理的证明。

### 0.3 全表共用的载体（修订新增，回应反方甲的载体类异议）

```lean
-- 伪代码，未经类型检查
variable (pol : CenterPolicy) (r : BlockRule) (dir : CoarseDirPolicy) (base : AltSeq ℚ)
variable (recipe : ForceRecipe) (mode : ForceCompareMode)

-- (a) 账本只从证书化分解读出：Stage 只有 items/raw，没有 ledger（Tower.lean:14）
def Dec (m o : Nat) : Option (Decomposition ℚ) := ChanLab.Signal.decompAtDepth? pol r dir m o base   -- Certifier.lean:739

-- (b) 力度判定固定为同一族，前提与结论共用；不写 ∃ judge（StrengthJudge 是任意函数，Points.lean:15）
def J (h : List ℚ) : StrengthJudge ℚ := Chan.Defs.Dynamics.divJudge recipe mode h               -- Divergence.lean:223

-- (c) 跨层坐标：第 m 层 steps 下标 k 的底层坐标取 stage m 的 raw（m = 0 时 raw = range）
def coordAt (t : LevelTower r dir base) (m k : Nat) : Option Nat := (stageAt t m).raw[k]?

-- (d) 一卖/一买「形状」：firstPoint 的全部结构合取项（两枢、z.stop < cut、prev.stop < z.start、
--     收笔方向、firstExit、存在连接段），去掉 judge 合取项。只做结构版时标 R，不标 M。
def firstShape (d : Decomposition ℚ) (side : Dir) (k : Nat) : Bool := …

-- (e) 某级别信号（三类，side 为买或卖方向）
def SignalAt (h) (m p : Nat) (side : Dir) : Prop :=
  ∃ o d k, Dec pol r dir base m o = some d ∧ coordAt t m k = some p ∧
    (firstPoint d (J h) side k ∨ (secondStrength? d (J h) side k).isSome ∨ thirdPoint d side k)

-- (f) 「更大级别中枢产生」的两种不等价读法（NT-12、NT-13、NT-22 共用，不得混用）
def BlockUpgradeAt (n i j : Nat) : Prop := 第 n 层块 [i, j) 由规则的升级档给出
   -- carryNine：carryClass = some 1（九段封顶 nineEnd? 或途径二 earlyTimingPullback）；noCap：途径二并块
def UpperSeedAt (t) (n : Nat) : Prop := ∃ i, CanSeedCenter (stageAt t (n+1)).items i = true
```

### 0.4 搜索规模下界（修订新增）

`firstPoint` 要求 `8 ≤ cut`（`SignalBasics.lean:278`），`isSecondBuy` 要求 cut−2 处有一买（`:360`），`thirdGeometry` 要求 `cut ≥ 2`。由 `MinThree`，第 m 层一段至少含 3^m 个底层段。所以第 1 层的一类信号至少要约 24–30 个底层段，carryNine 块通常长于 3 段，下界更大。凡涉及第 1 层信号的搜索，一律先用 sm.py 找第 1 层一买或趋势块，再向后延伸，不设「≤ 20 段」一类的上界。

## 1. 总览表

| 编号 | 名称 | 正本 | 标签 | 预期结论（修订后） | Lean 现状 |
|---|---|---|---|---|---|
| NT-01 | 基本原理一 | 017:22 | U＋H，按规则分列 | 无假设「已开始终完成」版：可否证；带活性 noCap：可否证（预期）；带活性 carryNine：未决 | 只有命名假设与规格 |
| NT-02 | 基本原理二 | 017:52 | 定义级＋U（账本版） | 别名已证；账本版可证（预期） | 已有，缺承重别名 |
| NT-03 | 分解定理一 | 017:56 | R(rule)＋pol | carryNine：可否证（预期，途径二块）；规则丙深度 0：可证；其余未决 | 部分 |
| NT-04 | 分解定理二 | 017:58 | U（经 LawSeeded），定义级桥接 | 可证 | 实例已证，缺桥接 |
| NT-05 | 同级别分解唯一性 | 038:18 | R(sameLevelRule d sub) | 局部规范唯一：已证；穷尽合法唯一 d = 0：可证；起点覆盖存在性：可否证 | 局部规范已证 |
| NT-06 | 买点定律（买卖点定律一） | 014:34（结构口径取 017:66） | R＋M(J) | 严格次级版：可否证（预期）；某级版：未决 | 无跨级声明 |
| NT-07 | 趋势转折定律 | 017:70 | R＋M(J) | 未决 | 无 |
| NT-08 | 中枢定理一 | 018:50 | N | 弱版可证 | 无直接声明 |
| NT-09 | 中枢定理二 | 018:56 | N（弱版）；R＋pol（跨界版） | 弱版可证；跨界版按 pol 分列 | 无直接声明 |
| NT-10 | 中枢定理三 | 018:64 | 定义采纳＋R | 组合三分：非同级别规则下未决；规则丙为框架外分离 | 当且仅当已作定义 |
| NT-11 | 级别延续定理一 | 020:40 | 定义级＋（在线版）R | 逆否版可证；在线版未决 | 无 |
| NT-12 | 级别延续定理二 | 020:44 | R(rule)，两谓词分列 | 均未决；carryNine 块升级读法与字面读法分离（非否证） | 规则甲落地 |
| NT-13 | 中枢中心定理一 | 020:56 | U＋H | 有限时间加强版：可否证；含「延续」字面版：未决 | 前半句已作定义 |
| NT-14 | 中枢中心定理二 | 020:58 | 定义级（审计层，Int） | 严格无缺口边界：可证（预期） | 趋势判定已作定义 |
| NT-15 | 第三类买卖点定理 | 020:60 | 定义级 | 可证 | 已作定义 |
| NT-16 | 买卖点完备性定理 | 021:62 | M＋H | 无假设模态版：空真；021:22 的反向「三类点必然安全」：可否证；带 H：未决 | 无 |
| NT-17 | 升跌完备性定理 | 021:66 | R＋M(J) | 排除塔起点与末端后：未决 | 单层读法已否证 |
| NT-18 | 背驰-买卖点定理 | 024:18 | M＋H | 前半句：未决；本层一类点源自背驰：已证；回拉/逆转幅度：无假设可否证 | 部分 |
| NT-19 | 精确大转折点寻找程序定理 | 027:44 | M | 本级背驰转折：未决；小转大：可否证 | 存在性 Prop 已立 |
| NT-20 | 背驰-转折定理 | 029:16 | M＋H | 无假设：可否证（预期）；带 H：未决 | 无三分定理 |
| NT-21 | 买卖点级别定理 | 035:34 | R＋M(J) | 未决 | 无 |
| NT-22 | 走势类型分解原则 | 043:44 | R(rule) | 非升级块：未决；规则丙目标深度：平凡成立 | 无 |
| NT-23 | 小背驰-大转折定理 | 044:24/26 | R＋M | 必要性：未决；非充分性：未决（预期可证，见证待构造） | 必要条件写进定义 |
| NT-24 | 第一利润最大定理 | 049:58 | M＋R，Fund 组 | 逐路径版：可否证（反例不依赖三卖）；带命名假设版：未决 | 无 |
| NT-25 | 第二利润最大定理 | 049:72 | M＋R，**X 组** | 逐路径版：可否证 | 无 |
| NT-26 | 线段分解定理 | 065:50 | R(SegRuleConfig) | 第三款：可证（预期）；第二款延拓版：未决 | 第一款已作定义 |
| NT-27 | 笔定理 | 091:28 | N（按笔规则参数化） | 修正版已证；在线读数与事后/091:34 文法一致：可否证（预期） | 已裁定 |
| NT-28 | 「最重要的定理」（自相似） | 081:58 | N（元断言）＋已证内核 | 元断言不形式化；级别移位内核已证（restart 定理） | 内核已证 |
| NT-29 | 唯一分解定理 | 101:56 | R | 局部规范唯一：已证；「a0 随意」：平凡；一切合法唯一：同 NT-05 | 已证 |
| NT-30 | MACD 定律 | 015:932（答疑区） | M | 第一款：可否证（预期）；第二款：未决 | 无 |
| NT-31 | 转折性上涨定律 | 016:354（答疑区） | R＋H | 正向：未决（待定义）；逆向无假设：可否证 | 无 |
| NT-32 | 盘整高低点定律（出处推断） | 016:578 → 018:58 | N | 二分：可证（平凡）；频率：Open-empirical | 无 |
| NT-33 | 短差程序 | 014:42 | R＋N | 仓位不变量：可证；按费用模型的成本条件：可证 | 无 |

---

## 2. 逐条陈述

### NT-01 缠中说禅技术分析基本原理一

**原典依据**

- 正本 017:22（缠师正文，分界 017:98 之前；[T1]#133，片段 0–32）：「“缠中说禅技术分析基本原理一”：任何级别的任何走势类型终要完成。」同行后句「后面一句用更简练的话，就是“走势终完美”」在片段外，[二级]，列入准入清单。
- 推导链：017:14（缠师正文；[T1]#132，片段 37–77）：「以上结论，不是从天而降的，而是从无数图形的分析实践中总结出来的」。这里「以上结论」指同行前半句的二分「任何级别的所有走势，都能分解成趋势与盘整两类，而趋势又分为上涨与下跌两类」（片段外，[二级]）。原理一由 017:20（缠师正文，[二级]）「由上可得到：」引出；017:24（缠师正文；[增补]#1608）：「这个原理的重要性在于把实践中总结出来的、很难实用的、静态的“所有级别的走势都能分解成趋势与盘整”，转化成动态的、可以实用的“走势类型终要完成”」。所以原理一是**由经验性二分推出的动态版本**，不是原理一本身来自经验。
- 首出：016:988/990（缠师答疑回复，分界 016:80 之后，[二级]）：「告诉各位一个最基本的缠中说禅原理：」「对于任何级别的图形，趋势与盘整都是要完成的。」正文重述 018:30（未准入，[二级]）。
- 延伸可至无穷：018:40（缠师正文；[T1]#193，片段 24–142）：「…但这可以不结束，可以不断延伸下去，不断围绕这缠中说禅中枢上上下下地延伸下去直到无穷都是可以的。」
- 别称：019:914「用走势类型必须完整的定理」、019:1112「明白走势必完美的定理」（答疑区，[二级]）。
- 「走势必完美」的三种读法并列登记（B-24 已拆分）：活性读法（本条）；结构读法 022:686（缠师答疑回复，分界 022:50 之后，[二级]，见 NT-02）；唯一分解读法 101:52（缠师正文，[T1]#1444，见 NT-29）。

**载体与命题草图**

```lean
-- 抽取器固定为主线分型–笔–段抽取 ex₀（或量化为 ∃ ex）；活性假设用 StageReader 载体，与 ex 不混用
variable (rd : StageReader ℚ r)
/-- t 时刻第 n 层有一个已开始、未完成、且至少已含一枢的尾部走势类型，起点为 c -/
def StartedAt (x : InfPath ℚ) (n t c : Nat) : Prop := …   -- 读 rd n (prefixOf x (t+1)) 的末切点 c 之后的尾部
def CompletesFrom (x : InfPath ℚ) (n t c : Nat) : Prop :=
  ∃ t' ≥ t, 第 n 层在 prefixOf x (t'+1) 上出现以 c 为起点的完成块
Open principleOne_started : InterfaceLaws r → ∀ x n t c, StartedAt x n t c → CompletesFrom x n t c
Open principleOne_live (d bnd : Nat) : InterfaceLaws r → LivenessHyp r rd d bnd x →
  ∀ n t c, StartedAt x n t c → CompletesFrom x n t c          -- 按规则分列
-- 加强式（只作登记，不是原文）：每个 t 之后都有新完成块开始
def principleOne_everyT : Prop := ∀ x n t, 1 ≤ n → ∃ t' ≥ t, ∃ b, 第 n 层在 prefixOf x t' 上的完成块 ∧ b 起于 t 之后
-- 引理（修订新增）：Zigzag 上任意 4 个相邻交替段必含成核窗口
theorem zigzag_four_has_seed : 端点 p₀..p₄ 交替 → CanSeedCenter xs 0 ∨ CanSeedCenter xs 1
```

**标签**：U（无假设版）；H＋R（带活性版按规则分列）。

**预期结论**

- `principleOne_started`（无假设）：可否证，对任何规则成立。
- `principleOne_everyT`（加强式）：可否证，只登记为「加强式的否证」，不记为原文被否证。
- `principleOne_live`，noCapRule：可否证（预期）。
- `principleOne_live`，carryNineRule：未决。第 0 层预期可证，第 n ≥ 1 层未决。

**证明思路与最小反例**

- `principleOne_started` 的反例：第 n 层一枢形成后，x 从此恒为常值。没有新分型、新段，尾部永不完成。
- `principleOne_everyT` 的反例：固定 ex₀，取 x t = t（严格单调）。ex₀ 至多给出 1 段，任何层都没有成核窗口。
- noCap 带活性的反例：底层 Zigzag 0,10,1,9,0,10,1,9,…（周期 4）。各段区间 [0,10]、[1,10]、[1,9]、[0,9]、… 都与核 [1,9] 相交，永不越核。`completesUncapped` 用 `firstOnlineBreakOrExpand?`，没有越核段就永不完成；`nocap_interfaceLaws`（InterfaceLaws.lean:1842）保证它满足接口律。若取 rd 使深度 0 的段就是相邻转折点，则深度 0 的 `LivenessHyp` 显然可满足。018:40 正允许这种「延伸下去直到无穷」。
- carryNine 第 0 层的证明思路：
  1. 设端点 p₀<p₁>p₂<p₃>p₄。若 p₀ ≤ p₃，则窗口 0–2 的公共交 [max(p₀,p₂), min(p₁,p₃)] 非空；否则窗口 1–3 的公共交 [max(p₂,p₄), p₃] 非空。所以 `zigzag_four_has_seed` 成立。
  2. 有了种子 seed，`carryClass` 在 cap = seed+9 处必给出 `some 1` 或 `some 0`（CarryNine.lean 的 cap 分支），块必然闭合。
  3. 剩下的是局部规范选择与确认时刻，可证性待核。
  4. 第 n ≥ 1 层还依赖上层段列是否交替（`realized_stage_seam`）以及凸包区间上的成核，未决。

**反方意见的处置**

- 甲(1)「ex 是任意函数，单调路径可被抽成任意段列」：采纳。无条件反例固定 ex₀，或改为 ∃ ex。
- 甲(2)「noCap 带 H 版可用永久震荡否证」：采纳。按规则分列，并附 018:40 原文。
- 甲(3)「『未必有三段共交』在 Zigzag 上不成立」：采纳。删去该说法，改写为 `zigzag_four_has_seed` 引理。
- 甲(4)「∀ t 空绑定、载体不一致、startTime 未定义」：采纳。删去空绑定，统一用 StageReader，以 StartedAt/CompletesFrom 取代 startTime。
- 乙(1)「017:14 被误读为原理来自经验」：采纳。依据改为「由经验性二分推出（017:20、017:24）」。
- 乙(2)「CompletesAfter 比原文强」：采纳。主桩改为「已开始的终将完成」，x t = t 降为加强式否证。
- 乙(3)「并列登记 022:686、101:52 两种读法」：采纳。

---

### NT-02 缠中说禅技术分析基本原理二

**原典依据**

- 正本 017:52（缠师正文；[T1]#141，全行）：「“缠中说禅技术分析基本原理二”：任何级别任何完成的走势类型，必然包含一个以上的缠中说禅走势中枢。」汉语「一个以上」含 1。
- 正文重述 018:32（未准入，[二级]）。019:176 为网友转贴，不作原文。
- 等价表述 022:686（缠师答疑回复，分界 022:50 之后，[二级]，逐字照录，含衍字「趋」）：「走势必完美意味着，任何一个走势图形的完成，必须包含三个以上的次级别趋走势类型。这和“任何的走势类型必须至少包含一个该级别的中枢”是等价的。」同行前句「还有，走势必完美和什么两个中枢毫无关系」。这一行同时交叉登记到 NT-01。

**载体与命题草图**

```lean
-- 定义级别名（承重名）
theorem principleTwo_block {xs : List (Seg P)} (b : Finished xs) :
    (classifyTrend b).isSome → b.centers ≠ [] := by
  intro h hc; simp [classifyTrend, hc] at h
-- 规则级：LawSeeded 的直接展开
theorem principleTwo_rule (hs : LawSeeded r) {A} [LinearOrder A] {k} {xs : List (Seg A)} {past i j} :
    (r.rank k xs past i j).isSome → ∃ n, i ≤ n ∧ n + 3 ≤ j ∧ CanSeedCenter xs n = true := by
  intro h; obtain ⟨h3, hany⟩ := hs k xs past i j h
  obtain ⟨m, hm, hc⟩ := List.any_eq_true.mp hany; exact ⟨i + m, by omega, by simp at hm; omega, hc⟩
-- 有内容的账本版（修订新增，供 NT-03 使用）
theorem principleTwo_ledger (hs : LawSeeded r) (hd : Dec pol r dir base n o = some d) :
    ∀ b ∈ d.ledger.completed, b.centers ≠ []
```

**标签**：`principleTwo_block`、`principleTwo_rule` 为定义级；`principleTwo_ledger` 为 U。

**预期结论**：前两条已证，只需起别名。`principleTwo_ledger` 可证（预期）。

**证明思路**（账本版）

1. 账本块的 [first, stop) 是该层一对合法切点（StageLedger 的 respectsCuts 加上塔的合法性），所以 rank 有值。
2. 由 `LawSeeded` 得到 i ≤ n、n+3 ≤ j 的成核窗口 n。
3. `Finished.accounted` 在 n 处给出覆盖它的中枢，从而 centers ≠ []。

需要核对的一步是：StageLedger 的块边界是否必与 rank 合法的切点对一致。若只约束「不跨切点」，就要补一条对齐引理。

**反方意见的处置**

- 甲「定义展开，应标别名；缺有内容的版本」：采纳。标为定义级，并补 `principleTwo_ledger`。
- 乙「022:686 不逐字、缺归属」：采纳。已改为逐字引用，并标缠师答疑回复、[二级]。

---

### NT-03 缠中说禅走势分解定理一

**原典依据**

- 正本 017:56（缠师正文；[T1]#142，全行）：「“缠中说禅走势分解定理一”：任何级别的任何走势，都可以分解成同级别“盘整”、“下跌”与“上涨”三种走势类型的连接。」
- 重述：018:34（正文，未准入，[二级]）；035:28（缠师正文；[T1]#627 只覆盖片段 0–28，定理一引述在片段外，[二级]）：「根据“缠中说禅走势分解定理一”，任何级别的任何走势，都可以分解成同级别“盘整”、“下跌”与“上涨”三种走势类型的连接，那么就意味着，按某种级别去操作，就等于永远只处理三种同一级别的走势类型及其连接。」
- 缠师答疑 027:812（[二级]）：「上涨、下跌当然都是趋势。至于同级别，就是有相同的中枢。」
- 035:24 改挂 NT-04（见处置）。
- 089:30（缠师正文；[T1]#1348）：「首先，根据走势分解的基本定理，就知道，其后的行情发展，一定是一个超1分钟级别的走势。」前文是「这次从6004点开始的1分钟级别下跌背驰后，就进入中阴时段」（片段外，[二级]）。所指不确定，可能是分解定理一、分解定理二或背驰-转折定理（029:16），交独审裁定，不直接并入本条。

**载体与命题草图**

```lean
Open decompOne_allTyped (pol : CenterPolicy) (r : BlockRule) (dir : CoarseDirPolicy) : Prop :=
  ∀ base n o d, Dec pol r dir base n o = some d → ∀ b ∈ d.ledger.completed, (classifyTrend b).isSome
```

**标签**：R(rule)，并依赖 CenterPolicy。

**预期结论**

- carryNineRule .default（maxExt 口径）：可否证（预期）。途径二（`earlyTimingPullback` ⇒ `carryClass = some 1`，CarryNine.lean:115 起）的块 [i, j) 同时登记前枢 z 和以 j 结尾的后枢 next，且 `expandsWith z next = true`。由 `classifyTrend_eq_none_of_adjacent_expandsWith`（TrendTypeBasics.lean:881）得 classifyTrend = none。
- noCapRule：途径二也把前后两枢并进同一块，预期同样可否证，待核。
- sameLevelRule 0 的深度 0：每块恰为 3 段单枢，都是盘整，可证。
- cleanSplitRule：未决。

**证明思路与最小反例**

- 搜索判据直接用 `classifyTrend` 求值，不只查 expansion。无类型的情形有四种：
  1. centers = []：若 `principleTwo_ledger` 成立则排除；
  2. 相邻枢 relPos = coresOverlap；
  3. 方向混杂，先 gapUp 后 gapDown；
  4. expansionUp / expansionDown。
- 反例形状：前枢成核，离开，后枢与前枢核分离而 zZone 相交，两枢各不超过 9 段。在 carryNine_default 下用 sm.py 枚举不超过 15 段的 Zigzag。
- 与 §4.1 的「分解定理一的塔对齐版（TT1）」关系：本桩的否证正说明「同级别走势类型连接」要在 D1 新层（`trendTypeRule`）上重述。

**反方意见的处置**

- 甲(1)「方向判反，途径二块正是无类型块」：采纳。carryNine 改为可否证（预期）。
- 甲(2)「判据不全」：采纳。改为直接求值 classifyTrend。
- 甲(3)「Stage 无 ledger，缺 pol」：采纳。改为 `decompAtDepth? pol …`。
- 甲、乙「035:24 是误命中的说法自相矛盾」：采纳。035:24 字面说的就是「这分解定理」，指定理二，只挂 NT-04，删去「误命中」说法。
- 乙「089:30 直接并入缺论证」：采纳。改登为所指不确定、交独审。

---

### NT-04 缠中说禅走势分解定理二

**原典依据**

- 正本 017:58（缠师正文；名称前缀不在准入片段内，[二级]；陈述为 [T1]#176，片段 14–44）：「“缠中说禅走势分解定理二“：任何级别的任何走势类型，都至少由三段以上次级别走势类型构成。」引号不配对，照录原文。
- 重述：018:36（[增补]#1612）。
- 035:22（缠师正文）：[T1]#624 覆盖片段 0–136，含 a+B+b 非同级别分解一例；定理二名称句和「由于中枢里至少有三段次级别走势类型，所以就有了…」在片段外，[二级]。
- 035:24（缠师正文）：片段 0–40 的「估计很多人怎么都看不出为什么这分解定理一定成立」在片段外，[二级]；[T1]#625（片段 40–159）：「…显然（ a+ B1）、B2、（B3+b）都是5分钟走势类型，这就是该分解定理所说的东西。」

**载体与命题草图**

```lean
theorem minThree_of_lawSeeded {r : BlockRule.{u}} (hs : LawSeeded r) : MinThree r := by
  intro A _ k xs past i j sc h
  exact (hs k xs past i j (by simp [h])).1
```

现有实例：`carry_minThree`（CanonicalTowerExistence.lean:41）、`nocap_minThree`（CanonicalTowerBase.lean:741）、`sameLevel_minThree`（:773）、`cleanSplit_minThree`（CleanSplitBase.lean:536）、`sameLevelSearchLead_minThree`（SameLevelSearchLead.lean:313）；块级 `classifyTrend_isSome_imp_len_ge_three`（TrendTypeBasics.lean:753）。

**标签**：U（经 LawSeeded），定义级桥接；各规则实例为 R。

**预期结论**：可证。

**证明思路**：`LawSeeded` 的第一个合取项就是 i + 3 ≤ j。035:22 原文明说非同级别分解中可以出现「2个1分钟走势类型和3个5分钟走势类型的连接」，要「拆散重分」才满足定理二，所以定理二只在同级别（次级别）重分的读法下成立；规范塔的层间关系正是这种读法。

**反方意见的处置**：甲、乙关于 035:24 归属的意见采纳（见 NT-03）。本条没有数学异议。

---

### NT-05 同级别分解唯一性（引「缠中说禅走势分解定理」）

**原典依据**

- 正本 038:18（缠师正文，分界 038:44 之前；[T1]#661，片段 252–323）：「所谓同级别分解，就是把所有走势按一固定级别的走势类型进行分解。根据“缠中说禅走势分解定理”，同级别分解具有唯一性，不存在任何含糊乱分解的可能。」
- 同行 [T1]#660：「显然，一个好的分解，其分解规则下，必须保证分解的唯一性，否则这种分解就绝对不可能是好的分解。」
- 同行片段外（[二级]）：「但对已完成走势类型连接进行相应的分解」。这句限定了对象是已完成的走势类型连接。
- 038:22（缠师正文；[T1]#662，片段 57–128）：「注意，在这种同级别的分解中，是不需要中枢延伸或扩展的概念的，对30分钟来说，只要5分钟级别的三段上下上或下上下类型有价格区间的重合就构成中枢。」同行后半句（片段外，[二级]）：「在这种分解中，是允许盘整+盘整情况的。注意，以前说不允许“盘整+盘整”是在非同级别分解方式下的」。
- 038:24（[增补]#1637）：「只要不违反连接的结合律以及分解的唯一性，就是允许的」。
- 038:26（[T1]#663，片段 94–227）：「…可以制定出这样的同级别分解规则：在某级别中，不定义中枢延伸，允许该级别上的盘整+盘整连接；与此同时，规定该级别以下的所有级别，都允许中枢延伸，不允许盘整+盘整连接」。
- 054:46（缠师正文；[T1]#873）：「这就是反复强调的分解多样性的好处，一般来说，对于具体操作，一定要选择当下有明确意义的分解…所有的分解必须符合分解的原则」。这是中枢视角（非同级别）的多样性，只作旁证，不用来反驳 038:18。

**载体与命题草图**

```lean
-- 已证（局部规范）
example (hs : DeterministicRule sub) (hm : MinThree sub) :
    LocalCanonicalUnique (sameLevelRule d sub) dir base :=
  localCanonical_exists_unique (sameLevel_det d sub hs) (sameLevel_minThree d sub hm (A := P))
-- 穷尽：每层末切点之后 r 不再成块（与 IsLocalCanonical 的尾条件同口径）
def Exhaustive (t : LevelTower r dir base) : Prop := ∀ ℓ < t.cuts.length, 第 ℓ 层末切点起 r.rank ℓ … = none 对一切 j
Open sameLevel_uniqueAmongExhaustive (d sub) : ∀ base (t₁ t₂ : LevelTower (sameLevelRule d sub) dir base),
  ValidDecomp t₁ = true → ValidDecomp t₂ = true → Exhaustive t₁ → Exhaustive t₂ → t₁.sameCuts t₂
-- 起点覆盖：038:18「把所有走势」分解
Open sameLevel_coversFromStart (d sub) : ∀ base, base.items.length ≥ 3 →
  ∃ t, ValidDecomp t = true ∧ Exhaustive t ∧ 第 d 层至少有一个完成块
```

**标签**：R(sameLevelRule d sub)。

**预期结论**

- 局部规范塔唯一：已证。
- `sameLevel_uniqueAmongExhaustive`：d = 0 时可证；d ≥ 1 时非唯一性只可能来自 sub，按 sub 分列（如 sub = carryNine 时合法分解本就不唯一，B-4）。
- `sameLevel_coversFromStart`：可否证。

**证明思路与最小反例**

- d = 0 唯一：深度 0 的 rank 要求 `j == i+3` 且成核（SameLevel.lean:16），行又锚定在 0（`anchoredZero`），所以任何合法行都是 [0,3,6,…] 的前缀；深度 ≥ 1 时 rank = none。加上穷尽条件，行必是极大前缀，从而唯一。草稿设想的「起切点不同的两种合法切法」在此不可能出现。
- 覆盖反例：Zigzag 端点 0,10,−5,−1。三段区间 [0,10]、[−5,10]、[−5,−1] 的公共交为 [0,−1]，是空集，窗口 0 不成核。锚定 0 的塔因此是空塔，局部规范唯一性成立却是空的。这与 §3.1 (i)「规则丙下同级别分解存在且唯一」的「存在」读法不一致，须登记：要么接受「从首个成核点起分解」并改写锚定，要么挂定义票。

**反方意见的处置**

- 甲(1)「『一切合法』会被空塔、截断塔平凡否证」：采纳。改为穷尽版。
- 甲(2)「预测的反例形状不可能出现，穷尽版对 d = 0 可证」：采纳。
- 甲(3)「锚定 0 使存在性落空，应登记」：采纳。另立 `sameLevel_coversFromStart`。
- 乙(1)「054:58 不是同级别分解的第二实例」：采纳。删去 054:58，改登 054:46 为中枢视角多样性旁证。
- 乙(2)「起点不同等于分解了不同走势」：采纳。在锚定 0 的塔里起点自动相同，同覆盖由 Exhaustive 保证；并注明本桩检验的是 ValidDecomp 谓词的宽窄，不是 038:18 的否证目标。

---

### NT-06 缠中说禅买点定律（买卖点定律一）

**原典依据**

- 正本 014:34（缠师正文，分界 014:62 之前；[T1]#42，片段 171–206）：「缠中说禅买点定律：大级别的第二类买点由次一级别相应走势的第一类买点构成」。
- 同行 [T1]#43（片段 353–383）：「有了这个缠中说禅买点定律，所有的买点都可以归结到第一类买点。」
- 同行片段外（[二级]）：「这时候就要降低K线级别，从日线图上寻找最佳买点」「例如，周线上的第二类买点由日线上相应走势的第一类买点构成」。所以 014:34 的「次一级别」是 **K 线周期**（周线 → 日线），不是结构层级。同行括注（版权声明）是缠师自注，不在准入片段内。
- 结构口径的重述：017:66（[T1]#147）：「“缠中说禅买卖点定律一”：任何级别的第二类买卖点都由次级别相应走势的第一类买点构成。」卖侧只写「第一类买点」，B-42 登记为笔误。017:64（正文，未准入）为引出句；014:54（正文，未准入）异写作「缠中说缠买点定律」。
- 缠师答疑（[二级]）：029:92「所有买点，归根结底都是第一类买点，要找第二、三类，其精确的，都要下次级别以下找第一类。」037:263「所有买卖点，归根结底都是第一类买卖点，只是级别不同而已。」037:255 是网友转引，不作原文。
- 060:50（[T1]#956）：「严格来说，盘整背驰无所谓第一类买点，只是这样来类比」。
- **形式化对象取 017:66 的结构口径**；014:34 作为首出和 K 线周期版本并列登记，「K 线周期 ≠ 塔深」的差异写入条目。

**载体与命题草图**

```lean
def SecondBuyAt (h) (n k : Nat) : Prop := ∃ o d, Dec pol r dir base n o = some d ∧ isSecondBuy d (J h) k = true
def FirstBuyAtCoord (h) (m p : Nat) : Prop :=
  ∃ o d k', Dec pol r dir base m o = some d ∧ coordAt t m k' = some p ∧ isFirstBuy d (J h) k' = true
Open buyPointLaw1_strict : InterfaceLaws r → ∀ n ≥ 1, ∀ k p,
  SecondBuyAt h n k → coordAt t n k = some p → FirstBuyAtCoord h (n-1) p
Open buyPointLaw1_someLevel : InterfaceLaws r → ∀ n ≥ 1, ∀ k p,
  SecondBuyAt h n k → coordAt t n k = some p → ∃ m < n, FirstBuyAtCoord h m p
-- 结构版（不含度量，标 R）：两侧都把 isFirstBuy 换成 firstShape d .up
Open buyPointLaw1_shape_strict / buyPointLaw1_shape_someLevel
```

**标签**：带 J 的两条为 R＋M(J)；shape 两条为 R。

**预期结论**：strict 版可否证（预期）；someLevel 版未决；shape 版同上。

**证明思路与最小反例**

- strict 版的反例方向：第 1 层二买的回试段（第 1 层第 k−1 段）来自第 0 层一个单枢盘整块。第 0 层以 p 结尾的块 classifyTrend = consolidation，firstPoint 要求下跌趋势块，在 p 处恒假。
- 规模：第 1 层二买要求第 1 层 cut − 2 ≥ 8，即至少 10 个第 1 层段，至少 30 个底层段（carryNine 更多）。分两步搜：先用 sm.py 找第 1 层一买，再向后延伸找二买。

**反方意见的处置**

- 甲「∃ judge 架空度量层」：采纳。改用固定的 `J h = divJudge recipe mode h`，前提与结论共用；另设 shape 版，标 R。
- 甲「20 段上界不足、coordAt 错位」：采纳。规模按 §0.4 重算，coordAt 用 `(stageAt t m).raw[k]?`。
- 乙「014:34 是 K 线周期口径」：采纳。形式化对象注明为 017:66 结构口径，两者差异并列登记。

---

### NT-07 缠中说禅趋势转折定律

**原典依据**

- 正本 017:70（缠师正文；[T1]#148，全行）：「“缠中说禅趋势转折定律”：任何级别的上涨转折都是由某级别的第一类卖点构成的；任何的下跌转折都是由某级别的第一类买点构成的。」
- 首出 015:170（答疑区缠师独立帖，分界 015:48 之后，[二级]，异写「缠中说缠定理」）：「公告一条缠中说缠定理,任何的上涨转折都是由某级别的第一类卖点构成的;任何的下跌转折都是由某级别的第一类买点构成的.」
- 015:172「(注：注意这里趋势的定义和1买的定义，和后期的不同）」是编者注（前稿误写作「娇注」），不作原文。它所指出的「早期趋势与一买口径和后期不同」照登为口径差异：本条按 017:70 和主线 `firstPoint` 口径形式化。
- 旁证 102:38（[T1]#1458）：「任何高级别的改变都必须先从低级别开始」。
- 「某级别」无上下界（FM-09 A-1 #9）。

**载体与命题草图**

```lean
def UpTurnAt (n p : Nat) : Prop := ∃ o d a b, Dec pol r dir base n o = some d ∧ a ∈ d.ledger.completed ∧
  b ∈ d.ledger.completed ∧ a.stop = b.first ∧ classifyTrend a = some .uptrend ∧
  classifyTrend b ≠ some .uptrend ∧ coordAt t n a.stop = some p
def FirstSellShapeAt (m p : Nat) : Prop :=
  ∃ o d k, Dec pol r dir base m o = some d ∧ coordAt t m k = some p ∧ firstShape d .down k = true
-- 结构版（有内容：m = n 时也比 uptrend 块多出 z.stop < cut、连接段、firstExit 等合取项）
Open trendTurnLaw_shape : UpTurnAt n p → ∃ m, FirstSellShapeAt m p
Open trendTurnLaw_shape_lower : UpTurnAt n p → ∃ m < n, FirstSellShapeAt m p
-- 度量版
Open trendTurnLaw : UpTurnAt n p → ∃ m o d k, Dec pol r dir base m o = some d ∧
  coordAt t m k = some p ∧ isFirstSell d (J h) k = true
```

**标签**：shape 两条为 R；`trendTurnLaw` 为 R＋M(J)。

**预期结论**：三条均未决。同层读法已被 `b18_finishedTurnWithoutThreeLabels`（Fm83Turn.lean:494）削弱：完成的上涨块接盘整块时，交界处三种终结标签全假。

**证明思路与最小反例**

- 反例方向：第 1 层出现「上涨 → 非上涨」交界 p，而以 p 结尾的各层块都缺 firstShape 的某个合取项。例如上涨块恰好结束于末枢的 stop，没有离开段；或 V 形反转使第 0 层以 p 结尾的块是盘整。
- 规模：第 1 层上涨块至少 2 枢加连接段（≥ 7 个第 1 层段），再接一个后继块（≥ 3），至少约 30 个底层段。不再写「≤ 18 段」。

**反方意见的处置**

- 甲（阻断）「结构版同义反复，取 m := n、b' := a 即成立」：采纳。删去原 `trendTurnLaw_struct`，改为要求 firstShape 的全部结构合取项；另立 m < n 的加强版。草稿的搜索计划「使任何一层都没有以 p 结尾的上涨块」按定义不可能找到，一并删去。
- 甲「∃ judge」：采纳，度量版用 J。
- 甲「18 段上界不足」：采纳，按 §0.4 重算。
- 乙「015:172 是编者注不是娇注」：采纳。并按乙的建议登记早期口径差异。

---

### NT-08 缠中说禅走势中枢定理一

**原典依据**

- 正本 018:50（缠师正文，分界 018:68 之前；[T1]#224，片段 0–47）：「“缠中说禅走势中枢定理一”：在趋势中，连接两个同级别“缠中说禅走势中枢”的必然是次级别以下级别」。其后「(娇注：次级别以及次级别以下级别）」是编者注；句尾「的走势类型。」在片段外，[二级]。
- 018:52（缠师正文）：「用反证法，该定理的证明是很简单的」在 [T1]#196 片段外，[二级]。同句接「首先，这不必然是趋势，任何走势类型都可能，最极端的就是跳空缺口后形成新的“缠中说禅走势中枢”」。
- 019:274（缠师答疑回复，[二级]），回答 019:270 网友问「“次级别以下”是否包括次级别在内？」：「当然包括 。注意：中枢和盘整不是一回事情。」

**载体与命题草图**

```lean
theorem centerThm1_connectorNoSeed {xs : List (Seg P)} (b : Finished xs)
    {z₁ z₂ : Center P} (hadj : (z₁, z₂) ∈ b.centers.zip b.centers.tail) :
    ∀ i, z₁.stop ≤ i → i + 3 ≤ z₂.start → CanSeedCenter xs i = false
```

**标签**：N（只依赖 Finished 载体）。

**预期结论**：可证（弱版）。

**证明思路**

1. 反设 CanSeedCenter xs i = true。由 `b.inside` 得 b.first ≤ z₁.start、z₂.stop ≤ b.stop，所以 i 落在 accounted 的量化范围内。
2. accounted 给出覆盖 i 的中枢 z，满足 i < z.stop、z.start < i+3。
3. 由 z.stop > i ≥ z₁.stop 知 z 在 z₁ 之后；由 z.start < i+3 ≤ z₂.start 知 z 在 z₂ 之前。
4. 用 ordered（Pairwise）与 zip-tail 相邻得矛盾。

连接段为空（跳空缺口，033:24）时结论平凡成立。前提「在趋势中」在证明里用不到。

**弱点（修订新增）**：本定理只排除完全落在两枢之间的成核窗口。跨越 z₁ 尾部进入连接段的窗口（i < z₁.stop < i+3）按 accounted 算作被 z₁ 覆盖，可以真实成核而不登记，例如第三类买点处的 [离开前段, 离开, 回试]。所以它不足以证明「连接段是次级别以下的走势类型」这一强义，强义与 NT-09 的跨界问题合并处理。

**反方意见的处置**：甲「比原文弱」：采纳，已加弱点说明。本条没有其他异议。

---

### NT-09 缠中说禅走势中枢定理二

**原典依据**

- 正本 018:56（缠师正文；[T1]#198，全行）：「“缠中说禅走势中枢定理二”：在盘整中，无论是离开还是返回“缠中说禅走势中枢”的走势类型必然是次级别以下的。」
- 前置 018:54（[T1]#197，片段 111–238）：「维持“缠中说禅走势中枢”的一个充分必要条件就是任何一个离开该中枢的走势类型都必须是次级别以下的并以次级别以下的走势类型返回」。

**载体与命题草图**

```lean
-- 弱版（可证）
theorem centerThm2_outsideNoSeed {xs} (b : Finished xs) {z : Center P} (hz : b.centers = [z]) :
    ∀ i, b.first ≤ i → i + 3 ≤ b.stop → (i + 3 ≤ z.start ∨ z.stop ≤ i) → CanSeedCenter xs i = false
-- 跨界版（修订：加 i + 3 ≤ b.stop，并参数化 pol）
Open centerThm2_straddle (pol r) : ∀ base n o d, Dec pol r dir base n o = some d →
  ∀ b ∈ d.ledger.completed, b.centers = [z] →
  ∀ i, z.start < i → i < z.stop → z.stop < i + 3 → i + 3 ≤ b.stop →
  ∀ w, Center.window? d.steps i (i+3) = some w → overlaps z.core w.core
```

**标签**：弱版 N；跨界版 R＋pol。

**预期结论**

- 弱版：可证。accounted 给出的覆盖中枢只能是 z，与两种位置都矛盾。
- 跨界版，carryNine 与 noCap 的 maxExt 口径：可证（空真）。第三类事件切块的 cutEnd 恒等于 z.stop：k = z.stop − 1 时取 k+1，跳空时取 k（CarryNine.lean `firstBreakOrExpand?` 的 `cutEnd := if gap then k else k + 1`）；九段块封顶于 seed+9；所以盘整块满足 b.stop = z.stop，前提 z.stop < i+3 ≤ b.stop 不可满足。
- 跨界版，minSeed 口径：可否证候选。块内可以出现核与 z.core 不相交的跨界窗口，待 sm.py 给出。

**最小反例（说明 i + 3 ≤ b.stop 必要）**：核 [10,12]；末覆盖段 13→11（[11,13]），离开段 11→16（[11,16]，触核，仍是覆盖段），回试 16→12.5（[12.5,16]）。窗口公共交 [max(11,11,12.5), min(13,16,16)] = [12.5,13]，严格在核上方，与 z.core 不交。这是一个普通的第三类买点，原文允许它作为新中枢的开端。所以不加块界时，跨界版会被平凡否证。

**反方意见的处置**：甲(1)(2)(3) 全部采纳。原写法不限块界会被普通三买否证；加块界后在 maxExt 口径下空真；结论依赖 pol。

---

### NT-10 缠中说禅走势中枢定理三

**原典依据**

- 命名句 018:62（缠师正文，未准入，[二级]）：「有了上面两个“缠中说禅走势中枢”定理，不难证明定理三：」。
- 陈述 018:64（[T1]#200，全行）：「某级别“缠中说禅走势中枢”的破坏，当且仅当一个次级别走势离开该“缠中说禅走势中枢”后，其后的次级别回抽走势不重新回到该“缠中说禅走势中枢”内。」
- 018:66（[T1]#201，片段 0–41）：「这定理三中的两个次级别走势的组合只有三种：趋势+盘整，趋势+反趋势，盘整+反趋势。」
- 全名「缠中说禅走势中枢定理三」只出现在网友帖 019:118、027:806、053:66，不作原文。
- 019:130（缠师答疑回复，[二级]）：「注意谈论这个问题的前提，谈论的是中枢的离开与返回问题。如果以一个次级别的盘整类型离开中枢，返回当然不可能也是盘整类型，否则就构成一个大级别的盘整类型，这就与原中枢维持的前提矛盾了。」
- 029:362（缠师答疑回复，帖尾 029:364 署「缠中说禅：2007-02-12 17:07:50」，[二级]）：「注意，这里说的盘整＋盘整，是在第三类买点的前提下的，后一个盘整的低点不会跌回前面中枢之内，这时候，无论后面怎么走，都至少有一个【dn,gn】不与中枢重叠，就不会是延伸了。」
- 038:22 后半句（[二级]）：「在这种分解中，是允许盘整+盘整情况的。注意，以前说不允许“盘整+盘整”是在非同级别分解方式下的」。
- 038:26（[T1]#663）：规则丙同时规定「该级别以下的所有级别，都允许中枢延伸，不允许盘整+盘整连接」。

**Lean**：「当且仅当」已作为定义采纳：`Chan.Defs.Center.destroyed`（Center.lean:163）、`destroyed_iff`（CenterBasics.lean:494）、`thirdBuyEvent`/`thirdSellEvent`（Center.lean:111/:119）、`thirdPoint`（Points.lean:173）。

**载体与命题草图**

```lean
-- 只在非同级别分解（中枢延伸、扩展口径）的规则下建桩；前提限定为第三类事件（029:362）
-- blockOf t (n-1) k : 第 n 层第 k 段的来源块（第 n−1 层完成块）
Open centerThm3_noConsolPair (pol) (r ∈ {carryNineRule p, noCapRule}) :
  ∀ base (t : LocalCanonicalDecomp r dir base) n o d z k side, 1 ≤ n → Dec pol r dir base n o = some d →
  z ∈ d.ledger.centers → z.thirdAt side d.steps k = true →
  ¬ (classifyTrend (blockOf t (n-1) k) = some .consolidation ∧
     classifyTrend (blockOf t (n-1) (k+1)) = some .consolidation)
```

**标签**：破坏的当且仅当为定义采纳；组合三分为 R＋pol。

**预期结论**

- carryNine、noCap：未决。
- sameLevelRule：超出定理三的适用框架，记为「框架分离」，不记作否证。在规则丙下，深度 0 的块恒为 3 段单枢，都是盘整，所以第 1 层任何一个第三类事件都给出「盘整+盘整」。最短约为第 1 层 5 段（3 段成核、离开、回试），即至少 15 个底层段。深度 ≥ 1 时 rank = none，第 1 层中枢只来自 `certifyStage` 的尾部贪心，结论还依赖 pol。
- 量词不一致登记（FM-09 A-1 #10）：定理一、二写「次级别以下」，定理三写「次级别走势」。

**反方意见的处置**

- 乙「规则丙否证跨了框架」：采纳。038:22 后半句明说同级别分解允许盘整+盘整，029:362 又把 019:130 的论证限定在第三类买点前提下。所以规则丙结果改记框架分离，桩只在非同级别规则下建，并加第三类事件前提。
- 甲「规则丙下的构造更直接、要写段数下界和 pol」：数学内容采纳，已写入框架分离的说明；但按乙的意见，它不构成否证。

---

### NT-11 缠中说禅走势级别延续定理一

**原典依据**

- 正本 020:40（缠师正文，分界 020:94 之前；[T1]#257，全行）：「缠中说禅走势级别延续定理一：在更大级别缠中说禅走势中枢产生前，该级别走势类型将延续。也就是说，只能是只具有该级别缠中说禅走势中枢的盘整或趋势的延续。」
- 引出句 020:38「由此可马上得到一个重要的定理：」在 [T1]#256 片段外，[二级]。
- 应用 020:42（缠师正文）：[T1]#258（片段 93–153）：「而且，从去年8月份开始的走势，甚至连日线的走势中枢都没形成过，最多就是30分钟的，要结束这种走势，首先要形成日线的中枢。」同行片段外（[二级]）：「在周线走势中枢出现前，不可能结束」。

**载体与命题草图**

```lean
-- 定义级：LawSeeded 的逆否
theorem levelCont1_noSeedNoBlock (hs : LawSeeded r) {A} [LinearOrder A] (k : Nat)
    (ys : List (Seg A)) (past : List Nat) (hno : ∀ m, CanSeedCenter ys m = false) :
    ∀ i j, r.rank k ys past i j = none := by
  intro i j; cases h : r.rank k ys past i j with
  | none => rfl
  | some _ => have ⟨_, hany⟩ := hs k ys past i j (by simp [h]); simp [hno] at hany
-- 在线版（修订新增，承载 020:42「不可能结束」）：高级中枢必须是新出现的，不能靠改写旧切点凑出
Open levelCont1_online (pol r) : ∀ x n t c,
  （prefixOf x t 上第 n+1 层自末切点 c 起的 items 无成核窗口）→
  ∀ t' ≥ t, （prefixOf x t' 上第 n+1 层出现起于 c 的新完成块 b）→
  ∃ i, b 内第 n+1 层成核窗口 i ∧ 窗口 i 至少含一段在 t 时尚未完成
```

**标签**：逆否版为定义级；在线版为 R（属 §3.1「在线因果与增量精化」L7）。

**预期结论**：逆否版可证；在线版未决。在线版非平凡，是因为延拓会改写低层切点，而上层 items 随之改变。

**反方意见的处置**

- 甲「定义展开」：采纳，标定义级。
- 乙「丢掉了 020:42『不可能结束』的应用义」：采纳。另立 `levelCont1_online` 并登记，补引 020:42 [T1]#258 及片段外句。

---

### NT-12 缠中说禅走势级别延续定理二

**原典依据**

- 正本 020:44（缠师正文；[T1]#259，全行）：「缠中说禅走势级别延续定理二：更大级别缠中说禅走势中枢产生，当且仅当围绕连续两个同级别缠中说禅走势中枢产生的波动区间产生重叠。」
- 020:42 句末引出句（[二级]，T1#258 片段外，前后有省略）：「…这里由定理一很简单就能证明一个更重要的定理对走势改变给一个更精确、预先的界定：」。
- 033:16（缠师正文）两段准入都要引：
  - [T1]#585（片段 32–113）：「站在30分钟级别的中枢角度，3个5分钟级别的走势重合就形成了，而9段以上的1分钟次级别走势，每3段构成一个5分钟的中枢，这样也就可以解释成这是一个30分钟的中枢。」
  - [T1]#584（片段 113–196）：「这种情况，只要对中枢延伸的数量进行限制，就可以消除多义性，一般来说，中枢的延伸不能超过5段，也就是一旦出现6段的延伸，加上形成中枢本身那三段，就构成更大级别的中枢了。」
- 这两段说明：9 段延伸「可以解释成」更大级别中枢，延伸封顶是为「消除多义性」而定的规则，并带「一般来说」。总计划 D1 桥 2 要求保留「可以解释成」「一般来说」两处限定。

**Lean**：规则甲落地为 `expandsWith`（CarryNine.lean:70）、`completesUncapped`（NoCap.lean:17）。B-1 有两个声明：`Fm80LevelLiteral.refuteLiteralLevelAgreement`（已否证：规则甲、乙的字面结论不一致）和 `literalThreeSeparate`（已证：三套规则相互分离）。相关的还有 `three_consecutive_blocks_higher_center_iff_of_zigzag`（TrendTypeBasics.lean:864）、B-23 `refute_b23_unconditionalHigherCenterWithoutLivenessLiteral`（LiteralRefutations.lean:239）。

**载体与命题草图**

```lean
-- 「波动区间」= [DD, GG] = zZone 外缘；重叠含 coresOverlap 与 expansion 两类
def TwoCentersOverlap (d : Decomposition ℚ) : Prop :=
  ∃ z₁ z₂, (z₁, z₂) ∈ d.ledger.centers.zip d.ledger.centers.tail ∧ overlaps z₁.zZone.hull z₂.zZone.hull
Open levelCont2_iff_upper (pol r) : ∀ base t n o d, Dec pol r dir base n o = some d →
  (UpperSeedAt t n ↔ TwoCentersOverlap d)
Open levelCont2_iff_block (pol r) : ∀ base t n o d, Dec pol r dir base n o = some d →
  ((∃ i j, BlockUpgradeAt n i j) ↔ TwoCentersOverlap d)
```

**标签**：R(rule)，两个谓词分列。

**预期结论**

- noCapRule：两条都未决。⇐ 方向要求三个上层段共交，不是定义级；⇒ 方向可能失败，因为相邻块的块凸包（含离开段与回试段）可以相交，而枢间 relPos 是 separatedUp。
- carryNineRule，块升级读法：⇒ 方向在九段封顶处与字面读法分离。单枢延伸满 9 段即升级，不需要两个同级中枢。这记为「九段封顶规则（033:16）与 020:44 字面读法的分离」，对账到 D1 桥 2，不记作定理二被否证。
- carryNineRule，上层成核读法：未决。

**候选分离见证（待 sm.py 核验）**：Zigzag 端点 0,10,1,9,2,8,3,7,4,6（9 段）。

1. 各段区间都与核 [1,9] 相交。
2. 三段一组的凸包 [0,10]、[2,9]、[3,7] 共交，所以 `nineAt` 成立，carryClass 在 j = 9 = seed+9 处为 `some 1`，即 BlockUpgradeAt 成立。
3. 第 0 层只有一个中枢，TwoCentersOverlap 为假。
4. 第 1 层只有这一个粗化段，UpperSeedAt 为假。

所以它分离的是「块升级」读法与字面读法，不是「上层成核」读法。另需核验该块在数据末端是否已确认完成。

**反方意见的处置**

- 甲(1)「候选反例与 HigherCenterAt 谓词不符，混淆块内升级与上层成核」：采纳。拆成 BlockUpgradeAt 与 UpperSeedAt 两个谓词，见证重新归位。
- 甲(2)「noCap 可证（定义级）无依据」：采纳，改为未决。
- 甲(3)「只用 expandsWith 过窄」：采纳。改为 zZone 外缘重叠。
- 乙「漏引 T1#585 和『消除多义性』，carryNine 反例取决于读法」：采纳。补全引文，改登为规则与字面读法的分离，对账 D1 桥 2。

---

### NT-13 缠中说禅走势中枢中心定理一

**原典依据**

- 正本 020:56（缠师正文；[T1]#265，片段 0–90）：「缠中说禅走势中枢中心定理一：走势中枢的延伸等价于任意区间[dn，gn]与[ZD，ZG]有重叠。换言之，若有Zn，使得dn>ZG或gn<ZD，则必然产生高级别的走势中枢或趋势及延续。」
- 行尾「（注：3买卖点后中枢移动趋势延续或者3买卖点后中枢扩展成高级别中枢）」是编者注，不作原文。020:116 是答疑区重贴，023:302 是网友转贴。

**Lean**：前半句已作为定义采纳：`Center.extendsWith`（Center.lean:95）、`leavesUp`/`leavesDown`（:99/:103）。等号口径见 B-3（`refute_b3_literalThirdDisjointFromOscillation`，LiteralRefutations.lean:136）。研究库：`zigzag_odd_center_departure_up_forces_expansionUp`（TrendFormingReliability.lean:702）等。

**载体与命题草图**

```lean
-- 后半句：离开之后三种结局之一；「更大级别中枢」与 NT-12 共用同一谓词
def ExitOutcome (x) (n) (z : Center ℚ) (k t₀ : Nat) : Prop :=
  (∃ t ≥ t₀, ∃ z' 为 z 之后的首个同级枢, relPos z.zZone z'.zZone ∈ {separatedUp, expansionUp}) ∨
  (∃ t ≥ t₀, z 所在块为 BlockUpgradeAt) ∨ (∃ t ≥ t₀, UpperSeedAt 覆盖 z) ∨
  ContinuesFrom x n z k                    -- 「及延续」：观察边界前离开段之后各段都不回核（TrendFormingProspect 口径）
-- 字面版（含延续支）
Open centerCenter1_exit_literal (r pol) : ∀ x n z k t₀, z.leavesUp (seg k) → ExitOutcome x n z k t₀
-- 加强读法（非字面）：必然在有限时间内产生新枢或高级枢
Open centerCenter1_exit_finite (r pol) : ∀ x n z k t₀, z.leavesUp (seg k) → ExitOutcome' x n z k t₀   -- 去掉 ContinuesFrom 支
Open centerCenter1_exit_live (r pol) : LivenessHyp … → （同 literal）
```

**标签**：U＋H。

**预期结论**

- `centerCenter1_exit_finite`：可否证，只登记为加强读法的否证。
- `centerCenter1_exit_literal` 与 `_live`：未决，有一个结构性失败方向待核：
  - 第三类买点之后价格回落进核，下一个同级枢 z' 的核与 z.core 相交，relPos = coresOverlap；
  - 这时 z' 不从回试段开始，b38 严格链 `c2Seg1.lo > c1.zg` 不适用；
  - 两枢分处不同块，既不是 gapUp/expansionUp，也不在同一升级块内。
- 要说明的是：在 Zigzag 上，奇数长度前枢向上第三类离开后，首个后枢必为 expansionUp（研究库已证），这一支已由 relPos ∈ {…, expansionUp} 覆盖，不再构成失败。

**最小反例（加强读法）**：分段路径，在离开时刻 t₀ 之前任意，t₀ 之后 x 严格单调上升。此后不再有三段共交，没有新同级枢也没有高级枢，但这正落在「延续」支里，所以只否证加强读法。

**反方意见的处置**

- 甲「漏掉 020:58 的扩张分支，带 H 版不宜只标未决」：采纳。结论加入 expansionUp 与升级块，与 NT-12 共用谓词；并写出 coresOverlap 这一结构失败方向。
- 甲「x t = t 应写成分段路径」：采纳。
- 乙「删掉了『及延续』」：采纳。字面版补回延续支，x 单调只否证有限时间的加强读法，并明标非字面。

---

### NT-14 缠中说禅走势中枢中心定理二

**原典依据**：正本 020:58（缠师正文；[T1]#266，全行）：「缠中说禅走势中枢中心定理二：前后同级别的两个缠中说禅走势中枢，后GG<前DD，等价于下跌及其延续；后DD>前GG等价于上涨及其延续。后ZG<前ZD且后GG>=前DD，或后ZD>前ZG且后DD=<前GG，则等价于形成高级别的走势中枢。」

**Lean**

- 趋势判定已作为定义采纳：`classifyTrend`（TrendType.lean:46）、`relPos`（IntervalAlg.lean:65）。
- 字面穷尽版已被 `refute_b38_centerTheorem2ExhaustiveLiteral`（LiteralRefutations.lean:356）否证，反例为 c1 = [10,10,20,20]，c2 = [18,20,25,30]，c2.zd = c1.zg = 20。
- 同级别分解链版也已否证。
- 严格无缺口版 `b38_centerTheorem2ExhaustiveStrictGaplessBoundary`（OrderAndCenter.lean:1140）已立为 Prop，尚未证也未否。

**载体与命题草图**

```lean
theorem b38_centerTheorem2ExhaustiveStrictGapless : b38_centerTheorem2ExhaustiveStrictGaplessBoundary := by
  intro tr h
  rcases strict_up_or_down h with hup | hdn
  · have hzd : tr.c2.zd > tr.c1.zg := lt_of_lt_of_le hup.seg1_lo_gt (zd_ge_seg1_lo (base_valid h))
    by_cases hdd : tr.c2.dd > tr.c1.gg
    · exact Or.inr (Or.inl hdd)
    · exact Or.inr (Or.inr (Or.inr ⟨hzd, le_of_not_gt hdd⟩))
  · -- 对偶
```

**标签**：定义级，审计层（Int 载体，`Chan.Audit.Literal`），不是主线 zZone 载体。

**预期结论**：可证（预期）。前提是 `b38_baseChainValidBool`（:991）把 c2.zd 绑定为三段公共交的下沿；若没有这条约束，要先补上。

**证明思路**：c2 的核取三段公共交，所以 c2.zd ≥ c2Seg1.lo > c1.zg。再按 c2.dd 与 c1.gg 比较二分，分别落入上涨支或高级支。证明几乎是同义反复，PR 中只能标为「审计层边界命题已证」，不能当作 020:58 的证明。

**反方意见的处置**：甲「定义展开、在 Int 审计层」：采纳，标签已改。

---

### NT-15 第三类买卖点定理

**原典依据**

- 正本 020:60（缠师正文；[T1]#296 只准入买点半句，片段 18–72）：「一个次级别走势类型向上离开缠中说禅走势中枢，然后以一个次级别走势类型回试，其低点不跌破ZG，则构成第三类买点」。
- 前缀「由定理一，可以得到第三类买卖点定理：」与卖点半句「一个次级别走势类型向下离开缠中说禅走势中枢，然后以一个次级别走势类型回抽，其高点不升破ZD，则构成第三类卖点。」在片段外，[二级]，列入准入清单。
- 020:62（[T1]#268）：「并不是任何回调回抽都是第三类买卖点，必须是第一次。」
- 054:24（[T1]#869）：「由于d1=g2，那么d2g2这段就属于[d1,g1]中枢的震荡。…当然，如果前面d1>g2，那g2就是第三类卖点了。」主线据此取严格不等号。
- 网友转引见 023:648、030:142、053:54，不作原文。

**Lean**：已作为定义采纳（严格口径）：`thirdBuyEvent`（Center.lean:111）、`isThirdBuy`（Points.lean:181）、`thirdAt_iff`（CenterBasics.lean:370）、`thirdBuyAt_iff_departure`（:486）。B-3 含等号字面版 `b3_thirdBuyAtLiteral` 已否证。

**载体与命题草图**

```lean
theorem third_of_centerThm1 {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (h : z.thirdAt d xs k = true) {back : Seg P} (hb : xs[k+1]? = some back) :
    ¬ z.extendsWith back
```

**标签**：定义级。

**预期结论**：可证（`thirdBuyEvent` 中 leavesUp 的展开）。

**反方意见的处置**：甲「定义展开」：采纳。PR 中标为别名，并注明它不是原文「由定理一，可以得到」那步推导的证明；那步推导的私有引理 `not_leavesUp_of_overlaps`（Fm10bExpandBranch.lean:539）照登。

---

### NT-16 缠中说禅买卖点的完备性定理

**原典依据**

- 正本 021:62（缠师正文，分界 021:74 之前；[T1]#298，片段 18–55）：「缠中说禅买卖点的完备性定理：市场必然产生赢利的买卖点，只有第一、二、三类。」
- 「必然」的口径：021:22（缠师正文；[T1]#279，片段 125–173）：「所谓100%安全的买卖点，就是这点之后，市场必然发生转折，没有任何模糊或需要分辨的情况需要选择。」同行 [T1]#278：「这三类买卖点，都是被理论所保证的，100%安全的买卖点」。
- 021:42（缠师正文）：片段外（[二级]）「所以盘整的情况下，中枢下也不必然产生买点」；[T1]#286（片段 121–154）：「因此，只有在下跌确立后的中枢下方才可能出现买点。这就是第一类买点。」
- 反向材料：101:42（[T1]#1443）「中阴状态结束后，所有的中枢震荡只存在第三类买卖点以及中枢震荡的买卖点」；049:46（[T1]#786）「显然，对于一个中枢来说，最有价值的买点就是其第三类买点以及中枢向下震荡力度出现背驰的买点。」

**载体与命题草图**

```lean
-- 「必然」= 对一切容许延拓成立；容许性由命名假设 H 刻画
def Admissible (H : InfPath ℚ → Prop) (pre : List ℚ) : Set (InfPath ℚ) := {x | prefixOf x pre.length = pre ∧ H x}
def SafeBuy (H) (pre) (p : Nat) : Prop := ∀ x ∈ Admissible H pre,
  ∃ m, 第 m 层在 x 上于 p 处出现「下跌 → 非下跌」交界 ∧ ∃ e > p, x e > x p
Open bspCompleteness_modal (H) : SafeBuy H pre p → ∃ m, SignalAt h m p .up      -- 跨级别检查
Open bspSafety_converse (H) : SignalAt h m p .up → SafeBuy H pre p              -- 021:22 的反向断言
-- 补全互斥：一类点与震荡点
theorem firstPoint_oscillationPoint_disjoint : firstPoint d J side cut = true → oscillationPoint d side cut = false
  -- 由 phaseAt：前者要求 transition，后者要求 oscillation
```

**标签**：M＋H。

**预期结论**

- `bspCompleteness_modal`，H = True：可证（空真）。对任一点 p，取「前缀之后单调下行、永不回到 p」的延拓，没有任何点安全，左侧集合为空。
- `bspSafety_converse`，H = True：可否证。同一构造对一、二、三类点同样成立；已有材料为 `adversarial_extension_refutes_divReturnsToCenterHyp`（HypothesesBasics.lean:1128）与 b17 反模型。
- 带非平凡 H 的两条：未决。
- 原 `bspCompleteness_naive`（单路径事后「之后有更高价」）只登记为**非原文读法**，不进入否证队列。它在 cut = 1 处就被平凡否证（firstPoint 要 8 ≤ cut，二买要 cut ≥ 3，三买要 cut ≥ 2），对 021:62 没有信息量。

**反方意见的处置**

- 乙（阻断）「删掉『必然』，打的是原文没有的命题」：采纳。改写为模态版，并跨级别检查；补引 021:22、021:42。层级上更正乙的一处标注：021:22 的「所谓100%安全的买卖点…」在 [T1]#279 片段内，不是「未准入」。
- 甲「x 与 d 未耦合、cut = 1 即可否证、漏一类点与震荡点互斥」：采纳。朴素版降为非原文读法登记，补上互斥引理。

---

### NT-17 缠中说禅升跌完备性定理

**原典依据**：正本 021:66（缠师正文；[T1]#293，全行）：「缠中说禅升跌完备性定理：市场中的任何向上与下跌，都必然从三类缠中说禅买卖点中的某一类开始以及结束。换言之，市场走势完全由这样的线段构成，线段的端点是某级别三类缠中说禅买卖点中的某一类。」这里的「线段」早于第 65 课的线段定义，是泛称，不是技术定义。

**Lean**：`StructuralCompletenessR1/R2`（SignalBasics.lean:37/48）及其否证 `structuralCompletenessR1_false`、`structuralCompletenessR2_false`（:962/:978）：在 ℤ 上 4 段 0→1→0→3→2、特设规则 r2Rule 下，单层读法已否证。R1 带首切点排除 `d.marks.head? ≠ some e`。

**载体与命题草图**

```lean
Open riseFallCompleteness_tower (pol r) : ∀ base t n o d, Dec pol r dir base n o = some d →
  ∀ b ∈ d.ledger.completed, classifyTrend b ∈ [some .uptrend, some .downtrend] →
  ∀ p, (coordAt t n b.first = some p ∨ coordAt t n b.stop = some p) →
    p ≠ 0 →                                  -- 排除塔起点（行锚定 0）
    p < confirmedEnd base →                  -- 排除数据末端未确认的尾块
    ∃ m side, SignalAt h m p side
-- 扩展读法（单列登记）：盘整块端点也须是信号点
Open riseFallCompleteness_withConsolidation : …（量化范围含 some .consolidation）
```

**标签**：R＋M(J)。

**预期结论**：主桩未决；扩展读法未决，并登记为超出原文「向上与下跌」的读法。

**证明思路**：在 carryNine_default 下穷举两层塔，起点取研究库 `ChanLab.Signal.depth1_signal_kernel_case` 的 13 段塔，再按 §0.4 加长。

**反方意见的处置**

- 甲（阻断）「首块起点坐标 0 使命题平凡为假」：采纳。加 p ≠ 0 与末端排除；已核实 `anchoredZero` 与 `thirdGeometry` 的 `cut < 2` 分支。
- 甲「∃ judge」：采纳，用 J。
- 乙「量化范围含盘整，『线段』是泛称」：采纳。主桩限于上涨、下跌块，盘整另列扩展读法，并注明线段口径。

---

### NT-18 缠中说禅背驰-买卖点定理

**原典依据**

- 正本 024:18（缠师正文，分界 024:52 之前；[T1]#362，全行）：「缠中说禅背驰-买卖点定理：任一背驰都必然制造某级别的买卖点，任一级别的买卖点都必然源自某级别走势的背驰。」
- 024:16（缠师正文），分三段准入：
  - [T1]#360（片段 63–86）：「但出现背弛后必然有逆转，这是没任何商量余地的。」
  - 片段外（[二级]）：「有人要问，究竟逆转多少？那很简单，就是重新出现新的次级别买卖点为止。」
  - [T1]#361（片段 120–204）：「由于所有的买卖点，最终都可以归到某级别的第一类买卖点，而背驰与该种买卖点密切相关，所以可以这样说，任何的逆转，必然包含某级别的背驰，以后用严格的方法，可以证明如下定理：」
- 024:20（[T1]#363）：「该定理的证明这理暂且不说了，换句话说，只要你看到某级别的背驰，必然意味着要有逆转。」
- 晚期收窄 098:16（[T1]#1415）：「一个背驰后，无论是盘整背驰还是真正的背驰，理论只能保证其回拉原来的中枢」。
- 029:92（缠师答疑，[二级]）：「所有买点，归根结底都是第一类买点，要找第二、三类，其精确的，都要下次级别以下找第一类。」

**载体与命题草图**

```lean
-- 前半句：背驰确认点是某级别的一类点（同一前缀上判定，与延拓无关）
Open divToPoint (pol r analyse) : ∀ depth since h tail side spec mode,
  DivConfirmed r analyse depth since h tail side spec mode = true →
  ∃ m o d k, Dec pol r dir base m o = some d ∧ coordAt t m k = some (divEnd …) ∧
    firstPoint d (J h) side.flip k = true
-- 逆转幅度（024:16 片段外、024:20、098:16），单列
Open divReversal_extent (H) : DivConfirmed … → ∀ x ∈ Admissible H pre,
  ∃ t, 在 t 前出现新的次级别反向买卖点（024:16）∨ 回拉到原中枢（098:16）
-- 后半句
theorem pointFromDiv_first : firstPoint d judge side cut = true → judge 合取项为真    -- 已有：SignalBasics.lean:278
Open thirdPointFromLowerDiv : 0 < d.depth → thirdPoint d side cut = true →
  ∃ m < d.depth, 第 m 层存在以 coordAt cut 结尾的 TrendDiv ∨ ConsolDiv
Open secondPointFromLowerDiv : 0 < d.depth → (secondStrength? d (J h) side cut).isSome → （同上结论）
```

**标签**：M＋H。

**预期结论**

- `divToPoint`：未决。两者在同一前缀上判定，延拓类反例不适用，是结构与度量对齐的问题。
- `divReversal_extent`：H = True 时可否证（预期）。沿 `adversarial_extension_refutes_divReturnsToCenterHyp` 的延拓，背驰后单边继续，既不出现反向次级别买卖点，也不回中枢。带 H 时未决；b17 反模型（`Fm83Return.b17_trendNeedNotReturn`，Fm83Return.lean:180）显示 LivenessHyp、InertiaHyp、PullbackHyp、LinearPullbackHyp 四条合起来仍不够。
- `pointFromDiv_first`：已证（定义级）。
- 二、三类两条：未决，归约到 NT-06、NT-21 的跨级别问题。

**反方意见的处置**

- 乙(1)「024:16 引出句在 T1#361 片段内」：采纳，层级已更正（已核 author_spans [[120,204]]）。
- 乙(2)「divToPoint 的反例打的是回中枢，不是制造买卖点」：采纳。divToPoint 的否证目标改为「背驰确认点在任一级别都不是一类点」；回中枢与逆转幅度单列 `divReversal_extent`，挂 098:16、024:20，并补引 024:16 的「逆转多少」。
- 甲「pointFromDiv 名不副实，depth = 0 时平凡否证」：采纳。加 0 < d.depth，拆成二类、三类两条并改名。
- 甲「∃ judge」：采纳，用 J。

---

### NT-19 缠中说禅精确大转折点寻找程序定理

**原典依据**

- 命名句 027:42（缠师正文，分界 027:78 之前；[增补]#1617）：「推而广之，可以证明缠中说禅精确大转折点寻找程序定理：」。
- 027:44（[T1]#454）：「定理：某大级别的转折点，可以通过不同级别背驰段的逐级收缩范围而确定。」
- 027:46（[T1]#455）：「换言之，某大级别的转折点，先找到其背驰段，然后在次级别图里，找出相应背驰段在次级别里的背驰段，将该过程反复进行下去，直到最低级别，相应的转折点就在该级别背驰段确定的范围内。」
- 027:50（[增补]#1618）：「当然，由于级别不是无限可分的，不可能达到数学上唯一一点的精度。」
- 作者给出的边界：056:66（[T1]#906）「一个大的盘整背驰段的内部结构，完全可以不必有该级别的背驰，完全可以小级别转大级别」；056:50（[T1]#897）「因为529那天，虽然30分钟明显进入背驰段，但由于当天尾盘是高收的，所以用区间套定理并不能确认当时就是背驰了，毕竟还有第二天的走势。」这是「当下不可确认」的边界旁证。
- 「区间套定理」出现处分两类：
  - **数学类比**：027:36（片段 0–21「学过数学分析的，都应该对区间套定理有印象。」在片段外，[二级]；[T1]#451 为「这种从大级别往下精确找大级别买点的方法，和区间套是一个道理。」）、027:50（[增补]#1618）、028:274/276/286（答疑区，[二级]）、027:320/324/334（答疑区重贴，[二级]）。
  - **本理论程序的别称或应用**：056:50（[T1]#897）、056:58（[T1]#901「具体的方法和区间套定理是一样的，就是看A段的内部结构」）、053:20（缠师正文，「注意，这里和区间套定理是没有冲突的」在 [T1]#857 片段外，[二级]）、052:552（缠师答疑回复，[二级]：「用区间套定理，不难发现今天的高点」）。
  - 078:266 是网友提问行，行内混有疑似回复「区间套定理，研究明白就没这个问题了」，混排待切分，暂不归类。
  - 不带「定理」的「区间套」出现处交 D3 普查。

**Lean**：B-20 的存在性读法 `b20_existsAllDivNestChainForTurn`（DynamicsAndAudit.lean:115），已立 Prop，未证；全称加强式已被 `refute_b20_everyValidNestChainHasAllSameLevelDivProposal`（Fm83NestLiteral.lean:216）否证；`b20_mainAndStrictSeparate`（Fm83Nest.lean:179）；主线 `NestedDivChain`、`StrictNestedDivChain`、`nestedDivChain_of_strict`（DivergenceCloseout.lean:131）。

**载体与命题草图**

```lean
Open nestLocator_exists (r analyse) : ∀ h tail side spec mode n since turn,
  (trendEndClassify r analyse n since h tail side spec mode .divergentExit = true ∧ turn = 该终结点) →
  ∃ chain : List (Nat × Span), chain 的层号从 n 连续降到 0 ∧
     (∀ 相邻 e e', e'.2 ⊆ e.2) ∧                -- 单调不增，不要求严格收缩
     (∀ e ∈ chain, turn ∈ e.2) ∧ NestedDivChain r analyse 0 h side spec mode chain = true
Open nestLocator_smallToBig : 小转大式转折也有每层背驰的嵌套链      -- 供否证
```

**标签**：M。

**预期结论**

- `nestLocator_exists`（限本级背驰引起的转折）：未决。
- `nestLocator_smallToBig`：可否证（056:66）。
- 原稿的「序层子命题：span 链单调收缩并含 turn」删去。上层切点 ⊆ 下层切点，含 turn 的块逐层嵌套，这是平凡的，不构成 U 候选的实质内容。§3.1 区间套一行的「嵌套区间单调收缩且含真转折点」应改为指向本条的度量层陈述。

**反方意见的处置**

- 甲「严格收缩过强；序层子命题平凡」：采纳，改为 ⊆，删去序层子命题。
- 乙「区间套出处分类错误，漏引 056:50」：采纳，重新分为两类，补 056:50、056:58。核对中发现 078:266 是网友行，从「数学类比」移出；乙所提的 032:177 用的是「区间套的情况」，不含「定理」，交 D3 普查。

---

### NT-20 缠中说禅背驰-转折定理

**原典依据**

- 正本 029:16（缠师正文，分界 029:90 之前；[T1]#493，全行）：「缠中说禅背驰-转折定理：某级别趋势的背驰将导致该趋势最后一个中枢的级别扩展、该级别更大级别的盘整或该级别以上级别的反趋势。」
- 029:18（[增补]#1619）：「该定理的证明有点抽象，估计大多数的人都没兴趣」。
- 029:30（缠师正文）：
  - [T1]#495（片段 61–136）：「考虑最后一个中枢的情况，最后的背驰段，跌破该中枢后，该背驰段显然是一个1分钟以下级别的走势…」；
  - [T1]#494（片段 136–244）：「该背驰段出现第一类买点发生反弹，显然，该反弹一定触及最后一个中枢的DD=min(dn)，也就是围绕该中枢震荡的最低点…」；
  - 片段外（[二级]）：「这种只触及最后一个中枢的DD=min(dn)的反弹，就是背弛后最弱的反弹，这种反弹，将把最后一个中枢变成一个级别上的扩展」。
- 043:18（[T1]#704，片段 134–180）：「就是某级别的背驰必然导致该级别原走势类型的终止，进而开始该级别或以上级别的另外一个走势类型。」
- 043:20：
  - [T1]#705（片段 0–42）：「由于不允许“上涨+上涨”、“下跌+下跌”的情况，所以，这定理对实际操作就很有意义了。」
  - [T1]#706（片段 42–111）：「例如，一个1分钟级别的顶背驰，就意味着必然导致一个至少1分钟级别的盘整或下跌走势类型」；
  - 片段外（[二级]）：「只要有一个1分钟的盘整，那就可以继续涨，这是1分钟顶背驰后可能的情况之一」；
  - 行尾「(注：背驰后中枢扩展）」为编者注。
- 晚期收窄见 098:16（NT-18）。

**Lean**：`TrendEndCase`（Divergence.lean:354）按机制分类（divergentExit | internalReversal | reverseThird），原文按后果三分，两者不同；`trendEndClassify`（:411）；B-17、B-31；反模型 b17。

**载体与命题草图**

```lean
inductive DivAftermath | lastCenterExpands | higherConsolidation | higherReverseTrend
/-- 最弱情形：底背驰后反弹触及末枢 DD（顶背驰对偶为触及 GG），不要求回核（029:30） -/
def TouchesExtreme (x) (z : Center ℚ) (side) (t₀ t : Nat) : Prop := …
def Realized (x) (a : DivAftermath) (n) (z : Center ℚ) (t₀ t : Nat) : Prop := …
  -- lastCenterExpands 含 043:20「背驰后经一个盘整继续涨」的情形
Open divTurnTrichotomy (H) (r analyse) : ∀ x n since side spec mode t₀, H x →
  TrendDiv r analyse n since (prefixOf x t₀) side spec mode = true →
  ∃ t ≥ t₀, TouchesExtreme x (lastCenter …) side t₀ t ∧ ∃ a, Realized x a n (lastCenter …) t₀ t
```

**标签**：M＋H。

**预期结论**：H = True 时可否证（预期）：沿 adversarial_extension 的路径，背驰后单边继续，连 DD/GG 都不触及。带命名假设时未决；要先查清 b17 反模型在「触及 DD/GG」这一弱口径下是否仍然成立，它原本针对的是回中枢。

**反方意见的处置**：乙「关键主张无出处、易把回中枢读成回核」：采纳。补引 029:30 [T1]#494、#495，最弱情形定为触及 DD/GG；043:20 的「继续涨」计入末枢级别扩展支，与编者注一致。

---

### NT-21 缠中说禅买卖点级别定理

**原典依据**

- 正本 035:34（缠师正文，分界 035:38 之前；[T1]#628，全行）：「根据“缠中说禅走势分解定理”，很容易就证明“缠中说禅买卖点级别定理”：大级别的买卖点必然是次级别以下某一级别的买卖点。」
- 035:36（[T1]#629）：「但注意，大级别的买卖点不一定就是次级别的买卖点，在这个例子里，b可以是1分钟级别的，就不是30分钟级别的次级别了。」同行「当然，这还是一个很粗糙的定理，在以后的课程里，还有更精细的，这以后再说了。」在片段外，[二级]。
- 102:38（[T1]#1458）低先律同方向。

**载体与命题草图**

```lean
Open bspLevelThm (pol r) : InterfaceLaws r → ∀ base n, 1 ≤ n → ∀ p side,
  SignalAt h n p side → ∃ m < n, SignalAt h m p side
```

`SignalAt` 里的 `thirdPoint` 已覆盖深度 0 的类三买卖（`isPseudoThirdBuy = (depth = 0 && thirdPoint)`），不另加析取项。

**标签**：R＋M(J)。

**预期结论**：未决。FM-09 A-1 #18 曾归为「A 可证」，那时还没有规范塔与跨层坐标。

**反方意见的处置**：甲「『第 0 层只有类三买卖』不对，析取项冗余」：采纳。firstPoint 与 secondStrength? 不检查 depth，只有 isThirdBuy/isThirdSell 要求 0 < depth；冗余析取项已删。judge 统一用 J。

---

### NT-22 缠中说禅走势类型分解原则

**原典依据**

- 正本 043:44（缠师正文，分界 043:52 之前；[T1]#713，全行）：「缠中说禅走势类型分解原则：一个某级别的走势类型中，不可能出现比该级别更大的中枢，一旦出现，就证明这不是一个某级别的走势类型，而是更大级别走势类型的一部分或几个该级别走势类型的连接。」
- 044:40「（娇加：…）」是编者重贴，044:211 是注文重贴，都不作原文。
- 033:16 的「可以解释成」「消除多义性」「一般来说」三处限定同样适用（见 NT-12）。

**Lean**：引文挂在 `checkStageInterfaceLaws`（Rule.lean:111）的 docstring 上，但五条接口律都不表达本原则。

**载体与命题草图**

```lean
def ContainsHigherCenter (r) (dir : CoarseDirPolicy) (k) (xs : List (Seg P)) (b : Finished xs) : Prop :=
  ∃ i₀ i₁ i₂ i₃, b.first ≤ i₀ ∧ i₀ < i₁ ∧ i₁ < i₂ ∧ i₂ < i₃ ∧ i₃ ≤ b.stop ∧
    (r.rank k xs [] i₀ i₁).isSome ∧ (r.rank k xs [] i₁ i₂).isSome ∧ (r.rank k xs [] i₂ i₃).isSome ∧
    ∃ a c e, BlockRule.coarsen xs i₀ i₁ dir = some a ∧ BlockRule.coarsen xs i₁ i₂ dir = some c ∧
      BlockRule.coarsen xs i₂ i₃ dir = some e ∧ overlapsList a.range [c.range, e.range]
-- 后半句「一旦出现，…是更大级别走势类型的一部分」：升级块按此归为更大级别，故主桩只量化非升级块
Open typeDecompPrinciple (pol r) : ∀ base t n o d, Dec pol r dir base n o = some d →
  ∀ b ∈ d.ledger.completed, ¬ BlockUpgradeAt n b.first b.stop → ¬ ContainsHigherCenter r dir n d.steps b
Open typeDecompPrinciple_upgradeAligned (pol r) : 含更高级中枢的块必为升级块（与 BlockUpgradeAt 对齐）
```

**标签**：R(rule)，dir 显式绑定。

**预期结论**

- noCap：未决。
- carryNine：非升级块未决；`_upgradeAligned` 未决。
- 规则丙：在目标深度 d 平凡成立，因为块恰为 3 段，放不下三个子块；低于 d 时取决于 sub。

**证明思路与候选**

- 新的构造方向：大核内嵌三个窄核子块，各自被第三类事件切断，三块凸包共交。交给 sm.py 搜。
- carryNine 对 0,10,1,9,2,8,3,7,4,6 的九段块（预期为升级块，见 NT-12）在 [0,3)、[3,6)、[6,9) 上三段各自成核（核分别为 [1,9]、[3,8]、[4,6]），凸包 [0,10]、[2,9]、[3,7] 共交。若 rank 在这些子区间上有值，它就是 `_upgradeAligned` 的正例，正好对应原文后半句。待核验。

**反方意见的处置**

- 甲「noCap 候选反例不满足自己的谓词，9 段根本不成块」：采纳，撤回该候选反例，换成新的构造方向。
- 甲「规则丙只在目标深度平凡，dir 要绑定」：采纳。
- 乙「033:16 限定同样适用」：采纳，加注。
- 另：主桩排除升级块是本次修订自加的。原文后半句本身就把含更大中枢的情形归为「更大级别走势类型的一部分」，不排除的话，carryNine 的九段升级块会把规则设计本身当成反例。

---

### NT-23 缠中说禅小背驰-大转折定理

**原典依据**

- 名称行 044:22（缠师正文，分界 044:66 之前）：「缠中说禅小背驰-大转折定理：」。[增补]#1647 两路分歧（甲 reject、乙 clean，passes_agree = false），严格交集判 reject，按 [二级]。
- 044:24（[T1]#722）：「小级别顶背驰引发大级别向下的必要条件是该级别走势的最后一个次级别中枢出现第三类卖点；」
- 044:26（[T1]#723）：「小级别底背驰引发大级别向上的必要条件提是该级别走势的最后一个次级别中枢出现第三类买点。」「提」为衍字（B-42）。
- 044:30（[T1]#724）：「注意，关于这种情况，只有必要条件，而没有充分条件」。
- 044:28「（注：换个说法：…）」为编者注。推导见 044:20（[T1]#721）。

**Lean**：必要条件已写进定义 `SmallDivTriggersBigTurn`（Divergence.lean:527，合取 `DivGeometry.subBreak`，:509）；`smallDivTriggersBigTurn_empty_tail_false`（DivergenceLimitsSmallToBig.lean:108）；B-21。

**载体与命题草图**

```lean
def SmallBigRaw (small big since turn h tail side spec mode) : Bool :=   -- 去掉 subBreak 合取
  small < big && h.length-1 ≤ turn &&
  (List.range tail.length).any (fun n => DivConfirmed rule analyse small since h (tail.take (n+1)) side spec mode) &&
  match analyse big (h ++ tail) with | some g => (oldTrend? g.stage side turn).isSome | none => false
Open smallBig_necessity : SmallBigRaw … = true →
  ∃ sub span, analyse (big-1) (h ++ tail) = some sub ∧ oldTrend? … = some span ∧
    DivGeometry.subBreak sub.stage span (h.length-1) side.flip true = true
-- 非充分性（修订）：用正在进行的大级别趋势区间算 subBreak，并要求大级别在给定延拓内不转折
def currentTrendSpan? (g) (side) (turn) : Option Span := …   -- 以 turn 为当前末端、尚未被不同类型块接上的大级别趋势
Open smallBig_notSufficient : ∃ h tail …, DivConfirmed small … = true ∧
  (∃ g span, analyse big (h ++ tail) = some g ∧ currentTrendSpan? g side turn = some span ∧
     ∃ sub, analyse (big-1) (h ++ tail) = some sub ∧ DivGeometry.subBreak sub.stage span (h.length-1) side.flip true = true) ∧
  (∀ n ≤ tail.length, ∀ g', analyse big (h ++ tail.take n) = some g' → oldTrend? g'.stage side turn = none)
```

**标签**：R＋M。

**预期结论**

- 必要性：未决。在 carryNine 下，块也可能因末枢延伸满九段而升级结束，不经过第三类卖点，这是先要搜的反例方向。
- 非充分性：未决。预期可证，但要先构造出见证才能下结论。

**反方意见的处置**

- 甲「原见证退化：span 只能来自 oldTrend?，而 oldTrend? = none 时 subBreak 无从绑定」：采纳。撤回原见证，引入 currentTrendSpan?，并把「可证」改为「见证构造后再定」。
- 乙「044:22 的『因为只有标题』是草稿自加的理由，未写两路分歧」：采纳，已改写。

---

### NT-24 缠中说禅第一利润最大定理

**原典依据**

- 正本 049:58（缠师正文，分界 049:78 之前；[T1]#789，全行）：「缠中说禅第一利润最大定理：对于任何固定交易品种，在确定的操作级别下，以上缠中说禅操作模式的利润率最大。」
- 引出句 049:56（正文，未准入，[二级]）：「其实，可以用严格的方法证明」。
- 模式定义：
  - 049:60（[增补]#1653）：「该模式的关键只参与确定操作级别的盘整与上涨，对盘整用中枢震荡方法处理，保证成本降低以及筹码不丢失」。
  - 049:52（[增补]#1652 去注版，片段 0–64 与 88–199）：「…中枢向上移动时，就应该满仓，这才是最正确的仓位。而在围绕中枢差价时，在中枢上方仓位减少，在中枢下方仓位增加，注意，前提是中枢震荡依旧，一旦出现第三类卖点，就不能回补了，用中枢震荡力度判断的方法，完全可以避开其后可能出现第三类卖点的震荡。」
  - 049:64（缠师正文）：片段外（[二级]）「本质上是应该全仓操作的，也就是在中枢上方全部抛出筹码，在下方如数接回」；[T1]#791（片段 95–155）「但这有一个风险，就是中枢震荡后，不一定就能出现第三类买点，可以直接出现第三类卖点就下跌，这在理论与实际中都是完全允许的。」；片段外（[二级]）「如果完全按照以上缠中说禅操作模式，就不存在这个问题了。」
- 利润率口径 049:74（[T1]#795），逐字：「这里所说的利润率，是指每次操作的平均利润/需要占用资金的平均时间」。

**载体与命题草图**

```lean
-- 一重 = ⟨S, ℓ, Q⟩（CONTEXT.md:24）；规模 = 该级别容量（:30）；重内单向不穿零（:29）
structure Chong where S : Symbol; ell : Nat; Q : ℚ          -- Q：专属筹码（容量）
structure ChongState (c : Chong) where cash N I R Fee : ℚ; inv : 0 ≤ N ∧ N ≤ c.Q
def Pi_ell (c : Chong) : Set Strategy :=
  {σ | σ 适应于价格滤流（同信息集）∧ 只在 Dec … c.ell 的 firstPoint/secondStrength?/thirdPoint/oscillationPoint 切点上改仓 ∧ 仓位 ∈ [0, c.Q]}
/-- 049:74 逐字：平均利润 / 平均占用时间。资金加权若要引入，作为命名选择单列 -/
def profitRate (σ) (path) : Option ℚ :=
  if ops σ path = 0 then none else some ((Σ 利润 / #ops) / (Σ 占用时间 / #ops))
/-- 含 H_info：049:52 末句与 049:64 末句写进模式本身（震荡判断能避开其后出三卖的震荡） -/
def chanMode₁ : Strategy                   -- 按 049:52、049:54、049:60、049:64
def chanMode₁⁻ : Strategy                  -- 去掉力度判断的实现（只按震荡上下沿机械操作）
Open profitMax1_pathwise : ∀ path, ∀ σ ∈ Pi_ell c, profitRate σ path ≤ profitRate chanMode₁ path
Open profitMax1_named : H_noExpand → （在某个路径类上的期望或最坏情形意义下 chanMode₁ 最大）
```

**标签**：M＋R（买卖点依赖规则），Fund 组（原典内生 L8，§4.3 G9），不属 Fin。

**预期结论**

- `profitMax1_pathwise`：可否证，即使 chanMode₁ 含 H_info、σ 限于同信息集也成立。
- `profitMax1_named`：未决。

**最小反例 A（不涉三卖，H_info 无从发挥；不计费用）**

ℓ 级端点逐段给出，每段 1 个时间单位，数据为示意，sm.py 需给出满足各点定义的底层段列：

| t | 价格 | 说明 |
|---|---|---|
| 0 | 8 | 一买，chanMode₁ 买入 |
| 1 | 12.5 | |
| 2 | 10 | |
| 3 | 12 | 三段 [8,12.5]、[10,12.5]、[10,12] 成核，[ZD,ZG] = [10,12] |
| 4 | 10.2 | |
| 5 | 12.8 | 中枢上方，chanMode₁ 全部抛出（049:64）。操作 1：+4.8，占用 5 |
| 6 | 9.5 | 中枢下方，如数接回 |
| 7 | 13.5 | 离开段 [9.5,13.5]，触核 |
| 8 | 12.6 | 回试 [12.6,13.5] 低点 > ZG，三买，满仓持有（049:52） |
| 9 | 18 | ℓ 级一卖，卖出。操作 2：+8.5，占用 3 |

- chanMode₁：平均利润 6.65，平均占用 4，利润率 1.6625。
- σ_A ∈ Π_ℓ，规则为「不持有首个中枢形成前的仓位，只在首次中枢震荡下沿买入、一卖卖出」。这是一个适应策略，在本路径上只做操作 2，利润率 8.5/3 ≈ 2.833 > 1.6625。
- 原因：049:74 的口径是「平均之比」，剔除低利润操作就能抬高比值。它与 H_info 无关，因为路径中没有三卖。

**最小反例 B（只否证 chanMode₁⁻）**

| t | 价格 | 说明 |
|---|---|---|
| 0 | 8 | 一买，买入 |
| 1–3 | 12.5, 10, 12 | 成核 [10,12] |
| 4 | 10.2 | |
| 5 | 12.8 | 抛出，操作 1：+4.8 |
| 6 | 9.6 | chanMode₁⁻ 在中枢下方接回 |
| 7 | 11 | |
| 8 | 9 | 离开段 [9,11]，触核 |
| 9 | 9.5 | 回抽 [9,9.5] 高点 < ZD，三卖，卖出。操作 2：−0.1 |

- chanMode₁⁻ 的平均利润为 (4.8 − 0.1)/2 = 2.35，低于只做操作 1 的策略的 4.8；两者平均占用时间分别为 4 和 5，利润率仍是 chanMode₁⁻ 更低。
- 含 H_info 的 chanMode₁ 不会在 9.6 接回，所以 B 不否证 chanMode₁。这正是 §4.3 G9 写的「中枢震荡做短差后出现三卖的路径」，只能用来说明 H_info 必须写进模式。

**反方意见的处置**

- 乙(1)「反例否证的是不合原文的实现」：采纳。chanMode₁ 显式含 H_info，原反例改记为对 chanMode₁⁻ 的否证（反例 B）。乙给出的另一条路「证明含 H_info 时仍成立」也已做到：反例 A 不依赖三卖，逐路径版对含 H_info 的模式照样可否证。
- 乙(2)「分母口径」：采纳。逐字取「平均占用时间」，资金加权列为命名选择。
- 乙(3)「载体缺 Q」：采纳。
- 甲「数值不自洽：核应为 [10,11]，一买不应落在 ZD 上」：采纳。重排数值，一买 8 与中枢 [10,12] 分开，各三段公共交已重算。

---

### NT-25 缠中说禅第二利润最大定理

**原典依据**

- 正本 049:72（缠师正文；[T1]#794，全行）：「缠中说禅第二利润最大定理：对于不同交易品种交易中，在确定的操作级别下，以上激进的缠中说禅操作模式的利润率最大。」
- 引出句 049:70（正文，未准入，[二级]）：「其实，同样可以用严格的方法证明」。
- 激进模式 049:68（缠师正文）：
  - 片段外（[二级]）：「还有一种更激进的操作方法，就是不断换股，也就是不参与中枢震荡，只在第三类买点买入，一旦形成新中枢就退出。」
  - [T1]#793（片段 76–152）：「例如操作级别是30分钟，那么中枢完成向上时一旦出现一个5分钟向下级别后下一个向上的5分钟级别走势不能创新高或出现背驰或盘整背驰，那么一定要抛出，为什么？」
- 049:74（[T1]#795）：「并不是说第二定理就比第一定理更牛更有意义」，以及「如果这市场就没有可操作级别的第三类买点，那也只能干等」。
- 题组：`CONTEXT.md:27`「本仓只做第一套…第二套留待选股层那条线」；总计划 §4.3 出入登记第 (5) 条「G9 的第二定理推广放 X 组，前提是换股成本为 0」。

**载体与命题草图**

```lean
-- X 组：换股跨标的，不在「重」的疆域内；载体是标的集合上的组合层策略，不用 Chong
def Pi_ell_multi (U : Finset Symbol) (ell : Nat) : Set Strategy := {σ | 适应 ∧ 只在各标的 ell 级信号切点上动作 ∧ 换股成本 = 0}
def chanMode₂ : Strategy     -- 三买买入；先到者退出：049:68「不能创新高/背驰/盘整背驰」或新中枢形成
Open profitMax2_pathwise : ∀ U paths, ∀ σ ∈ Pi_ell_multi U ell,
  profitRate σ paths ≠ none → profitRate chanMode₂ paths ≠ none → profitRate σ paths ≤ profitRate chanMode₂ paths
```

零次操作时比值为 0/0，记为 none（未定义），不比较。049:74 明说没有三买时「也只能干等」，不能给空策略指定利润率 0。

**标签**：M＋R，**X 组**（原典内生的组合层操作，不属 Fund，不属 Fin）。

**预期结论**：可否证。

**最小反例（两标的，均非空操作，不计费用）**

- 标的 A：中枢 [10,12]；离开 10.5→14；回试 14→12.5（[12.5,14]，三买，买入 12.5）；12.5→13 未创新高（13 < 14），按 049:68 在 13 抛出：+0.5，占用 1 段。此时新中枢尚未形成，因为回试后只有两段。
- 标的 B：中枢 [20,22]；离开 21→25；回试 25→22.5（三买，买入）；22.5→28；28→26；26→27.5 未创新高，同时 [22.5,28]、[26,28]、[26,27.5] 共交于 [26,27.5]，新中枢形成，在 27.5 退出：+5，占用 3 段。
- chanMode₂：平均利润 2.75，平均占用 2，利润率 1.375。
- σ_B（固定只交易标的 B 的适应策略）∈ Π_ell_multi：5/3 ≈ 1.667 > 1.375。
- 退出价按转折端点示意，实际成交在确认之后，不改变比较方向。
- 用两个标的，就落在「不同交易品种」的量词之内，不需要退化到单标的。

**反方意见的处置**

- 乙(1)「题组冲突，应归 X 组」：采纳，改归 X 组，载体不用「重」。
- 乙(2)「σ_∅ 的 0/0 约定没有原文依据」：采纳，改为未定义，并用非空策略对比。
- 乙(3)「单标的退化」：采纳，改用两标的反例。
- 甲「应在 12.2 新中枢处退出（−0.3）」：**不采纳**。按 049:68 [T1]#793，回试后的第一个向上次级别走势 12.5→13 已「不能创新高」（13 < 14），在新中枢于 12.2 形成之前就要抛出，退出价约 13，结果为盈利。甲与草稿都忽略了这条更早触发的退出规则。所以原稿「单笔亏损」的论证不成立，反例改建在「平均之比」上，结论（逐路径版可否证）不变。

---

### NT-26 缠中说禅线段分解定理

**原典依据**

- 正本 065:50（缠师正文，分界 065:56 之前；[T1]#1041，全行）：「缠中说禅线段分解定理：线段被破坏，当且仅当至少被有重叠部分的连续三笔的其中一笔破坏。而只要构成有重叠部分的前三笔，那么必然会形成一线段，换言之，线段破坏的充要条件，就是被另一个线段破坏。」
- 前提 065:48（[T1]#1040）：「线段至少有三笔，但并不是连续的三笔就一定构成线段，这三笔必须有重叠的部分。」
- 065:82 位于分界后 065:58 起的编号图解中，该图解第 3 项（065:66）含「(娇注:这个图不是缠主要表达的意思）」，像编者附录或转载，不像网友帖，改登为「编者附录或转载」，不作原文。

**Lean**：第一款已写进 `segmentBreak`（Segment.lean:181），属定义级；`segmentTrace_main_alternates`（SegLandMain.lean:679）、`segmentTrace_nonmain_alternates`（:819）；B-6 区分 067:20 与 071 的规则。

**载体与命题草图**

```lean
-- 第二款（延拓版）：有限笔列上不能要求已确认成段
Open segForms_of_threeOverlap (cfg) : ∀ pens, pens.IsChain penLinks → (∀ d', penGeometry d' pens) →
  pens[0..3) 方向交替 ∧ overlapsList pens[0].range [pens[1].range, pens[2].range] →
  ∃ ext, (pens ++ ext) 合法 ∧ ∃ s ∈ segmentTrace cfg (pens ++ ext) 0, s 起于第 0 笔
-- 第三款：「已确认终结」独立定义为 segmentBreak 在第 i 段上成立的首个位置
def ConfirmedEndAt (cfg pens start i e) : Prop := segmentBreak … 第 i 段 … 于 e 成立 ∧ e 为首个
theorem segBreak_iff_nextSeg (pens start) (ch : pens.IsChain penLinks) (hg : ∀ d', penGeometry d' pens) :
  ∀ i, (segmentTrace .main pens start)[i+1]? ≠ none ↔ ∃ e, ConfirmedEndAt .main pens start i e ∧ 第 i+1 段起于 e
```

**标签**：R(SegRuleConfig)。

**预期结论**：第三款可证（预期），端点衔接引 `segmentTrace_main_wellformed`，方向交替由 alternates 直接得出，不放进 iff 右侧。第二款延拓版未决，按 B-6 分配置判定。

**反方意见的处置**

- 甲「只有 3 笔时平凡为假；右侧『已确认终结』未定义或循环」：采纳。第二款改为延拓版，第三款给出独立的 ConfirmedEndAt，并删去由交替性直接得出的合取项。
- 乙「065:82 归属」：采纳，改为编者附录或转载。乙所说「065:62 的娇注」经核实在 065:66，已更正行号。

---

### NT-27 缠中说禅笔定理

**原典依据**

- 正本 091:28（缠师正文，分界 091:62 之前；[T1]#1364，片段 0–102）：「缠中说禅笔定理：任何的当下，在任何时间周期的K线图中，走势必然落在一确定的具有明确方向的笔当中（向上笔或向下笔），而在笔当中的位置，必然只有两种情况：一、在分型构造中。二、分型构造确认后延伸为笔的过程中。」行尾「（娇：第二条分1最后确认成笔，2最后确认不成笔）」为编者注。
- 091:30（[T1]#1365）的二元数组编码：第一个变量 1 代表向上笔、−1 代表向下笔；第二个变量 0 代表分型构造中、1 代表分型确认延伸为笔的过程中。
- 091:34（[T1]#1366，片段 0–169）：「任何的当下，都只有这四种状态，这四种状态描述了所有的当下走势。更关键的是，这四种状态是不能随便连接的，例如（1，1）之后绝对不会连接（-1、1）或者（-1，0），唯一只能连接（1，0）…」
- 077:42（[T1]#1200）：「如果前面的底高于后面的底，那么前面的划分显然是错误的，因为按这种划分，该笔是没有完成的，一个底不经过一个顶后就有一个更低的底，这是最典型的笔没完成的情况。」

**Lean**：`PenOnlineState`、`penOnlineState`（Pen.lean:298/:326）。字面「任何的当下」版已被 `refute_b7_penOnlineStateAlwaysSomeLiteral`（MainlinePenRefutations.lean:254）否证；修正版 `penOnlineState_eq_none_iff_penPivots_eq_nil`（PenInvariantsState.lean:54）已证；镜像 `inv2_penOnlineState_dual`（PenInvariantsDual.lean:708）。

**载体与命题草图**

```lean
def enc (s : PenOnlineState) : Int × Nat := (if s.dir = .up then 1 else -1, if s.phase = .extending then 1 else 0)
def Grammar091 : (Int × Nat) → (Int × Nat) → Bool    -- (1,1)→(1,0)；(-1,1)→(-1,0)；(1,0)→{(1,1),(-1,1)}；(-1,0)→{(-1,1),(1,1)}；另含自环
Open penOnline_matchesHindsight (r tie) : ∀ bars ext, IsInclusionFree (bars ++ ext) →
  (penOnlineState r bars tie).map (·.dir) = (penContaining r (bars ++ ext) (bars.length - 1)).map (·.dir)
Open penOnline_grammar091 (r tie) : ∀ bars b, 相邻两个当下读数 enc 满足 Grammar091 或相等
Open penHindsight_grammar091 (r) : 按事后笔划分逐根重建的状态序列满足 Grammar091
```

**标签**：N（不涉块规则，按笔规则 r 参数化）。

**预期结论**

- 有分型即有确定状态：已证。
- `penOnline_matchesHindsight` 与 `penOnline_grammar091`：可否证（预期）。
- `penHindsight_grammar091`：未决，预期可证。

**最小反例**：底分型确认后进入 (1,1)；下一根合并 K 线低于该底。按 penOnlineState 的 docstring，「若其极值被后续 K 线严格突破，方向回到前一笔」，读数变为 (−1,1)，违反 091:34「（1，1）之后绝对不会连接（-1、1）」；事后看该处属于继续向下的笔。按 077:42，原文自认这是「前面的划分显然是错误的」。所以 091:34 应读作对事后正确划分的约束，当下读数可以被事后改判。需在 Lean 中求值确认 penOnlineState 的实际转移。

**反方意见的处置**：乙「漏引 091:34」：采纳。补引后，否证目标明确为「在线读数是否满足 091:34 文法」，并按 077:42 注明当下划分可被改判；另立事后文法桩。

---

### NT-28 「最重要的定理」（自相似性）

**原典依据**：081:58（缠师正文，分界 081:78 之前；[T1]#1263，全行）：「本ID的理论中，有一条最重要的定理，就是有多少不同构的自相似性结构，就有多少种分析股市的正确道路，任何脱离自相似性的股市分析方法，本质上都是错误的。」本条无「缠中说禅」前缀。B-34 仅登记，判为不可证伪。

**Lean（内核已证）**

- `local_canonical_restart_cuts_iff`（LevelTowerBasics.lean:980）：对局部规范塔 t，在 `DepthShiftRank r restart k` 下，从第 k 层阶段 st 重起的 Run 恰好等于 `t.cuts.drop k`。
- 各规则实例：`carryNine_depthShiftAgreement`（CarryNineBasics.lean:1784）、`carryNine_local_canonical_restart_cuts_iff`（:1800 起）、`nocap_depthShiftAgreement`（SameLevelNoCapBasics.lean:2176）。
- 另有接口律 `LawOrderInvariant`、`LawMirrorInvariant`。在途 PR #2747 的 K1/K2 序不变性主定理未合入，只作对照。

**载体与命题草图**：不立新桩。原草稿的 `towerShift`（stageAt (n+k) ≅ shiftₖ (stageAt n)）比较的是不同粗细的层，写法有误，删去。正确形式就是上述已证定理：「以第 k 层阶段为底的塔 = 原塔去掉前 k 行」。

**剩余缺口（如实登记）**

1. 上层 Stage 不是 AltSeq，「以上层为基底」不能写成 LevelTower，只能用 Run 表述。
2. `trendTypeRule` 尚不存在于代码，§3.1 自同构行对 D1 新层的版本待 W5。

**标签**：元断言为 N，不形式化（「正确道路」没有对象定义）；内核已证。

**预期结论**：元断言不形式化；级别移位内核已证；trendTypeRule 版待 D1 落地后再证。

**反方意见的处置**：甲「『未决』已过时，式子写法有误」：采纳，撤桩并改引已证定理。

---

### NT-29 唯一分解定理（即「走势必完美」）

**原典依据**

- 101:56（缠师正文，分界 101:68 之前；[T1]#1445，全行）：「本ID理论最牛的地方，就是把仿佛毫无头绪的股票走势，给出了唯一分解定理，也就是走势必完美，这等于引进理想数，使得代数数论升堂入室一样牛。」
- 101:52（[T1]#1444）：「所谓走势必完美，就是本ID所给出的分型、笔、线段、不同级别走势类型所对应的递归函数，能将行情的任何走势唯一地分解。」
- 101:58（[T1]#1446）：「分型等于递归函数的a0，这完全可以随意设计，如何设计都不会影响到唯一分解定理的证明。」
- 084:30（[T1]#1295，全句）：「本ID的理论，是人类历史上第一次用100%理论推导的方式绝对地证明了走势分解的唯一性，这从上面关于笔、线段等分解的唯一性证明就明白，世界有哪种交易理论，是按这种绝对推理的方式构成的？」它的直接对象是笔与线段层，只作走势类型层的旁证。
- 101:54 为数学背景（正文，未准入）。

**Lean**：`CanonicalUniqueSpec`（Liveness.lean:52）、`canonicalUniqueSpec_of_det_minThree`（CanonicalTowerBase.lean:487）、`cleanSplit_canonicalUniqueSpec`（CleanSplitLaws.lean:548）；实例 `carry_det`/`carry_minThree`、`nocap_det`/`nocap_minThree`；B-32、B-4。

**载体与命题草图**

```lean
example (ex : History P → AltSeq P) : CanonicalUniqueSpec (carryNineRule CarryNineParams.default) dir ex :=
  canonicalUniqueSpec_of_det_minThree ex carry_det carry_minThree
```

**标签**：R（满足 DeterministicRule ∧ MinThree 的规则）。

**预期结论**

- 局部规范塔唯一：已证。
- 101:58「a0 随意设计不影响唯一分解」：平凡。唯一性对每个底层逐点成立，证明体 `intro _laws h; exact localCanonical_exists_unique …` 没有用到抽取器的任何性质。不同抽取器给出不同底层，各自唯一，这并不表达「设计不影响」的实质内容。
- 一切合法分解唯一：同 NT-05。穷尽版在 sameLevel d = 0 时可证，carryNine 等在合法分解中不唯一（B-4）。

**反方意见的处置**

- 甲「『已证』说过头」：采纳，改为「平凡，逐点成立」。
- 乙「084:30 截掉了上下文限定」：采纳，已引全句并注明直接对象。

---

### NT-30 缠中说缠的 MACD 定律

**原典依据**

- 015:932（答疑区缠师独立帖「各位注意…」，分界 015:48 之后；无提问头，帖尾时间戳 015:936「(2006-12-12 21:14:35)」；[二级]）：「告诉大家一个缠中说缠的MACD定律：第一类买点都是在0轴之下背驰形成的，第二类买点都是第一次上0轴后回抽确认形成的。卖点的情况就反过来。」
- 同帖 015:934：「关于这个定律以及其他问题，以后会在专门说MACD时更详细地解说，这里可以先看着。」
- 015:1002、015:1066 为重贴，015:1184、015:1242 为网友引用。
- 正文中相关的只有 103:22（[T1]#1473）「就一个最简单MACD指标，0轴分为多空主导」。
- 口径差异登记：本条属早期答疑（与 015:172 编者注所说的早期一买口径同期），主线 `firstPoint` 只要求以该点结束的下跌趋势块加背驰判定，与 MACD 零轴位置无关。按 #2336 的口径只作旁证。

**载体与命题草图**

```lean
def dif (p : EmaParams) (xs : List ℚ) (t : Nat) : ℚ := ema p.fast xs t - ema p.slow xs t     -- 沿用 Chan.Proxy.Macd
-- 坐标映射：第 0 层 cut k → 底层 AltSeq 端点 k → K 线下标 barOf k（由抽取器的转折点表给出）
def barAt (ex) (k : Nat) : Option Nat := …
Open macdLaw_first : firstPoint d (J h) .up cut = true → ∀ b, barAt ex cut = some b → dif std prices b < 0
Open macdLaw_second : isSecondBuy d (J h) cut = true → ∃ b₀ b₁ b₂, barAt ex (cut-2) = some b₀ ∧ barAt ex cut = some b₂ ∧
  b₀ < b₁ ∧ b₁ < b₂ ∧ dif 在 b₁ 自 b₀ 以来首次上穿 0 ∧ 回抽确认于 b₂
```

**标签**：M（ChanDyn/M 层，不属 Fin）。

**预期结论**：第一款可否证（预期）；第二款未决。

**证明思路与反例构造**

- 先走一段斜率 +1 的长上涨（EMA12/26 稳态 DIF = 12.5 − 5.5 = 7；模拟 0..60 时 t = 60 处 DIF ≈ 6.88），再接一段短促、完成两枢下跌趋势的走势，DIF 来不及转负。
- firstPoint 的结构要求「枢 3 段 + 连接 ≥ 1 段 + 枢 3 段 + 离开 ≥ 1 段」≥ 8 段。在「AltSeq 端点即 K 线」的玩具口径下至少 9 根；在真实分型–笔口径下每笔跨多根 K 线，下界更大。
- 反方甲给的 9 根示意序列 57,59,56,58,52,54,51,53,50 已复算，末端 DIF ≈ +2.84，只验证了 DIF 符号方向。但按 maxExt 粗算，第一枢会把 [56,58]、[52,58] 两段作为延伸吞入，DD₁ = 52 ≤ 第二枢 GG，按 zZone 外缘 gapDown 未必构成 downtrend；若窗口从斜坡段起算，斜坡 [0,60] 还会进入第一枢。具体价格列须由出题引擎在 ℚ 上重给，并用 `Chan.Proxy.Macd` 求值核对。

**反方意见的处置**：甲「6–8 根不可能，coord 映射未给」：采纳。根数改为 ≥ 9（玩具口径），给出 barAt 映射。另补一条：甲的示意序列只能作为 DIF 方向的证据，不能作为一买见证。乙「早期口径与主线差别要登记」：采纳。

---

### NT-31 缠中说禅定律（转折性上涨 ⇐ 下跌+盘整+下跌）

**原典依据**

- 016:354（缠师答疑回复，分界 016:80 之后；[二级]）：「再告诉各位一个缠中说禅定律：任何非盘整性的转折性上涨，都是在某一级别的"下跌+盘整+下跌"后形成的。下跌反之。」
- 016:462、016:536 是网友引述，不是缠师重贴：016:462 在 016:460「[匿名] 阿Q2006-12-14 16:37:52」帖内，016:536 在 016:532「我是阿q…」帖内，该帖又转引了「缠中说禅2006-12-14 16:37:52」。
- 级别：016:542（缠师答疑回复，[二级]）：「不对，不一定是低一级别的，同级别的也可以。高一级别的也可以。所以是某一级别。」
- 逆命题的问答：
  - 016:546（网友）：「所以这只是非转折性上涨（下跌）的一个必要而非充分条件？」
  - 016:550（缠师答疑回复，[二级]）：「不对，你这样的思维，又把级别给忘掉了。某一级别的"下跌+盘整+下跌"后，也必然导致某级别的非盘整性的转折性上涨。」
  - 016:552（缠师答疑回复，[二级]）：「但关键是级别，例如这个上涨只是在1分钟图上出现，那就不一定有意义了，这才是关键所在，和什么充分必要无关。」
- 正文旁证：017:78（[T1]#152）驰宏锌锗一例「构成标准的“下跌+盘整+下跌”的走势」。
- 「非盘整性的转折性上涨」未定义，须先挂定义票（FM-09 A-1 #4）。

**载体与命题草图**

```lean
-- 读法（待定义票裁定）
def DCD (m p : Nat) : Prop := ∃ 第 m 层相邻完成块 b₁ b₂ b₃, 类型依次为 (downtrend, consolidation, downtrend) ∧ coordAt t m b₃.stop = some p
def TurnUp (n p : Nat) : Prop := ∃ 第 n 层相邻完成块 a b, classifyTrend a = some .downtrend ∧
  classifyTrend b = some .uptrend ∧ coordAt t n a.stop = some p
Open law016_forward : TurnUp n p → ∃ m, DCD m p                -- m 不限高低（016:542）
-- 逆命题：「某级别」可低到最低级别；在任一级别兑现即算成立（016:550、016:552）
Open law016_converse : ∀ x, DCD m p → ∃ n t, TurnUp n p 在 prefixOf x t 上成立
Open law016_converse_live : LivenessHyp … → （同上）
```

**标签**：R(rule)＋H（逆命题）。

**预期结论**

- 正向：未决，待定义。
- 逆向无假设：可否证。
- 逆向带活性：可否证候选（预期），待核。

**最小反例**

- 逆向无假设：DCD 完成后 x 恒为常值，任何级别都不产生上涨块。
- 逆向带活性的候选：DCD 后 x 在末枢核内无限窄幅震荡。carryNine 下每 9 段闭合一个盘整或升级块，各块中枢都重叠，不出现 gapUp 的两枢；noCap 下块永不完成。所以任何级别都没有「下跌 → 上涨」交界。还需核实：在最低级别上，这种窄幅震荡是否已被原文视为「不一定有意义」的上涨（016:552）。若是，逆命题的原文义本身就不排除这种情形，此处只能登记为读法分歧。

**反方意见的处置**

- 乙「逆命题截引、漏 016:552；016:462/536 归属」：采纳。完整引用 016:546–552，桩中写明「某级别」可低至最低级别；两行改记为网友引述，已核帖头。

---

### NT-32 未陈述的缠中说禅定律（盘整高低点如何形成）——出处推断

**原典依据**

- 016:578（答疑区缠师独立帖，[二级]）：「该问题的答案也构成一条缠中说禅定律。」对应问题 016:576「某一级别中盘整低点是如何形成的」。
- 推断出处（待独审确认）：017:92 正文作业三（未准入，[二级]）「3、 盘整的高低点是如何造成的。」以及 018:58 正文。
- 018:58 分两段准入：
  - [T1]#199（片段 0–127）：「由此，上一章作业三“盘整的高低点是如何造成的”就有了相应的答案：无论离开与返回的走势类型是何种级别的，在站最低级别上看，例如把1分钟图当成最低级别，那么最后连接离开与返回走势类型连接处的最低级别图，只能有两种可能：三根以上1分钟K线的来回重叠震荡后回头；」——第一种情况在 T1 内；
  - 片段外（[二级]）：「二、1分钟K线无三根以上K线重叠的V型走势。对于第一种情况，这几根重叠K线最极端那根的极端位置，就构成盘整中的高低点，一般来说，这种情况比较少见；对于第二种情况，这个V型尖顶那根K线的极端位置就构成盘整中的高低点，这种情况十分常见。」
- 018:60 的娇注为编者注。
- 018:58 本身没有称之为「定律」，016:578 → 018:58 的指认是推断。

**载体与命题草图**

```lean
-- 对象：离开段与返回段交界处、最低级别的原始 K 线（不是合并 K 线；用 MergedBar 属改造，差异登记）
theorem consolExtremeDichotomy (bars : List (RawBar ℚ)) (k : Nat)
    (hk : k 为离开与返回交界处的极值 K 线) (h0 : 0 < k) (h1 : k + 1 < bars.length) :
  (∃ i, i ≤ k ∧ k ≤ i + 2 ∧ i + 2 < bars.length ∧ overlapsList bars[i].range [bars[i+1].range, bars[i+2].range]) ∨
  ((¬ ∃ i, …) ∧ bars[k-1].lo > bars[k].lo ∧ bars[k+1].lo > bars[k].lo)      -- 底的情形；顶对偶
Open-empirical consolExtremeFrequency : 第一种情况的比例 < 第二种（「一般来说」「十分常见」）
```

**标签**：N。

**预期结论**：二分可证，但平凡：第一支用排中律；第二支的 V 形由 k 的极小性得出，若用原始 K 线还需处理相等低点，与第一支无关。频率部分不形式化，记入 Open-empirical，保留「一般来说」「十分常见」限定。

**反方意见的处置**

- 甲、乙「层级标错：T1#199 片段已含第一种情况」：采纳（已核 author_spans [[0,127]]）。
- 乙「对象被改成 MergedBar」：采纳。载体改为交界处的最低级别原始 K 线，MergedBar 改造登记差异。
- 甲「端点越界与 Nat 下溢」：采纳，加 0 < k、k+1 < 长度。
- 乙「原文未称定律」：采纳，出处推断保持「待独审」。

---

### NT-33 缠中说禅短差程序

**原典依据**

- 014:42（缠师正文，分界 014:62 之前；[T1]#45，片段 0–55）：「缠中说禅短差程序就是：大级别买点介入的，在次级别第一类卖点出现时，可以先减仓，其后在次级别第一类买点出现时回补」。
- 014:56（正文，未准入）为重述。
- 014:60（[增补]#1607）：「注意，该定律和程序都要注意版权」，把它与买点定律并列。
- 014:250 为答疑区重贴。
- 名称后缀为「程序」，不在主正则内；按 D3 类型属「操作规则」。
- 「可以先减仓」是许可而不是义务。短差不另立一重，只改主重的仓位（`CONTEXT.md:26`）。

**载体与命题草图**

```lean
structure SDState where pos : ℚ; cap : ℚ; phase : Bool          -- phase = 已减仓；初值 phase = false
def sdStep (δ : ℚ) (s : SDState) : Event → SDState
  | .subFirstSell => if !s.phase then { s with pos := s.pos - δ, phase := true } else s
  | .subFirstBuy  => if s.phase then { s with pos := min s.cap (s.pos + δ), phase := false } else s
  | _ => s
theorem shortDiff_withinChong (h0 : 0 ≤ s₀.pos ∧ s₀.pos ≤ s₀.cap) (hδ : 0 ≤ δ ∧ δ ≤ s₀.pos) (hp : s₀.phase = false) :
  ∀ evs, 0 ≤ (evs.foldl (sdStep δ) s₀).pos ∧ (evs.foldl (sdStep δ) s₀).pos ≤ s₀.cap
-- 费用模型须指定
theorem shortDiff_costNonInc_fixed (fee : ℚ) : 一回合（卖价 s、买价 b、数量 δ、每笔固定费用 fee）结束时 N 不变 ∧
  (C 不增 ↔ δ * (s - b) ≥ 2 * fee)
theorem shortDiff_costNonInc_prop (f : ℚ) (hf : 0 ≤ f ∧ f < 1) : 比例费率 f 下 (C 不增 ↔ s * (1 - f) ≥ b * (1 + f))
```

**标签**：R(rule)＋N（会计部分）。Fund 组，对应 §4.3 G2。

**预期结论**：`shortDiff_withinChong` 可证；两条成本条件可证（初等代数）。

**证明思路**：仓位不变量取「phase = false ⇒ pos ≥ δ」，再加 cap ≥ s₀.pos ≥ δ，对 evs 归纳。成本条件：固定费用下回合净现金为 δ(s − b) − 2·fee；比例费率下为 δ·s·(1 − f) − δ·b·(1 + f)。

**反方意见的处置**：甲「初始 phase 未说明；固定费用下是初等代数，不应标未决」：采纳。写明初值，按两种费用模型分别给出并改标可证。

---

## 3. 附录

### 3.1 抽取口径（沿用起草阶段，有更正）

- 原典共 109 篇（000–108）。其中 100 篇有分界行；000–006、046、085 共 9 篇没有，对所有正则零命中。
- 主正则 `缠中说禅[^，。：:“”]{0,20}(定理|定律|原则)` 命中 65 行：正文 34、答疑 31，正文命中分布在 16 课（反方乙已复现）。
- 扩展式（加入异写「缠中说缠」「缠中说蝉」与「原理」「程序」后缀）命中 86 行；独立的「定理|定律」命中 157 行。
- 更正：035:24 的「这分解定理一定成立」**不是**误命中，它字面就是在说分解定理，所指为定理二（见 NT-03、NT-04）。

### 3.2 归属更正汇总

| 行 | 原标注 | 更正 |
|---|---|---|
| 015:172 | 娇注 | 编者注「(注：…」 |
| 016:462、016:536 | 缠师重贴 | 网友（阿Q）引述 |
| 065:82 | 网友帖 | 编者附录或转载（同组 065:66 有娇注） |
| 078:266 | 数学区间套类比 | 网友提问行，内有疑似回复，混排待切分 |
| 044:22 | [增补]#1647「只有标题故 reject」 | 两路分歧（甲 reject、乙 clean），严格交集判 reject |
| 020:42 引出句 | 截断未标省略 | 补「…」，[二级]（T1#258 片段外） |
| 024:16 引出句 | T1#361 片段外 | 在 [T1]#361 片段 120–204 内 |
| 018:58 第一种情况 | 片段外 | 在 [T1]#199 片段 0–127 内 |
| 021:22「所谓100%安全…」 | （反方乙标）未准入 | 在 [T1]#279 片段 125–173 内 |

网友帖清单在起草稿基础上补入 016:462、016:536。

### 3.3 准入清单（交 T 线下一批）

- 承载具名定理但未准入的正文行或片段：014:54、014:56、017:20、017:64、017:74、017:92；018:30、018:32、018:34；018:50 句尾「的走势类型。」、018:52 前段、018:58 第二种情况与两句频率判断、018:62；020:38 引出句、020:42 末句；020:60 前缀及卖点半句（单此一处就影响第三类卖点的引用层级）；021:42 前段「所以盘整的情况下，中枢下也不必然产生买点」；024:16「究竟逆转多少」一句；029:14 前段、029:30「最弱的反弹」一句；035:22 后段、035:24 前段、035:28 定理一引述、035:36 末句；038:18「但对已完成走势类型连接进行相应的分解」、038:22 后半句；043:20 后段；049:56、049:64 前后两段、049:68 前段（激进模式的定义句）、049:70；053:20 前段；101:54。
- 首出与别称在答疑区的，走 tier2 准入：016:988/990、015:170、015:932、016:354、016:542–552、016:578、019:130、019:274、022:686、029:362、029:92、037:263、052:552。

### 3.4 只登记、不建桩

- 泛指或别称：019:18、019:32；089:30（所指不确定，交独审）。
- 数学类比的「区间套定理」：027:36（前段）、027:50、028:274/276/286、027:320/324/334（重贴）。
- 数学或元陈述：084:18（勾股定理）、101:54、063:18、017:62、017:74。
- 105:600「经济理论严格推导出来的…定律」：答疑区，属经济学。
- 不带「缠中说禅」前缀的「原则」约 50 处（如 008:48、072:22、065:20、077:62），交 D3 普查按「操作规则 / 元方法」另收。
- 板块强弱指标（106:40）、趋势力度（015:38/42）：属指标或定义，未入表（FM-09 A-1 #3、#24）。

### 3.5 扩展层防火墙与题组

- 本表没有一条属于 Fin；没有引用任何 Fin 结论作为原典依据。
- Fund（原典内生 L8，重内）：NT-24、NT-33。
- X 组（原典内生的组合层，跨标的）：NT-25（修订由 Fund 改归）。
- M/ChanDyn：NT-16、NT-18、NT-19、NT-20、NT-30。
- 纯结构、只依赖比较结果，可直接放非 Fin 主题的：NT-02、NT-04、NT-08、NT-09 弱版、NT-11 逆否版、NT-14、NT-15、NT-26、NT-32，以及 NT-06、NT-07 的 shape 版。
- 在途 PR #2744、#2746、#2747 只作对照，不作依据。

## 4. 统计

**条目**：33 条全部保留。对照表要求每个具名定理都有一行，被否证或平凡的部分改在条目内处理。

**删去的陈述（4 条）**

1. NT-07 `trendTurnLaw_struct`：同义反复。
2. NT-16 `bspCompleteness_naive`：撤出否证队列，只登记为非原文读法。
3. NT-19「序层子命题」：由切点嵌套直接得出，平凡。
4. NT-28 `towerShift`：内核已证，写法有误，改引现成定理。

**改为否证、分离或加强式登记（6 处），不再记作原文被否证**

- NT-01 的 x t = t；
- NT-10 规则丙；
- NT-12 carryNine 九段；
- NT-13 单调延拓；
- NT-16 无假设模态版（空真）；
- NT-24 反例 B（只否证 chanMode₁⁻）。

**撤回的候选反例或预期（5 处）**

- NT-05「起切点不同的两种合法切法」；
- NT-12「noCap 可证（定义级）」；
- NT-22 noCap 九段反例；
- NT-23 原非充分性见证；
- NT-25 σ_∅ 与单笔亏损论证。

**新增陈述**：`principleTwo_ledger`、`zigzag_four_has_seed`、`sameLevel_coversFromStart`、`levelCont1_online`、`levelCont2_iff_upper`/`_block`、`trendTurnLaw_shape_lower`、`divReversal_extent`、`secondPointFromLowerDiv`、`typeDecompPrinciple_upgradeAligned`、`penOnline_grammar091`、`penHindsight_grammar091`、`firstPoint_oscillationPoint_disjoint`、`shortDiff_costNonInc_prop` 等。

**反方意见处置**

- 反方甲 27 条：26 条采纳；1 条部分采纳（「NT-24/NT-25 数值」一条：NT-24 部分采纳，NT-25 的退出点不采纳，理由见 NT-25）。
- 反方乙 21 条：全部采纳，其中 NT-16 一条附带 1 处层级反向更正（021:22 的「所谓100%安全…」在 [T1]#279 内）；「零散错误」一条中 065:62 的行号更正为 065:66。

**修订后预期结论分布（按陈述计，近似）**

- 已证或定义级：约 14 条。
- 可证（预期）：约 12 条。
- 可否证（含预期）：约 16 条。
- 未决：约 28 条。
- 不形式化或 Open-empirical：2 条。

### 4.1 建议优先级（修订）

1. **短证明**：NT-02 别名与账本版、NT-04 桥接、NT-08、NT-09 弱版、NT-11 逆否版、NT-14 审计层边界、NT-15、NT-26 第三款、NT-32、NT-33 全部、NT-05 的 d = 0 穷尽唯一。
2. **快速否证或分离（已有具体数值或构造）**：NT-01 已开始版（常值延拓）与 noCap 带活性版（周期震荡）、NT-05 覆盖性（0,10,−5,−1）、NT-13 加强读法、NT-16 反向安全性、NT-24/NT-25 逐路径版（平均之比）、NT-31 逆向无假设版。
3. **先用 sm.py 核验再下结论**：NT-03（carryNine 途径二无类型块）、NT-09 minSeed 跨界窗口、NT-12 九段见证的确认状态、NT-22 新构造与升级块对齐、NT-27 在线读数转移、NT-30 一买见证（≥ 9 根且 gapDown）。
4. **依赖定义票**：NT-31（非盘整性转折性上涨）、NT-12/13/22 共用的「更大级别中枢」两谓词、J 族参数（结构内蕴力度默认值）。
