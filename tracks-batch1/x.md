# X 轨（截面）batch1 修订稿：106 九类分级、板块强弱、聚合与比价

**范围与依据。** 本稿是 X 轨第一批陈述根据两路反方意见修订后的定稿。范围对应总计划 v3.1 草案（`/home/workspace/fm/FM-MASTER-PLAN-v3-draft.md`）的以下部分：§3.1 (b) 的「比价系统」「板块到个股递归」两行；§2 的 L9（截面）与 X3（指数构造）；§4.3 出入登记第 (5) 条交给 X 组的第二利润最大定理推广；D2（扩展层防火墙）与 D4（多标的组合层操作归 L8，不进入「重」的内部）。§4.2、§4.4 的期权件不属本稿，只在「依赖与防火墙」一节涉及其中的纯结构件。

**约定。**
- 原典只用 `docs/chanlun/text/blog/`。引文写「课号:行号」，逐字，标作者归属与证据层级：[T1] 表示 `formal_math/sources/admit/candidate/tier1_candidate.jsonl` 有该行，且引文落在其字符区间内；[增补] 表示 `admit-supplement` 有该行；其余标 [二级]。网友提问与编者注不作原文。
- 词汇以 `CONTEXT.md` 为准。「重」= ⟨一个标的 S，一个操作级别 ℓ，一份专属筹码 Q⟩（`CONTEXT.md:24`）。
- 标签 U / R(rule) / M(model) / N 同总计划 §3。
- 落位：`Xsec` 指新开的非 Fin 主题 `ChanLab.Xsec`（`{Proved,Refuted,Open}/Xsec/`），只收 L9 原典对象（classOf、sectorStrength、比价），以及只依赖比较结果的纯结构件。`Fin` 指 `ChanLab.Fin`，收 §2 X3 的指数构造、比值序列接口与证书传递。Fin 可以导入 Xsec，反之不行；Fin 的结论不得引作原典依据。本稿给落位建议，由主控裁定。
- 类号：`classOf` 取值 v : Fin (m+1)，记作「第 v+1 类」；m = 8 时为第 1 至第 9 类。系统 (p₁, …) 表示均线周期组；S8 = (5,13,21,34,55,89,144,233)。没有另外注明时，数值见证用点 K 线（lo = hi = px）、SMA、收盘判据 px ≥ ma。

**核验状态。** 本轮对全部数值见证重新做了有理数复算，包括反方给出的新数据。K 线包含合并按主线 `klineNormalize` 与 `mergePair` 的规则模拟，分型按 `classifyTriple`（高低两端同时严格比较）判定，笔对按 `ValidPenPair` 的各子句逐条检查。没有运行 lake、lean、cargo，所以文中「可证」「可否证」都还待 Lean 核验；凡依赖 `parsePens` 实际输出的地方另标「待 decide」。

**修订总述。** 两路反方共提出 29 条意见（反方甲 15 条，反方乙 14 条），处置结果如下：
- 全部或部分照改：28 条。
- 不照原方案、改用等价或更强的处置：1 条。X4.1 不采用「地位名次是双射」的前提，因为 073:42 [增补] 允许双龙头；改用允许并列的弱序，在无并列时退化为反方甲的版本。
- 删去的陈述：X4.3 的 `sectorStrength_factors`。它取 f := sectorStrength 即可成立，内容全由类型签名给出。
- 改为否证条目或改定状态的陈述：X1.3 的 OneStep 改名为 StepBound，降为附带否证；新增 MinDwell 与带调整前件的 Dwell 两条否证。X3.4(a) 由「已否证」改为 Open。
- 新增：X4.6（第二利润最大定理推广的 Open 桩），以及 X1.2、X1.6 中的若干子命题。

## 落位与结论总表

| 编号 | 主题 | 标签 | 落位 | 预期结论 |
|---|---|---|---|---|
| X1.0 | 载体与六参数 | M | Xsec | 定义项 |
| X1.1 | 六参数都会改变输出 | M | Xsec | 可证，7 个数值见证 |
| X1.2 | 读法 A/B/C 与 106:30、106:34 的相容条件 | M | Xsec | 可证，含 4 个数值见证 |
| X1.3 | 时间单调；106:38 停留时长 | M | Xsec | 单调可证；StepBound、MinDwell 2、Dwell D（D ≥ 2）可否证；笔口径 Open；经验断言 Open-empirical |
| X1.4 | 第 9 类与「当下在全部均线之上」 | M | Xsec | 可证 |
| X1.5 | classOf 不是序型不变量 | M | Xsec | 可否证 |
| X1.6 | 106:16 笔的反弹必触及 5 日线 | R × M | Xsec（线段推论除外） | 主命题可证；紧性、收盘版、EMA 版可否证；包含情形预期可否证（待 decide）；线段推论待定 |
| X1.7 | 分级层的聚合不可能 | M | Fin | 可否证 / 可证 |
| X2.1 | 正组合的笔序列不是成分序信息的函数 | R | Fin | 可证（否定存在性） |
| X3.1 | 共序型 ⇒ 正组合同序型 ⇒ 结构相同 | U | Xsec | 可证（依赖 #2747） |
| X3.2 | 指数 K 线合成口径 | M | Fin | 正向可证；去前提可否证 |
| X3.3 | 主导成分证书 | U / R | Fin | U 版可证；R 版 Open |
| X3.4 | X3.1 的锐度 | (a) R(RRule) 或待定；(b) U 或 R(具体规则) | Fin | (a)(b) 均为 Open，预期可否证 |
| X4.1 | 比价：行业内不一致关系 | N | Xsec | 定义项；四条附带命题可证 |
| X4.2 | 比价是序层对象；与比值序列的接口 | N | (1) Xsec；(2) Fin | 可证 |
| X4.3 | 比价不由价格史决定 | N | Xsec | 可证（平凡） |
| X4.4 | 比价变动与热点轮动互不决定 | N | Xsec | 可证 |
| X4.5 | 经验断言登记 | — | Xsec | Open-empirical ×4 |
| X4.6 | 第二利润最大定理的多标的推广（新增） | R(r)，r 待定 | Xsec | Open |

---

## X1.0 载体与六参数（定义项）

- **标签**：M。**落位**：Xsec。

```lean
namespace ChanLab.Xsec
open Chan.Defs.Order Chan.Defs.Base Chan.Proxy

/-- 主线 `Bar` 没有收盘价，均线输入价 px 须外加（P1 的子参数；原文没写取收盘价）。 -/
structure Kc where
  bar : Bar ℚ
  px : ℚ
  inside : bar.lo ≤ px ∧ px ≤ bar.hi

inductive MAKind | sma | ema (seed : EmaSeed)                       -- P1

/-- P2：逐时刻「攻克」判据。strict 是并列（等号）口径子参数。 -/
inductive Conquer
  | intraday (strict : Bool)       -- false：触及 hi ≥ ma；true：盘中突破 hi > ma
  | close (strict : Bool)          -- false：px ≥ ma；true：px > ma
  | hold (k : ℕ+) (strict : Bool)  -- 以 t 结尾的连续 k 根收盘站上（t+1−k .. t）；旁证不支持，保留为候选

structure MASys (m : ℕ) where                                        -- P4：外生输入
  period : Fin m → ℕ+
  mono : StrictMono period

inductive Short | partial | undefUnconq | exclude                     -- P6

/-- P3：当下 n 的「本次反弹」起点。不晚于 n，且只读 [0, n] 上的 K 线。 -/
structure Anchor where
  f : (ℕ → Kc) → ℕ → ℕ
  le : ∀ h n, f h n ≤ n
  causal : ∀ h h' n, (∀ t ≤ n, h t = h' t) → f h n = f h' n

structure ClassParams (m : ℕ) where
  sys : MASys m
  kind : MAKind
  rule : Conquer
  short : Short
  anchor : Anchor

/-- 数据充足：t 时已有不少于 period 根。 -/
def warm (cp : ClassParams m) (i : Fin m) (t : ℕ) : Prop := (cp.sys.period i : ℕ) ≤ t + 1

/-- sma ↦ smaSeq (period i) (px ∘ h) t；ema s ↦ emaSeq (EmaParams.ofPeriod (period i) s) (px ∘ h) t。
    ¬warm 时：partial 照算（smaSeq 以实有根数为分母，emaSeq 从首根递推）；undefUnconq 与 exclude 取 none。 -/
def ma (cp : ClassParams m) (i : Fin m) (h : ℕ → Kc) (t : ℕ) : Option ℚ

/-- ma = none 时为假。intraday 比较 (h t).bar.hi，close 比较 (h t).px；
    hold k：k ≤ t+1，且 t+1−k .. t 的每一根都满足 close 判据。 -/
def conqAt (cp : ClassParams m) (i : Fin m) (h : ℕ → Kc) (t : ℕ) : Prop

def conq (cp : ClassParams m) (i : Fin m) (h : ℕ → Kc) (now : ℕ) : Prop :=
  ∃ t, cp.anchor.f h now ≤ t ∧ t ≤ now ∧ conqAt cp i h t

/-- 读法 A：最小的未攻克下标，全部攻克则取 m。
    short = exclude 且最长周期线在 now 时 ¬warm，则取 none。要求 m ≥ 1。 -/
def classOf (cp : ClassParams m) (h : ℕ → Kc) (now : ℕ) : Option (Fin (m+1))

/-- P5：板块 B 外生。B' = {s ∈ B | classOf ≠ none}；B' 非空时取 (Σ_{s∈B'} (classOf s + 1)) / |B'|，否则 none。 -/
def sectorStrength (cp : ClassParams m) (B : Finset S) (H : S → ℕ → Kc) (now : ℕ) : Option ℚ
```

**精确中文。** 一只股票在当下 now 的类别，是本次反弹起点到 now 之间从未被攻克过的、周期最小的那条均线的序号；8 条均线全部被攻克过，则为第 9 类。板块强弱指标是板块内有定义的成分股类号的简单平均。六个参数是：
- P1：均线类型与输入价。
- P2：逐时刻攻克判据，含并列口径。
- P3：反弹起点。
- P4：均线组。
- P5：板块划分。
- P6：数据不足的口径。

**预期结论。** 定义项，本身无真值。X1.1 证明六个参数（连同 P2 的并列子参数）都会改变输出，所以「106 缺 6 个参数」成立，不撤销。原文能定的部分有三处：P2 的时间量词；P4 的条数、类数与全市场共用；P5 的聚合方式。

**原典依据。**
- **P1 均线类型与输入价**：原文未定。
  - 106:22 [T1，缠师正文]「例如，从6124点下来，我们选择5、13、21、34、55、89、144、233参数构成均线系统」，只给周期。
  - 106:24 [二级，缠师正文]「例如，4778点就是233日均线支持下产生的」，说明实例的单位是日。
  - 间接约束见 X1.6：把 106:16 当严格命题，只在有限窗口、权重非负的均线（如 SMA）下成立，EMA 有反例。这个约束只管 106:16 自己的用词。
  - 复用主线 `smaSeq`、`emaSeq`（`formal_math/Chan/Proxy/Ema.lean:55`、`:49`）。
- **P2 攻克**：
  - 时间量词原文已定。106:30 字符 0–61 [T1，缠师正文]「分类的原则是本次反弹目前为止未曾攻克的最小周期均线」⇒ ∃ t ∈ [起点, now]。
  - 逐时刻判据原文未定。候选集为 {触及 hi ≥ ma，盘中突破 hi > ma，收盘站上 px ≥ ma 或 px > ma，以 t 结尾的连续 k 根站稳}；并列口径单列为子参数 strict。
  - 106:26 [二级，缠师正文]「如果不能突破甚至不能触及」，把突破与触及分成两档，触及是较弱的一档。把「攻克」读成触及，与这一区分有张力；但原文没有把「攻克」等同于其中任何一档。
  - 106:16 [T1] 的「碰到」出现在笔的最少延伸语境里，只约束 X1.6，不传给 106:30 的「攻克」。106:34 [二级，缠师正文] 的说法是「而大盘最大周期均线只站上21日」。
  - 090:174 [二级，课间解盘，位于 090:52 正文分界之后]：「昨天明确说了“大盘大反抽的最终确立，以10日线的站稳为标志。”今天早上前30分钟，这10日线就被攻克了，然后后面的上涨，就是顺理成章的事情了。」同帖标题 090:168 为「长阳突破10日线，大反抽确立」，正文又说「现在这反抽刚确认」。作者把当日的攻克当作满足了确立条件，所以从这里读不出攻克与站稳的分离。「前30分钟」是盘中时点，对纯收盘读法不利，倾向盘中类判据。只作旁证。
  - 091:126 [二级，课间解盘，位于 091:62 正文分界之后]：「今天大盘攻克5032点，初步任务完成……下一步，就是要站稳5032点」。这里把攻克与站稳分开了，但对象是点位，不是均线。它是排除「攻克 = 多日站稳」读法的主要旁证，强度有限。所以 hold k 保留为候选，标「旁证不支持」。
- **P3 反弹起点**：确定起点的算法原文没有给。
  - 106:14 [二级，缠师正文]「以反弹为例子说本节，调整的只要反过来就是。」只给出对偶。
  - 截面口径的语境倾向：106:30 [T1] 的「本次反弹」承接 106:26 [二级]「由此可见，55日（89日很快将与之缠绕）是本次反弹真正的试金石」，指的是大盘这一轮反弹；106:34 [二级] 在同一轮反弹下给各股与大盘归类。所以打横使用时，倾向于全市场共用大盘本次反弹的日历起点（由 [二级] 语境推断），各股各取起点作为备选。
- **P4 均线组**：选取准则写不成函数。
  - 106:22 [T1]「一定要和实际已有走势相吻合」，没有给出吻合的度量。
  - 106:26 [二级]「在后面走势没出现大变化时，当然可以一直沿用」。
  - 原文确定三项：周期严格递增（「最小周期」）；m 条线分 m+1 类（106:30 [T1]「8条均线就可以分成9类」）；全市场共用一组（106:28 [增补，缠师正文]「关键我们还可以打横来用，对所有股票按此进行分类」）。
  - 所以均线组作外生参数，不建拟合函数。
- **P5 板块**：
  - 划分原文未定。106:40 [T1，缠师正文] 只说「还有一种更重要的，就是根据板块来」。
  - 聚合方式原文已定。106:40 [T1]「就是把类别数平均一下，越大越强，而这个平均类别数，可以叫缠中说禅板块强弱指标」。
- **P6 数据不足**：原文未提。
  - 主线 smaSeq 自带「起始未满窗口时，以实有根数为分母」（`Ema.lean:53` 文档串）。这里把它显式列为 P6 的 partial 取值，不默认继承。
  - EMA 没有窗口，「数据不足」统一按 warm 判定（t+1 < period）：partial 照用 emaSeq；undefUnconq 与 exclude 视为无值。

**证明思路。**
- 落位 `ChanLab/{Proved,Refuted,Open}/Xsec/`，不导入 Fin。
- 调整的对偶引理 `dual_class`：令 neg h 为逐根取负（[lo, hi] ↦ [−hi, −lo]，px ↦ −px）。SMA 与首值播种的 EMA 是线性的，ma(neg h) = −ma(h)。atZero v、priorState pre 两种播种是仿射的，种子须同时取负（atZero v ↦ atZero (−v)，pre ↦ −pre），引理加前提「seed = firstValue，或种子同时取负」。于是「本次调整目前为止未曾跌破的最小周期均线」就是对 neg h 套用 classOf。触及判据 hi ≥ ma 经取负自动变成 lo ≤ ma，不必另改。
- 值域取 Option，是为 exclude 口径留落脚处。
- Anchor 的 le、causal 两个字段使 X1.3 的单调性与 X1.4 不再需要额外前提。hold k 以 t 结尾，conq 不读 now 之后的数据。

**反方意见的处置。**
- 反方甲（X1.0 的四处定义缺口）成立，照改：
  - (a) anchor 改为结构 `Anchor`，带 `le`、`causal` 两个字段；X1.5 另加「起点对保序换价不变」的前提。
  - (b) 对偶句限定为首值播种，或种子同时取负；并注明触及判据由取负自动得到。
  - (c) hold k 明确为以 t 结尾。090:174 的读法已改（见 P2），hold k 保留为候选，注明旁证不支持。
  - (d) EMA 下的 P6 口径按 warm 判定，已写明。
- 反方乙（P2 判据与 090:174 的读法）成立，照改：
  - 候选集加入盘中突破 hi > ma，并列口径单列。
  - 090:174 改为「盘中时点旁证，不支持纯收盘读法，读不出攻克与站稳的分离」。
  - 排除多日站稳读法主要依据 091:126，并注明它说的是点位。
  - 草稿 notes 中「只在最高价触及与收盘站上两者之间」一句删去。
- 反方乙（P3 语境）成立，照改：截面起点登记为「语境倾向公共日历起点（[二级] 语境）」，各股各取起点作为备选。
- 反方乙（对偶引理只在首值播种下线性）成立，与反方甲 (b) 合并处置。

---

## X1.1 六参数都会改变输出

- **标签**：M。**落位**：Xsec。

```lean
theorem param_relevant :
  (∃ h now cp, classOf {cp with kind := .sma} h now ≠ classOf {cp with kind := .ema .firstValue} h now) ∧          -- P1
  (∃ h now cp, classOf {cp with rule := .intraday false} h now ≠ classOf {cp with rule := .close false} h now) ∧ -- P2 判据
  (∃ h now cp, classOf {cp with rule := .intraday false} h now ≠ classOf {cp with rule := .intraday true} h now) ∧ -- P2 并列
  (∃ h now cp a₁ a₂, classOf {cp with anchor := a₁} h now ≠ classOf {cp with anchor := a₂} h now) ∧                -- P3
  (∃ h now cp s₁ s₂, classOf {cp with sys := s₁} h now ≠ classOf {cp with sys := s₂} h now) ∧                      -- P4
  (∃ H now cp B₁ B₂, sectorStrength cp B₁ H now ≠ sectorStrength cp B₂ H now) ∧                                    -- P5
  (∃ h now cp, classOf {cp with short := .partial} h now ≠ classOf {cp with short := .undefUnconq} h now)          -- P6
```

**精确中文。** 六个参数中的每一个，以及 P2 的并列口径，都存在一组输入，使得只改这一个参数的取值，类别或板块强弱指标就会改变。

**预期结论。** 可证。七个合取项都有具体数值见证，本轮已全部复算。

**原典依据。** 出处同 X1.0。直接复用主线 smaSeq、emaSeq（`EmaParams.ofPeriod` 取 α = 2/(N+1)）。

**证明思路（见证）。** 均线组 m 是参数，见证只用一到两条线。
- **P1**：收盘 [10,10,10,10,1,15/2]，起点 t=4，系统 (5)。t=4 时两种均线都未被攻克（SMA5 = 41/5，EMA5 = 7，收盘 1）。t=5 时 SMA5 = 77/10 > 15/2，未攻克；EMA5（α = 1/3，首值播种）= 43/6 ≤ 15/2，攻克。所以 SMA 得第 1 类，EMA 得第 2 类。
- **P2 判据**：收盘 [10,10,10,10,1]，t=5 那根 K 线 (lo, hi, px) = (3/2, 9, 2)，SMA5(5) = 33/5。触及判据下 9 ≥ 33/5，攻克，得第 2 类；收盘判据下 2 < 33/5，未攻克，得第 1 类。
- **P2 并列**：同上，把 t=5 那根换成 (3/2, 33/5, 2)，hi 恰好等于 ma。hi ≥ ma 攻克，得第 2 类；hi > ma 不攻克，得第 1 类。
- **P3**：收盘 [10,10,10,10,1,9,2,3]，now = 7，系统 (5)。两个起点函数都满足 `Anchor.le` 与 `causal`：
  - a₁ 取 [0, n] 上收盘最低点（并列取最早），得起点 4。t=5 时 SMA5 = 8 ≤ 9，攻克，得第 2 类。
  - a₂ 取满足 t+1 ≤ n 的最近局部低点，得起点 6。t=6、t=7 的 SMA5 分别为 32/5、5，收盘 2、3 都未攻克，得第 1 类。
- **P4**：用 X1.2 的数据，收盘 10×12、30×3、12、16（t = 0..16），起点 t=15。
  - 系统 (13)：SMA13(16) = 198/13 ≤ 16，攻克，得第 2 类。
  - 系统 (10)：SMA10(15) = 81/5 > 12，SMA10(16) = 84/5 > 16，都未攻克，得第 1 类。
- **P5**：两股类别分别为 9 与 1。B = {s₁} 得 9，B = {s₁, s₂} 得 5。
- **P6**：新股收盘 1..17（t = 0..16），起点 0，用 S8。
  - partial：t=16 收 17，SMA5 = 15，SMA13 = 11，周期 ≥ 21 的 6 条线都等于 9，全部被攻克，得第 9 类。
  - undefUnconq：周期 ≥ 21 的 6 条线在 t ≤ 16 时都不满足 warm，视为未攻克；5 日、13 日线分别从 t=4、t=12 起被攻克，得第 3 类。
  - exclude：最长周期线不满足 warm，classOf = none，该股不进板块平均。

**反方意见的处置。**
- 反方甲（P6 计数）成立，照改：「5 条线」改为「6 条线」，结论不变。
- 依 X1.0 对反方乙的处置，新增 P2 并列口径一项见证。

---

## X1.2 读法 A/B/C 与 106:30、106:34 的相容条件

- **标签**：M。**落位**：Xsec。

```lean
def classA (cp) (h) (now) : Fin (m+1)   -- 最小的未攻克下标，全部攻克取 m（即 classOf 的值）
def classB (cp) (h) (now) : Fin (m+1)   -- 1 + 最大的已攻克下标，无则 0
def classC (cp) (h) (now) : Fin (m+1)   -- now 时刻不满足 conqAt 的最小下标，全部满足取 m（当下位置读法）

def H_worst (cp) (h) (now) : Prop := ∀ j, conq cp j h now → conq cp 0 h now
def H_align (cp) (h) (now) : Prop := ∀ i j, i ≤ j → conq cp j h now → conq cp i h now   -- 草稿中的 DownSet

theorem class_chain : classC cp h now ≤ classA cp h now ∧ classA cp h now ≤ classB cp h now
theorem worst_oneway : (∀ j, ¬ conq cp j h now) → classA cp h now = 0
theorem worst_iff : ((classA cp h now = 0) ↔ ∀ j, ¬ conq cp j h now) ↔ H_worst cp h now
theorem worst_current_fails : ∃ cp h now, (∀ j, ¬ conqAt cp j h now) ∧ classA cp h now ≠ 0
theorem readings_agree_iff : classA cp h now = classB cp h now ↔ H_align cp h now
theorem align_of_bearish (hr : cp.rule = .intraday _ ∨ cp.rule = .close _)
    (hbear : ∀ t, cp.anchor.f h now ≤ t → t ≤ now → ∀ i j, i ≤ j → ma cp i h t ≤ ma cp j h t) :
    H_align cp h now
theorem readings_differ : ∃ cp h now, classA cp h now ≠ classB cp h now
theorem worst_not_align : ∃ cp h now, H_worst cp h now ∧ ¬ H_align cp h now
theorem current_differs : ∃ cp h now, classC cp h now < classA cp h now
```

**精确中文。**
- 当下位置读法 C ≤ 原则句读法 A ≤ 「最大已攻克」读法 B。这条对任何判据都成立。
- 106:30 后半句「最差的一类当然就是完全在所有均线下那种」：读成单向时，在读法 A 下无条件成立；读成等价时，恰好需要 H_worst，即「攻克过任何一条均线，就攻克过最短的那条」。前提是把「完全在所有均线下」也按「本次反弹以来」来读；按当下位置读时，连单向都不成立。
- A 与 B 一致，当且仅当已攻克的均线构成前缀（H_align）。窗口内各时刻均线都呈空头排列时，H_align 成立。

**预期结论。** 全部可证。readings_differ、worst_not_align、worst_current_fails、current_differs 都有数值见证。

**原典依据。**
- 106:30 字符 0–61 [T1，缠师正文]：「分类的原则是本次反弹目前为止未曾攻克的最小周期均线，因此，8条均线就可以分成9类，最差的一类当然就是完全在所有均线下那种。」
- 106:30 字符 61 起 [二级，缠师正文]：「注意，最厉害的不一定完全在所有均线之上的，为什么？」
- 106:34 [二级，缠师正文]：「而大盘最大周期均线只站上21日，属于从最弱数起的第4类。」
- 107:68 [二级，课间解盘，位于 107:36 正文分界之后]：「这次标准地在13天线受阻，也就是一个2级力度，能否升级到3或更高，就看13天线了」。

**证明思路与见证。**
- **class_chain**：由 `Anchor.le`，now 在窗口内，所以 conqAt i now ⇒ conq i。于是 classA 所指的那条线在 now 也没被攻克，得 classC ≤ classA。若 classA = k ≥ 1，则 0..k−1 都已攻克，得 classB ≥ k。
- **worst_oneway 与 worst_iff**：classA = 0 ⇔ ¬conq 0。内层等价式的 ← 方向恒真；→ 方向是 ¬conq 0 → ∀ j, ¬conq j，等价于 H_worst。
- **worst_current_fails**：用 X1.4 的数据，收盘 [10,10,10,10,1,9,2]，起点 4，now = 6，系统 (5)。now 时收 2 < SMA5 = 32/5，当下处在全部（唯一一条）均线之下；但 t=5 已攻克，classA 为第 2 类，即最高类。
- **readings_agree_iff**：已攻克集合是前缀 {0..k−1} 时，两种读法都等于 k。不是前缀时，存在 i < j，使 j 已攻克而 i 未攻克，于是 classA ≤ i < j < classB。
- **align_of_bearish**：阈值判据下，conqAt j t ⇒ 价格 ≥ ma_j(t) ≥ ma_i(t) ⇒ conqAt i t。hold k 判据须把空头排列前提延伸到 [起点+1−k, now]。
- **readings_differ**：收盘 10×12、30×3、12、16（t = 0..16），起点 t=15，now = 16。
  - 系统 (5,13)：t=16 时 SMA5 = 118/5 > 16，SMA13 = 198/13 ≤ 16，只攻克了 13 日线；t=15 收 12，两条都未攻克。classA 为第 1 类，classB 为第 3 类。
  - S8、partial 口径：周期 ≥ 21 的各线在 t=16 都等于 14，已攻克集合为 {13, 21, …, 233}。classA 为第 1 类，classB 为第 9 类。
- **worst_not_align**：收盘 10×8、30×12、11、26（t = 0..21），起点 20，now = 21，系统 (5,13,21)。
  - t=20 时三线分别为 131/5、371/13、451/21，都大于 11。
  - t=21 时 SMA5 = 127/5 ≤ 26，SMA13 = 367/13 > 26，SMA21 = 467/21 ≤ 26。
  - 已攻克 {5 日, 21 日}：H_worst 成立，H_align 不成立。classA 为第 2 类，classB 为第 4 类，两者都不是最差一类，106:30 后半句没有被违反。
- **current_differs**：用 X1.4 的数据，classC 为第 1 类，classA 为第 2 类。

**读出。**
1. 106:30 [T1] 自身没有歧义。后半句的单向读法在读法 A 下无条件成立，等价读法只需 H_worst；两种读法都要求把「完全在所有均线下」按「本次反弹以来」读。
2. 把 106:34 [二级]「只站上21日……第4类」一般化为读法 B 时，A 与 B 一致当且仅当 H_align。106:34 一例本身分不出 A、B、C：若当时已攻克集合恰为 {5,13,21}，三种读法都给第 4 类。107:68 同样分不出。
3. 读法 C 与 106:30 [T1]「目前为止」不合，也与 106:30 字符 61 起 [二级]「最厉害的不一定完全在所有均线之上」冲突：阈值判据下，C 的最高类恰好就是「当下在所有均线之上」。
4. 建议采用读法 A；H_worst 与 H_align 登记为命名假设。前者是后半句读成等价所需，后者是 A 与 106:34 式说法一致所需。不对作者意图作归因。

**反方意见的处置。**
- 反方甲（从 iff 推出「106:30 前后两半句只在前缀条件下相容」）成立，照改：
  - 拆成 H_worst 与 H_align 两个命名假设。
  - 删去「106:30 自身有歧义」的结论，改为「106:30 [T1] 与一般化后的 106:34 [二级] 只在 H_align 下一致」。
  - 反方只给了已攻克集合层面的例子 {5 日, 21 日}，本稿补了 worst_not_align 的具体数据。
- 反方乙（漏了当下位置读法，并把「当然」解释成作者默认的前提）成立，照改：
  - 增加 classC，以及 class_chain、current_differs、worst_current_fails 三条。
  - 删去「『当然』二字表明作者默认了均线空头排列一类前提」。
  - 反方乙建议的读出「在 H_align 下两半句相容」是对的，但不是最弱条件；这里采用反方甲给出的更紧的 H_worst，两者不冲突（H_align ⇒ H_worst）。

---

## X1.3 时间单调；106:38 的停留时长

- **标签**：M。**落位**：Xsec。

```lean
theorem classA_mono (hanc : ∀ n, now ≤ n → n ≤ now' → cp.anchor.f h n = a) (hle : now ≤ now') :
    classA cp h now ≤ classA cp h now'

/-- 单步增量（附带结论，不是 106:38 的全称版）。 -/
def StepBound : Prop := ∀ cp h now, cp.anchor.f h (now+1) = cp.anchor.f h now →
    classA cp h (now+1) ≤ classA cp h now + 1
theorem StepBound_refuted : ¬ StepBound

/-- 最短停留：起点固定时，从第 N 类升到更高类至少要 d 根。 -/
def MinDwell (d : ℕ) : Prop := ∀ cp h t₀ t₁ (N : Fin (m+1)),
    (∀ n, t₀ ≤ n → n ≤ t₁ → cp.anchor.f h n = cp.anchor.f h t₀) →
    classA cp h t₀ = N → N < classA cp h t₁ → d ≤ t₁ - t₀
theorem MinDwell_two_refuted : ¬ MinDwell 2

/-- 调整谓词（命名选择，均线口径）：处在第 N 类（下标），且某条已攻克的均线被收盘跌回。 -/
def InAdjustMA (cp) (h) (t) (N : Fin (m+1)) : Prop :=
  classA cp h t = N ∧ ∃ i : Fin m, (i : ℕ) < N ∧ ∃ v, ma cp i h t = some v ∧ (h t).px < v

/-- 带前件「一旦在N类调整」的全称版。 -/
def Dwell (D : ℕ) : Prop := ∀ cp h t N,
    (∀ n, t ≤ n → n < t + D → cp.anchor.f h n = cp.anchor.f h t) →
    InAdjustMA cp h t N → ∀ t', t ≤ t' → t' < t + D → classA cp h t' ≤ N
theorem Dwell_refuted : ∀ D, 2 ≤ D → ¬ Dwell D

Open DwellPen : Prop          -- 调整谓词改用笔口径（当下处在下降笔中）时的全称版
Open RotationDwellEmpirical   -- Open-empirical，见 X4.5
```

**精确中文。**
- 同一次反弹内（起点不变），类别只升不降，所以「在 N 类调整」不会掉类。
- 类别可以一根 K 线跳两级。
- 更进一步，即使先满足「在 N 类调整」这一前件（某条已攻克的均线被收盘跌回），下一根 K 线也可以升到更高一类。
- 所以 106:38「要到N+1类，至少有很大一段时间折腾」在均线口径的调整谓词下写不成全称定理，只能作为经验断言登记。

**预期结论。**
- 单调性可证。
- StepBound、MinDwell 2、Dwell D（对一切 D ≥ 2）可否证。
- 笔口径的 DwellPen 未决。
- 原文断言登记为 Open-empirical。

**原典依据。**
- 106:38 [二级，缠师正文，未准入]：「此外，由于每类股票一旦在N类调整，要到N+1类，至少有很大一段时间折腾，所以这就给了一个轮动的最好选择」。
- 时间量词出自 106:30 [T1]「目前为止」。

**证明思路与见证。**
- **单调性**：起点固定时，conq 是在右端增长的窗口上取存在量词，所以每条均线的 conq 关于 now 单调，最小未攻克下标也单调。Anchor.causal 保证 conqAt 不读未来数据。起点一旦重置（新的一次反弹），类别可以下降，所以单调性只在同一次反弹内成立。
- **StepBound 与 MinDwell 2**：收盘 10×13（t = 0..12），t=13 收 1，t=14 收 30，起点 t=13，系统 (5,13)。
  - t=13 时 SMA5 = 41/5、SMA13 = 121/13，都未攻克，第 1 类。
  - t=14 时 SMA5 = 61/5、SMA13 = 141/13，收 30，同时攻克两条，第 3 类。
  - 一步升两级，且 t₁ − t₀ = 1。
- **Dwell D**：收盘 10×13（t = 0..12），之后 t=13..16 依次收 1、9、5、30，起点 t=13，系统 (5,13)，收盘判据。
  - t=14：SMA5 = 8 ≤ 9，攻克 5 日线；SMA13 = 120/13 > 9，未攻克。第 2 类。
  - t=15：收 5 < SMA5 = 7，已攻克的 5 日线被跌回，InAdjustMA 成立（第 2 类）。
  - t=16：SMA5 = 11，SMA13 = 135/13，收 30，攻克 13 日线，第 3 类。
  - t' = t+1 < t+D 对一切 D ≥ 2 都成立，所以 Dwell D 全部不成立。D = 1 时只涉及 t' = t，Dwell 1 平凡成立。
- **DwellPen**：一根 K 线构不成下降笔，上面的见证不直接适用，所以未决，先交出题引擎。

**反方意见的处置。**
- 反方甲成立，照改：OneStep 不是 106:38 的全称版，跳级不否证「停留很久」。被否证的命题改为 MinDwell d，给出 d = 2 的否证；OneStep 改名 StepBound，只作附带结论。
- 反方乙成立，照改：
  - 补出前件「一旦在N类调整」，定义调整谓词 InAdjustMA（命名选择），并对每个 D ≥ 2 给出带调整段的反例。
  - 笔口径的调整谓词另立 Open。
  - 引号内只放逐字原文「要到N+1类，至少有很大一段时间折腾」，删去草稿中改写过的「到 N+1 类要很长时间」。
  - X4.5 中 RotationDwell 的「全称版已在 X1.3 否证」相应改写。

---

## X1.4 第 9 类与「当下在全部均线之上」

- **标签**：M。**落位**：Xsec。

```lean
theorem aboveAll_imp_top (hnow : ∀ i, conqAt cp i h now) : classA cp h now = m
theorem top_not_imp_aboveAll : ∃ cp h now, classA cp h now = m ∧ ¬ ∀ i, conqAt cp i h now
```

**精确中文。** 当下站在全部均线之上，一定属于最高类；反过来不成立。最高类只要求本次反弹中曾经攻克过每一条线。

**预期结论。** 两条都可证。第一条对任何判据都成立。

**原典依据。** 106:30 字符 61 起 [二级，缠师正文]：「注意，最厉害的不一定完全在所有均线之上的，为什么？（各位思考一下，不要所有答案都依赖本ID，思考一次的效果比本ID说1000次答案都要好。）」原文把答案留给读者。这里的解释是由 106:30 字符 0–61 [T1]「目前为止」推出的，不当作原文答案引用。

**证明思路与见证。**
- **第一条**：取 t = now 作见证。由 `Anchor.le`，now 在窗口内。
- **第二条（系统 (5)，最高类为第 2 类）**：收盘 [10,10,10,10,1,9,2]，起点 t=4。t=5 时 SMA5 = 8，收 9，已攻克；now = 6 时收 2，低于 SMA5 = 32/5，仍属第 2 类。
- **第二条（S8）**：取 X1.1 P6 的数据（收盘 1..17），在 t=17 加一根收 10。partial 口径下仍为第 9 类，但 SMA5(17) = 72/5 > 10。这时 classC 为第 1 类（见 X1.2）。

**反方意见的处置。** 反方甲 X1.0 (a) 指出草稿须另加 hw。现在 `Anchor.le` 是字段，hw 删去；判据限制 hr 也删去，因为第一条对一切判据成立。

---

## X1.5 classOf 不是序型不变量

- **标签**：M。**落位**：Xsec。

```lean
open Chan.Defs.Path  -- OrderEmb 定义于 formal_math/Chan/Defs/Path/Symmetry.lean:22
def mapKcEmb (f : OrderEmb ℚ ℚ) (c : Kc) : Kc          -- lo、hi、px 同时换价
def AnchorOrderInv (a : Anchor) : Prop := ∀ f h n, a.f (fun t => mapKcEmb f (h t)) n = a.f h n
def OrderInvariantClass (cp : ClassParams m) : Prop :=
  ∀ (f : OrderEmb ℚ ℚ) h now, classOf cp (fun t => mapKcEmb f (h t)) now = classOf cp h now
def argminAnchor : Anchor                                -- [0, n] 上收盘最低点（并列取最早）
theorem argminAnchor_orderInv : AnchorOrderInv argminAnchor
theorem OrderInvariantClass_refuted (cp : ClassParams 1)
    (hsys : cp.sys.period 0 = 5) (hk : cp.kind = .sma)
    (hr : cp.rule = .intraday _ ∨ cp.rule = .close _) (ha : cp.anchor = argminAnchor) :
    ¬ OrderInvariantClass cp            -- 对 short 的三种取值都成立
```

**精确中文。** 对价格做严格保序换价（起点也随之不变）时，笔与线段不变，九类分级却可以改变。分级依赖价格的算术平均，不能放进只依赖比较结果的结构层。

**预期结论。** 可否证。

**原典依据。** 106:18 字符 0–115 [T1，缠师正文]：「由此可见，走势级别与均线虽然没有必然的关系，但还是有一个大致的区间对应的。」对照：主线 `klineNormalize_mapEmb`（`formal_math/Chan/Proofs/KlineBasics.lean:829`）；#2747（在途）`parsePens_mapEmb`、`segmentBase_mapEmb`。本条是否证，不必导入 #2747，对照只写进注释。

**证明思路与见证。** 点 K 线收盘 [8,7,6,1,6]，argminAnchor 在 now = 4 时给起点 t=3。
- 原数据：SMA5(4) = 28/5 ≤ 6，攻克，得第 2 类。
- 用严格增映射 f(x) = x·|x| 换价，得 [64,49,36,1,36]，起点仍为 t=3。SMA5(4) = 186/5 > 36，未攻克，得第 1 类。
- t=3 时还不满足 warm。partial 口径下两边的均线分别为 11/2 与 75/2，都大于 1；undefUnconq 口径下无值。两种口径下 t=3 都未攻克，所以结论不依赖 P6。
- 推论：T-O1 与 X3.1 的序型证书链不适用于 classOf 与 sectorStrength。

**反方意见的处置。** 反方甲 X1.0 (a) 成立，照改：加入 `AnchorOrderInv`，并把起点固定为满足它的 argminAnchor，排除「起点随换价改变」这一干扰来源。

---

## X1.6 106:16：笔的反弹必触及 5 日线

- **标签**：R（gapNI r ≥ k−1 的 PenRule 整族；k = 5 时含 old、new、sixBar 及其 disjointFractal 变体）× M（SMA，最高价触及）。
- **落位**：Xsec。线段推论依赖 #2744，落位见「依赖与防火墙」一节。

```lean
/-- 无包含时笔两端极值的最小原始间隔；a.first + 3 ≤ b.first 一项给出下限 3。old 为 4，new 为 4，sixBar 为 5。 -/
def gapNI (r : PenRule) : ℕ := max (max r.minMergedSpan 3) (r.minRawSpan + 1)

def RawInclusionFree (bs : List (Bar ℚ)) : Prop := bs.IsChain (fun a b => ¬ hasInclusion a b)

theorem upPen_touches_sma (r : PenRule) (k : ℕ+) (hk : (k : ℕ) ≤ gapNI r + 1) (pol : InitIncludePolicy)
    (h : List Kc) (hnoinc : RawInclusionFree (h.map Kc.bar))
    (p) (hp : p ∈ parsePens r (klineNormalize pol (h.map Kc.bar))) (hup : p.dir = .up) :
    smaSeq k (fun t => (h.getD t default).px) p.topRaw ≤ (h[p.topRaw]).bar.hi
-- 逆否即 106:16：「5日线都不能碰到 ⇒ 不是笔的反弹」

def penRuleGap3 : PenRule := ⟨3, 2, false⟩          -- gapNI = 3；现行三条规则都不接受这种笔
theorem tight_gap3 : ∃ h : List Kc, RawInclusionFree (h.map Kc.bar) ∧
    ∃ p ∈ parsePens penRuleGap3 (klineNormalize pol (h.map Kc.bar)), p.dir = .up ∧
      (h[p.topRaw]).bar.hi < smaSeq 5 (fun t => (h.getD t default).px) p.topRaw     -- 待 decide

theorem closeVersion_refuted : ¬ (upPen_touches_sma 的陈述把 bar.hi 换成 px)
theorem emaVersion_refuted  : ¬ (upPen_touches_sma 的陈述把 smaSeq 5 换成 emaSeq (EmaParams.ofPeriod 5 .firstValue))
def InclusionCase : Prop := upPen_touches_sma 的陈述去掉 hnoinc
-- 预期 ¬ InclusionCase（候选见证见下，待 decide）
-- 线段推论候选：上升线段终点 K 线是段内最高、且相邻端点原始间隔 ≥ 12 时，段终点触及 SMA13。
--   依赖 #2744 KlineExpiryBounds 的步进下界，待其合入且拆到非 Fin 后再立。
```

**精确中文。**
- 在无包含的窗口里，任何一笔上升笔的顶 K 线，其最高价都不低于该处的 5 日简单均线。
- 极值间隔为 3 的「相邻分型」笔形，最高价可以碰不到 5 日线。
- 均线换成 EMA，或者「碰到」换成「收盘站上」，命题都不成立。
- 窗口内有包含时，合并可以把笔内某根 K 线的极高价藏起来，命题预期也不成立。

**预期结论。**
- 主命题可证。
- tight_gap3、收盘版、EMA 版可否证，数值已核；tight_gap3 中 parsePens 的实际输出待 decide。
- 包含情形预期可否证，候选见证待 decide 核 parsePens 输出。
- 线段推论待定。

**原典依据。**
- 106:16 字符 0–78 [T1，缠师正文]：「任一级别，都有最少的延伸时间，例如，一笔，由于必须有顶与底的分型，因此，必须至少延伸6个基本K线单位，也就是说，如果5日线都不能碰到，那就不会是笔的反弹了。」
- 106:16 字符 78 起 [二级，缠师正文]：「同样的道理，可以给出线段、1、5、30、日、周等等级别的最少延伸时间，以及相应最少挑战的均线。」
- 062:26 字符 80–206 [T1，缠师正文]：「而图4，就光是顶和底了，中间没有其他K线，一般来说，也最好不算一笔」。
- 077:38 [T1，缠师正文]：「笔，必须是一顶一底，而且顶和底之间至少有一个K线不属于顶分型与底分型。」
- 代码：
  - `PenRule` 三个实例与 `ValidPenPair` 在 `formal_math/Chan/Defs/Base/Pen.lean:14-52`；sixBarPenRule 的文档串已引 106:16。
  - 无包含时合并为逐根 singleton：主线 `klineNormalize_of_inclusionFree`（`formal_math/Chan/Proofs/KlineBasics.lean:542`），前提形式与 `RawInclusionFree` 相同，直接复用。
- 总计划 §7 问题 6。

**证明思路与见证。**
- **主命题**：
  - 由 `klineNormalize_of_inclusionFree`，合并下标就是原始下标。
  - `ValidPenPair` 的 a.first + 3 ≤ b.first、中心跨度、原始跨度三项，使底、顶两个极值的下标差 ≥ gapNI r ≥ k−1。
  - 末子句保证底到顶之间每根 K 线都落在 [底极值, 顶极值] 内，所以 px ≤ hi ≤ 顶 hi。
  - smaSeq k 在顶处的窗口 [顶−k+1, 顶] 是满窗，并且落在 [底, 顶] 之内，所以平均值不超过顶 hi。
- **tight_gap3 见证**，6 根 (lo, hi, px)：(100,102,101)、(8,10,9)、(9,12,11)、(10,14,13)、(12,20,19)、(11,15,14)。
  - 无包含。分型只有 t1 底、t4 顶。
  - 该对在 penRuleGap3 下各子句都成立：first 0 + 3 ≤ 3；中心跨度 3；原始跨度 1+1+2 ≤ 4；中间区间严格上行；值域都在 [8, 20] 内。在 old、new、sixBar 下都不合法。
  - SMA5(4) = 153/5 > 20。均线窗口伸到了笔的左端之外（t0），这正是间隔 3 不够的原因。
- **收盘版反例**，12 根 (lo, hi, px)：(18,20,18.5)、(16,18,16.5)、(14,16,14.5)、(12,14,12.5)、(10,12,10.5)、(8,10,8.5)、(8.5,13,9.9)、(8.9,15,9.7)、(9,17,9.5)、(9.05,19,9.3)、(9.08,21,9.1)、(8.9,18,9.0)。
  - 无包含。分型只有 t5 底、t10 顶，该对在 old、new、sixBar 下都合法。
  - t5..t10 的 SMA5 依次为 12.5、11.18、10.22、9.62、9.38、9.5；收盘依次为 8.5、9.9、9.7、9.5、9.3、9.1，全部低于均线。
  - 顶 t10 的最高价 21 ≥ 9.5，与主命题一致。
- **EMA 版反例**：把收盘版前 4 根换成逐根下降、互不包含的 (299,301,300)、(297,299,298)、(295,297,296)、(293,295,294)，后 8 根不变。
  - 整列无包含，分型仍只有 t5 底、t10 顶，该对在三条规则下都合法。
  - EMA5（α = 1/3，首值播种）在 t5..t10 约为 137.08、94.69、66.36、47.41、34.70、26.17，依次高于当根最高价 10、13、15、17、19、21。
  - 同一数据下 SMA5(10) = 9.5 ≤ 21，与主命题一致。
- **包含情形候选**，10 根 (lo, hi, px)：(14,16,15)、(10,12,11)、(11,13,12)、(12,15,14)、(11.5,14,12)、(11,100,99)、(12.5,17,16)、(13,19,18)、(14,21,20)、(13.5,18,17)。按主线 klineNormalize 模拟：
  - t3→t4 方向向下，t4 与 t5 包含，向下合并为 (11, 14)，lowAt = t5，t5 的高点 100 被藏起来。
  - 合并序列的分型为：底 m1（原始 t1）、顶 m3、底 m4（原始 t5）、顶 m7（原始 t8）。
  - 三条现行规则下，合法的笔对只有 m1→m7：中心跨度 6，原始跨度 7，合并值域都在 [10, 21] 内。m4→m7 原始跨度 3 不够；m1→m3 中心跨度 2 不够。
  - SMA5(t8) = (12+99+16+18+20)/5 = 33 > 21。
  - parsePens 的实际输出待 decide 核；核过就落 Refuted，hnoinc 登记为必要前提。

**读出。**
- 把 106:16 当严格命题，就要求四件事：(i) 均线是窗口不超过 gapNI+1 根、权重非负的有限窗口均线；(ii)「碰到」是最高价触及；(iii) 笔的极值间隔 ≥ 4（tight_gap3 说明 3 不够）；(iv) 包含处理不能把笔内的高价藏起来（候选反例）。这些只约束 106:16 自己的用词，不传给 106:30 的「攻克」。
- 对 §7 问题 6：无包含时，极值间隔 ≥ 4 恰好是「底分型 3 根 + 至少 1 根独立 K 线 + 顶分型 3 根」，共 7 根、6 个相邻间隔。所以 106:16 的严格版排除了「6个基本K线单位 = 两个相邻分型共 6 根」这一计数读法，与以下三者相容：062:26 [T1] 图4「一般来说，也最好不算一笔」；077:38 [T1]「至少有一个K线不属于顶分型与底分型」；§7 问题 6 的候选引理 minPenBars = 7 ↔ minPenSpan = 6。它不证明那条计数引理本身。
- 反方向（触及 5 日线 ⇒ 成笔）显然不成立，单根冲高回落即为反例。
- 附带观察：笔对应 5、线段对应 13，与 106:22 系统的前两个周期一致，只登记为巧合，不作主张。

**反方意见的处置。**
- 反方甲、反方乙（EMA 反例违反无包含前提）成立，照改：换用反方甲给出的逐根下降数据，已复算。反方乙给的另一组 (306,308,307)…(300,302,301) 同样成立，取其一。
- 反方甲（包含情形）成立，照改：预期由「未决」改为「预期可否证」，附候选见证，写明待 decide；hnoinc 登记为必要前提。
- 反方乙（紧性）成立，照改：
  - 补 tight_gap3。
  - 读出改写为「排除相邻分型计数，与 7 根读法相容」，删去「与 6 根还是 7 根的计数之争无关」。
  - 另外修正了 gapNI 的定义，补上 a.first + 3 ≤ b.first 给出的下限 3；对 old、new、sixBar 的取值不变。
- 反方甲、反方乙（线段推论依赖 #2744 的期权批模块）成立，见「依赖与防火墙」一节。

---

## X1.7 分级层的聚合不可能；板块强弱指标不等于板块指数的类别

- **标签**：M。**落位**：Fin。比较对象「板块指数」属 §2 X3 的指数构造，sectorStrength 本身仍在 Xsec。

```lean
namespace ChanLab.Fin.Xidx
/-- 指数模型：lo、hi、px 各取正权和（口径见 X3.2）。 -/
def posCombKc (w : S → ℚ) (hw : ∀ s, 0 < w s) (B : Finset S) (H : S → ℕ → Kc) : ℕ → Kc

theorem no_class_aggregator (cp : ClassParams 1) (hsys : cp.sys.period 0 = 5) (hk : cp.kind = .sma)
    (hr : cp.rule = .close false) (hs : cp.short = .partial) (ha : ∀ h, cp.anchor.f h 6 = 4) :   -- 公共日历起点
    ¬ ∃ g : Fin 2 → Fin 2 → Fin 2, ∀ a b : ℕ → Kc,
        classOf cp (posCombKc 1 _ {0,1} ![a, b]) 6 = some (g ((classOf cp a 6).get _) ((classOf cp b 6).get _))
theorem sectorStrength_ne_indexClass :
    ∃ cp B H now, sectorStrength cp B H now ≠ ((classOf cp (posCombKc 1 _ B H) now).map (fun v => (v : ℚ) + 1))
```

**精确中文。** 知道每只成分股的类别，算不出它们正权指数的类别。板块强弱指标是截面平均，不是板块指数自身的类别。

**预期结论。** 第一条可否证（否定存在性），第二条可证，都有数值见证。

**原典依据。**
- 106:40 [T1，缠师正文]：「就是把类别数平均一下，越大越强，而这个平均类别数，可以叫缠中说禅板块强弱指标」。
- 106:28 [增补，缠师正文]：「当然，单纯看指数还是不是该分类最有用的地方，那是单一品种终的用法。」原典把分类用到指数上时，指数是现成的单一品种；原典没有给出由成分股合成指数的构造，所以以指数为对象的陈述落 Fin。
- 总计划 §3.1 (b)「板块到个股递归」。

**证明思路与见证。**
- 机制：均线是线性的，所以超额 e = px − ma 可加。
- 系统 (5)，公共起点 t=4，now = 6：
  - a 收盘 [10,10,10,10,1,8,5]：t5 时 SMA5 = 39/5 ≤ 8，攻克；t6 时 SMA5 = 34/5 > 5，未攻克。第 2 类。
  - b 收盘 [10,10,10,10,1,2,7]：t5 时 33/5 > 2，未攻克；t6 时 6 ≤ 7，攻克。第 2 类。
  - 指数 a + b = [20,20,20,20,2,10,12]：t5 时 72/5 > 10，t6 时 64/5 > 12，都未攻克，第 1 类。
  - 另取 a' = b' = a，指数 2a 在 t5 处 16 ≥ 78/5，攻克，第 2 类。
  - 于是 g(2,2) 必须同时等于第 1 类与第 2 类，矛盾。
- 同一数据下 sectorStrength({a, b}) = 2，而指数类别为 1。

**反方意见的处置。** 反方乙（落位）成立，照改：以指数为对象的陈述移入 Fin；posCombKc 的口径引 X3.2。起点采用 X1.0 P3 的公共日历起点，与修订后的 P3 一致。数值部分两路反方均已复算无误。

---

## X2.1 正权指数的笔序列不是成分股任何序信息的函数

- **标签**：R（PenRule：minMergedSpan ≤ 5 ∧ minRawSpan ≤ 4 的整族，含 old、new、sixBar 及其 disjointFractal 变体；加长半周期可推广到任意 PenRule）。
- **落位**：Fin。

```lean
namespace ChanLab.Fin.Xidx
abbrev PenShape := List (Dir × Span)
def pt (x : ℚ) : Bar ℚ := ⟨x, x, le_rfl⟩
def penShape (r : PenRule) (pol) (v : List ℚ) : PenShape :=
  (parsePens r (klineNormalize pol (v.map pt))).map (fun p => (p.dir, p.source))
def indexPts (w₁ w₂ : ℚ) (a b : List ℚ) : List ℚ := List.zipWith (fun x y => w₁*x + w₂*y) a b

theorem no_index_pen_aggregator (r : PenRule) (hr : r.minMergedSpan ≤ 5 ∧ r.minRawSpan ≤ 4) (pol)
    (w₁ w₂ : ℚ) (hw : 0 < w₁ ∧ 0 < w₂) :
    ¬ ∃ G : List ℚ × List ℚ → PenShape,
        (∀ a b a' b', a.length = a'.length → b.length = b'.length →
            SameOrderType ((a ++ b).map pt) ((a' ++ b').map pt) → G (a, b) = G (a', b')) ∧
        ∀ a b, a.length = b.length → penShape r pol (indexPts w₁ w₂ a b) = G (a, b)
-- 推论：G 只看各自笔序列、各自段序列或各自序型的版本也不存在，由同一见证直接得到（a、a' 严格递增，无分型）
```

**精确中文。** 即使知道两只成分股价格的全部大小关系（包括两股之间的交叉比较），并且知道切分点，也算不出正权指数的笔序列。

**预期结论。** 可证（否定存在性）。分型位置、联合序型与一般权重版本已在有理数上复算；ValidPenPair 各子句已逐条核对；penShape 的实际输出待 decide。

**原典依据。**
- 总计划 §3.1 (b)「聚合不可能性」。原文没有由成分股合成指数的构造（106:28 [增补] 把指数当作现成的单一品种），所以落 Fin。
- 序型：主线 `SameOrderType`（`formal_math/Chan/Proofs/SymmetryBasics.lean:54`）。
- ValidPenPair 各子句：`formal_math/Chan/Defs/Base/Pen.lean:43-52`。

**证明思路与见证。** w = (1,1)；一般权重下取 a_t = 100 + (w₂/w₁)·t 与 a'_t = 100 + 20(w₂/w₁)·t。
- b = [0,10,20,30,40,50,40,30,20,10,0,10,20,30,40,50,40,30,20,10,0]，共 21 点；a_t = 100 + t；a'_t = 100 + 100t。三者长度都是 21，满足新增的长度前提。
- (i) a 与 a' 都严格递增，序型相同。两者最小值 100 都大于 max b = 50，所以 a++b 与 a'++b 的联合序型也相同。
- (ii) 指数 I = a + b = 100 + [0,11,22,33,44,55,46,37,28,19,10,21,32,43,54,65,56,47,38,29,20]。
  - 相邻值都不相等，点 K 线之间没有包含。
  - t=5、t=15 为顶分型，t=10 为底分型。
  - t5→t10 与 t10→t15 两对都满足 ValidPenPair：中心间隔 5 ≥ minMergedSpan；原始极值间隔 5 ≥ 1 + minRawSpan；a.first + 3 = 7 ≤ 9；腿内单调，所以区间子句成立。disjointFractal 变体下，顶窗口 [144,155]、[154,165] 也都严格高于底窗口 [110,121]。所以 penShape 非空。
- (iii) I' = a' + b 的步长为 +110 或 +90，严格递增，没有分型，penShape = []。
- 于是 G(a, b) = G(a', b)，两个指数的笔序列却不同，矛盾。
- 推论直接成立：a、a' 都严格递增，所以各自的笔序列、段序列都为空，各自的序型也相同，b 共用。推论不依赖 #2747。
- Lean 落地：21 根有理数点 K 线可以 decide；「严格单调、无分型 ⇒ 空笔表」写成一般引理。
- 读出：正权求和要比较差值的加权和，属度量层。它与 X3.1 合起来划出边界：只有成分股同序型时，指数结构才由成分股决定。

**反方意见的处置。**
- 反方甲（G 的序型条件过强）成立，照改：G 的不变性前提加入 a.length = a'.length ∧ b.length = b'.length，见证不受影响，陈述更强。
- 反方乙（落位）成立，照改：移入 Fin。推论改为由见证直接得到，不再经 #2747 的序型不变性，少一处依赖。

---

## X3.1 成分同序型 ⇒ 正组合同序型 ⇒ 结构相同

- **标签**：U。**落位**：Xsec，仅限抽象组合子与结构结论。把 posComb 读成「板块指数」属 X3.2（Fin）。

```lean
namespace ChanLab.Xsec
/-- 纯数学组合子：逐根对高低端点取正权和。不称「指数」。 -/
def posComb (w : Fin n → ℚ) (hw : ∀ k, 0 < w k) (xs : Fin n → List (Bar ℚ)) (len : ℕ) : List (Bar ℚ)
  -- 第 t 根 = ⟨Σ_k w k * (xs k)[t].lo, Σ_k w k * (xs k)[t].hi⟩，t < len；有序性由 hw 给出

def CoOrdered (xs : Fin n → List (Bar ℚ)) : Prop := ∀ k l, SameOrderType (xs k) (xs l)
  -- 对同一对时刻 (i, j)，lo-lo、lo-hi、hi-lo、hi-hi 四族 ≤ 比较的结果在各成分之间相同

theorem posComb_sameOrderType (hn : 0 < n) (hlen : ∀ k, (xs k).length = len) (h : CoOrdered xs) :
    ∀ k, SameOrderType (posComb w hw xs len) (xs k)

theorem posComb_struct_eq (同上前提) (policy pr start cfg pol) {r : BlockRule} (hlaws : InterfaceLaws r)
    (dir depth origin) (k : Fin n) :
    -- 由 #2747 `ChanLab.Signal.kline_sameOrderType_full_invariance` 直接给出：
    -- canonicalCuts 逐层相等；phaseAt、三买三卖、类三买卖、震荡买卖、确认震荡买卖与 orderBarLast? 全部相等
-- 段层 StructIso / TowerStructIso 的结论现阶段不写；见「依赖与防火墙」
```

**精确中文。** 各成分在窗口内对同一对时刻的高低比较结果都相同时，任意正权组合与每个成分的端点序型相同。因此在任何满足接口律的规则下，各级切点、中枢、阶段与买卖点完全一致。

**预期结论。** 可证。新增的只有一条求和引理，其余复用 #2747。

**原典依据。**
- 主线：`SameOrderType` 与 `common_bar_model`（`formal_math/Chan/Proofs/SymmetryBasics.lean:54`、`:381`）。
- #2747（在途）：`ChanLab.Signal.kline_sameOrderType_full_invariance`（`formal_lab/ChanLab/Proved/Signal/OrderInvariance.lean`）。
- D2：「拆开 T-O1：『结构只依赖比较结果』这一纯结构部分（U）落到非 Fin 主题」。本条是它在截面上的对应物，结论只涉及比较结果，所以落 Xsec。

**证明思路。**
- 核心引理：对任意端点对 (u, v)，CoOrdered 使「u_k ≤ v_k」对所有 k 同真同假。同真时 Σ w u ≤ Σ w v；同假时每个 u_k > v_k，权重为正且 n ≥ 1，得 Σ w u > Σ w v。四族端点都这样处理，即得 SameOrderType。
- 之后直接套用 `kline_sameOrderType_full_invariance`。

**反方意见的处置。**
- 反方甲、反方乙（依赖 #2746 的 Option 主题模块）成立，照改：按反方甲的第二种方案，X3.1 只依赖 #2747 的 `kline_sameOrderType_full_invariance`（它已覆盖 canonicalCuts 与信号层），删去「段层另得 StructIso/TowerStructIso（#2746）」一句。
- 反方乙（落位）部分采纳：按其建议，只把抽象引理「正系数组合保持共序型」留在 Xsec；组合子改名 posComb，不提指数；「指数 K 线 = posComb」的建模移到 X3.2（Fin）。
- 剩余依赖是 #2747 的 Signal/OrderInvariance，它在 D2 的期权批白名单内，迁移时必须拆在非 Fin 主题，否则 Xsec 会被 IMPORT_EDGE 拦下。见「依赖与防火墙」。

---

## X3.2 指数 K 线合成口径：tick 级共序时指数 K 线恰为加权和

- **标签**：M。**落位**：Fin。

```lean
namespace ChanLab.Fin.Xidx
def barsOf (ticks : ℕ → ℚ) (part : List (ℕ × ℕ)) : List (Bar ℚ)   -- 每段非空，每根 K 线取段内 min 与 max
theorem index_bar_exact (hco : ∀ k l s t, (p k s ≤ p k t ↔ p l s ≤ p l t)) (hw : ∀ k, 0 < w k) :
    barsOf (fun t => Σ_k w k * p k t) part = Xsec.posComb w hw (fun k => barsOf (p k) part) part.length ∧
    Xsec.CoOrdered (fun k => barsOf (p k) part)
theorem index_bar_exact_fails : ∃ p w part, ¬ (barsOf (fun t => Σ_k w k * p k t) part
    = Xsec.posComb w _ (fun k => barsOf (p k) part) part.length)
-- 一般只有 hi_idx ≤ Σ w hi、lo_idx ≥ Σ w lo
```

**精确中文。** 成分股在 tick 级同序时，指数 K 线的高低点恰好是成分股高低点的加权和，而且 tick 级共序推出 K 线级的 CoOrdered。不同序时这个等式可以严格不成立，所以「指数 K 线 = 加权和」本身是一个模型参数。

**预期结论。** 正向可证；去掉共序前提后，等式可否证。

**原典依据。** 总计划 §2 X3「比值序列 K 线与指数构造（据 009:30 构造的扩展，不是原典比价系统）」。106:28 [增补] 只把指数当作现成的单一品种。这里只涉及指数的数据模型，不涉及定价。

**证明思路与见证。**
- **正向**：共序时，各成分在同一根 K 线内取到极值的 tick 时刻集合相同。取公共的 argmax、argmin 时刻，指数在这些时刻的值就是加权和。K 线端点之间的比较也就是公共 tick 时刻之间的比较，所以各成分相同，得 CoOrdered。
- **反例**：一根 K 线内有两个 tick，a = (1, 2)，b = (2, 1)，w = (1, 1)。Σ hi = 4，Σ lo = 2；指数 tick 为 (3, 3)，hi = lo = 3。

**反方意见的处置。** 反方乙（落位）成立，照改：由草稿建议的 Xsec 移到 Fin，删去「不涉及定价所以放 Xsec」的理由。

---

## X3.3 主导成分证书（T-O1 式裕度）

- **标签**：U（全端点对版）/ R（只要求规则实际查询的端点对）。**落位**：Fin（属证书传递）。

```lean
namespace ChanLab.Fin.Xidx
def Dominates (w : Fin n → ℚ) (xs : Fin n → List (Bar ℚ)) (k₀ : Fin n) : Prop :=
  ∀ 端点对 (u, v),                           -- 任意两个时刻、任意 lo/hi 组合
    (u k₀ = v k₀ → ∀ k, u k = v k) ∧
    (u k₀ ≠ v k₀ → w k₀ * |u k₀ - v k₀| > Σ_{k ≠ k₀} w k * |u k - v k|)
theorem posComb_sameOrderType_of_dominates (hw : ∀ k, 0 < w k) (hD : Dominates w xs k₀) :
    SameOrderType (Xsec.posComb w hw xs len) (xs k₀)
Open posComb_struct_of_queried_dominates (r : BlockRule) : Prop
  -- 只在规则 r 实际查询的端点对上要求 Dominates，结论为 StructIso r
```

**精确中文。** 如果某个成分在每一对端点上的加权变动，都严格超过其余成分加权变动的绝对值之和，并且凡是它出现并列的地方其余成分也都并列，那么正组合与它同序型，结构相同。

**预期结论。** 全端点对版可证。R 版写成参数化的 Open 桩，等 #2747 合入后按其 R 层证书口径落地。R 版的结论用到 StructIso（#2746，Option 主题），落 Fin 不受导入门影响。

**原典依据。** 总计划 §4.2 T-O1：「R 层可按实际查询的比较定义证书……稳定半径遇并列即为 0」。仿照 #2746（已合入）的 `crossTime_ratio_structIso_of_margin`（`formal_lab/ChanLab/Proved/Option/RatioMonotone.lean:545`），只仿写，不导入。

**证明思路与见证。**
- 差值加权和的符号由主导项决定。
- 并列处稳定半径为 0：k₀ 出现并列而其他成分不并列时，指数会打破并列，序型随之改变。
- 裕度不等式取等号时可能出现新的并列，例如 Δ = (+1, −1)、w = (1, 1) 使指数并列，所以严格不等号不能放宽。

**反方意见的处置。** 反方乙（落位）的总体意见适用于此：X3.3 属证书传递，按 D2「Fin 只负责定价变换 V 与证书传递」落 Fin。反方未对数学内容提出异议。

---

## X3.4 X3.1 的锐度

- **标签**：(a) R(RRule) 或待定；(b) U 或 R(具体规则)，取决于反例破坏的是哪一类子句。
- **落位**：Fin。两条都涉及 posComb 的度量性质与 #2746 的 StructIso（Option 主题）。

```lean
namespace ChanLab.Fin.Xidx
-- (a) X3.1 的逆命题：正组合与各成分结构同构 ⇒ 成分共序型
Open CoOrdered_of_structIso (r : BlockRule) : Prop :=
  ∀ (xs : Fin 2 → List (Bar ℚ)) (w) (hw),
    (∀ k l, StructIso r (seg (xs k)) (seg (xs l))) →
    (∀ k, StructIso r (seg (Xsec.posComb w hw xs len)) (seg (xs k))) → Xsec.CoOrdered xs
-- (b) 前提弱化为「成分两两结构同构」
Open WeakenToStructIso (r : BlockRule) : Prop :=
  ∀ (xs : Fin 2 → List (Bar ℚ)) (w) (hw), (∀ k l, StructIso r (seg (xs k)) (seg (xs l))) →
    StructIso r (seg (Xsec.posComb w hw xs len)) (seg (xs 0))
-- seg = 由 K 线经 segmentBase 得到的段列；StructIso 定义于 #2746 RatioStructIso.lean
```

**精确中文。**
- (a) 正组合与每个成分的结构都相同，并不能推出各成分同序型（预期）。
- (b) 各成分结构两两相同，并不保证它们的正组合也是同一结构（预期）。

**预期结论。** (a) 未决，预期可否证。(b) 未决，预期可否证。

**原典依据。** 020:58 [T1，缠师正文]：「缠中说禅走势中枢中心定理二：前后同级别的两个缠中说禅走势中枢，后GG<前DD，等价于下跌及其延续；后DD>前GG等价于上涨及其延续。后ZG<前ZD且后GG>=前DD，或后ZD>前ZG且后DD=<前GG，则等价于形成高级别的走势中枢。」

**证明思路与候选。**
- **(a) 背景与候选**：
  - #2746（已合入，origin/main 3e405c318c）的 `StructIsoImpliesOrderType_refuted`（`formal_lab/ChanLab/Refuted/Option/StructIsoImpliesOrderType.lean:34`）否证的是：在 RRule.{0} 下，两条段列 AltSeq Nat 之间，TowerStructIso ⇒ SameSegOrderType。它只说明在段层、RRule 下「结构同构严格粗于序型」，不是 X3.1 逆命题的结论。
  - 首个候选：成分取 [0,2,1] 与 [1,2,0]（即 #2746 的 iso2A、iso2B），w = (1, 1)，正组合为 [1,4,1]，首尾出现并列，序型与两个成分都不同。须先在 K 线层实现这三条折线，再机检正组合是否与二者 TowerStructIso；若是，(a) 即被否证。
- **(b) 机制**：中心定理二的各判据按量词形状分两类。
  - ∀∀ 型在正权求和下保持：后GG<前DD（max 后高 < min 前低）、后DD>前GG（min 后低 > max 前高）。若每个成分对所有对 (h, l) 都有 h < l，并且端点时刻对齐，则加权和仍然如此。
  - ∃∃ 型会被求和打破：后GG>=前DD、后DD=<前GG、后ZG<前ZD（ZG 取高点的 min，ZD 取低点的 max）、后ZD>前ZG。
  - 数值核（端点时刻对齐）：
    - 后GG>=前DD：A 的 (h₁, h₂ | l₁, l₂) = (10, 0 | 9, 20)，由 (h₁, l₁) 满足；B = (0, 10 | 20, 9)，由 (h₂, l₂) 满足；和为 (10, 10 | 29, 29)，GG = 10 < DD = 29，改判为「下跌及其延续」。
    - 后ZG<前ZD：A 的后枢高点为 (5, 100)、前枢低点为 (10, 0)，ZG = 5 < ZD = 10；B = (100, 5 | 0, 10) 同样成立；和为 (105, 105 | 10, 10)，ZG = 105 ≥ ZD = 10，条件被打破。
  - 前提说明：这些数值核默认两只成分股的中枢端点出现在同一时刻，并且正组合的分段与成分的分段一一对应。PairwiseStructIso 不保证这两点，构造反例时须一并满足或另行处理。
  - 出题引擎目标：在 ≤ 7 段折线、权重 {1, 2, 3} 上，找能嵌入两个中枢的最短实例。搜索目标包括上列四个 ∃∃ 型判据。
  - 标签规则：反例只有破坏 StructIso 中与 r 无关的子句（`Center.window?`、`greedyCenters`，见 #2746 `RatioStructIso.lean` 的 StructIso 定义）时才标 U，否则标 R(具体规则)。

**反方意见的处置。**
- 反方甲（(a) 的状态与标签）成立，照改：由「已有结论（已否证）」改为 Open，标签改为 R(RRule) 或待定；已有定理只作背景引用，并写明对象与层次的差异。草稿把 [1,4,1]「待机检」与「已有结论」并列的矛盾一并消除。
- 反方甲（(b) 机制说明）成立，照改：「合取型保持」改为「∀∀ 型保持，∃∃ 型不保持」；后ZG<前ZD、后ZD>前ZG 列入搜索目标；补上端点时刻对齐与分段对应的前提；补上 U/R 标签规则。

---

## X4.1 比价：行业内市值序与行业地位序的不一致关系

- **标签**：N。**落位**：Xsec。

```lean
namespace ChanLab.Xsec
structure Industry (S : Type) [DecidableEq S] where
  members : Finset S
  standing : S → ℕ        -- 行业地位名次，小者为优；允许并列（073:42「龙头企业（可能是两家）」）。外生参数

structure Cap (S : Type) where
  shares : S → ℕ → ℚ
  price : S → ℕ → ℚ
  shares_pos : ∀ s t, 0 < shares s t
  price_pos : ∀ s t, 0 < price s t

def mcap (c : Cap S) (s : S) (t : ℕ) : ℚ := c.shares s t * c.price s t

def Discordant (I : Industry S) (c : Cap S) (t : ℕ) (i j : S) : Prop :=
  i ∈ I.members ∧ j ∈ I.members ∧ I.standing i < I.standing j ∧ mcap c i t < mcap c j t   -- 地位严格高而市值严格低
def discSet (I) (c) (t) : Finset (S × S)                     -- 全部 Discordant 对
def UnderPair (I) (c) (t) (i : S) : Prop := ∃ j, Discordant I c t i j          -- 「低估」候选甲

def capRank (I) (c) (t) (i) : ℕ := 1 + (I.members.filter (fun j => mcap c i t < mcap c j t)).card
def standWorst (I) (i) : ℕ := (I.members.filter (fun j => I.standing j ≤ I.standing i)).card   -- 并列组的最差名次（含 i）
def standBest (I) (i) : ℕ := 1 + (I.members.filter (fun j => I.standing j < I.standing i)).card
def UnderRank (I) (c) (t) (i) : Prop := standWorst I i < capRank I c t i       -- 「低估」候选乙
def UnderRankBest (I) (c) (t) (i) : Prop := standBest I i < capRank I c t i    -- 乙的朴素版：并列取最好名次
def ParityChange (I) (c) (t t') : Prop := discSet I c t ≠ discSet I c t'

theorem underRank_imp_underPair (hi : i ∈ I.members) : UnderRank I c t i → UnderPair I c t i
theorem underRankBest_not_imp_underPair : ∃ I c t i, i ∈ I.members ∧ UnderRankBest I c t i ∧ ¬ UnderPair I c t i
theorem underRank_iff_best_of_injOn (hinj : Set.InjOn I.standing I.members) (hi : i ∈ I.members) :
    UnderRank I c t i ↔ UnderRankBest I c t i
theorem underPair_not_imp_underRank : ∃ I c t i, UnderPair I c t i ∧ ¬ UnderRank I c t i

-- 命名假设（不是定理）
-- H_parity_scope：009:30 所说的「比价关系」，与 073:48「这里的比价关系」同指行业内的 Discordant 关系
-- 009:30 买卖系统的状态机草图（N）：状态 = (I ↦ discSet I c t)，事件 = ParityChange；
--   转移动作未定（原文未给）；依赖 H_parity_scope；缺少「市场资金的流向」这一维
```

**精确中文。**
- 在一个行业内，比价关系是市值大小次序与行业地位次序的对照；地位严格高而市值严格低的一对，称为不一致对。
- 「低估」有两种不等价的写法，原文没有区分，记为命名选择：
  - 甲：存在不一致对。
  - 乙：市值名次落后于地位名次；地位并列时取该并列组的最差名次。
- 乙推出甲，甲推不出乙。乙若在并列时取最好名次，就推不出甲。
- 把 009:30 的比价当作这里的行业内关系，是命名假设 H_parity_scope，不是原文的等同。

**预期结论。** 定义项；四条附带命题都可证。

**原典依据。**
- 073:48 [二级，缠师正文，未准入]：「四、没有第四，如果一定要说，就是密切关注比价关系，这里的比价关系，就是市值与行业地位的关系，发现其中低估的品种。」「这里的」把这个定义限在 073 课的行业配置语境里。
- 073:44 [二级，缠师正文]：「二、只要这个行业顺序不变，那么这个投资比例就不变，除非基本面上出现明显的行业地位改变的迹象，一旦如此，就按等市值换股。」这是行业地位外生、并由基本面改变的依据。
- 073:42 [增补，缠师正文]：「一、用最大的比例，例如70%，投在龙头企业（可能是两家）中，然后把其他30%分在最有成长性（可能是两三家）的企业中。」这是地位允许并列的依据。
- 009:30 [二级，缠师正文]：「其次，任何一个股票都不是独立的，在整个股票市场中，处在一定的比价关系中，这个比价关系的变动，也可以构成一个买卖系统，这个买卖系统是和市场资金的流向相关的，一切与市场资金相关的系统，都不能与之独立；」
- 009:158 [二级，缠师答疑回复]：「不是，市场个股之间有比价关系，这是市场的整体结构，要把握这点，必须对市场的总体结构有所把握。比价关系的变动是最重要的，这点以后会说到。」
- 039:117 [二级，缠师答疑回复]：「不能光炒三线，比价在那里，靠假消息乱搞，等于帮助汉奸。」

**证明思路与见证。**
- **乙推甲**：令 A = {j ∈ members | mcap j > mcap i}，B = {j ∈ members | standing j ≤ standing i} \ {i}。UnderRank 给出 1 + |A| > |B| + 1，即 |A| > |B|。i ∉ A，所以存在 j ∈ A \ B：mcap j > mcap i 且 standing j > standing i，这就是 Discordant i j。
- **朴素版不推甲**（双龙头）：members = {i, j}，standing i = standing j = 1，mcap i < mcap j。capRank i = 2 > standBest i = 1，UnderRankBest i 成立；但不存在地位比 i 严格低的公司，UnderPair i 为假。按 standWorst i = 2，UnderRank i 不成立，与乙推甲一致。
- **无并列时两版一致**：standing 在 members 上单射时，standWorst i = #{standing j < standing i} + 1 = standBest i。这时乙的定义退化为反方甲的版本（地位名次是排列、capRank 用严格计数）。
- **甲不推乙**：三家公司，地位 A > B > C（名次 1, 2, 3），市值 C > B > A。B 的 capRank = 2，standWorst = 2，¬UnderRank B；但 (B, C) 是不一致对，UnderPair B 成立。
- **边界（与「重」的关系）**：比价驱动的换股（073:44 等市值换股）是组合层操作（D4：归 L8），不进入任何单个「重」的内部。重 = ⟨一个标的 S，一个操作级别 ℓ，一份专属筹码 Q⟩（`CONTEXT.md:24`）；`CONTEXT.md:27` 写明「换股依赖比价关系与选股层」「第二套留待选股层那条线」。所以 X4 的任何陈述不得接成某一重的状态转移。
- **范围说明**：
  - 009:30「在整个股票市场中」与 009:158「市场的整体结构」讲的是全市场，但原文没有给出行业之间的地位次序。所以这里只定义行业内版本；全市场版记为 Open，需要外生的行业间次序。039:117 提示一线、二线、三线之间的层间比价，同样缺外生次序。
  - 009:30 的买卖系统写成以 discSet 为状态、ParityChange 为事件的转移系统，只到状态与事件。动作原文未给（009:158「这点以后会说到」；073:48 只说「发现其中低估的品种」），资金流向一维也未进入模型。

**反方意见的处置。**
- 反方甲（underRank_imp_underPair 在现有类型下为假）成立，但不照原方案改：
  - 反方甲建议加「地位是 1..|members| 的双射」。反方乙指出 073:42 [增补] 原文允许双龙头，双射前提会把这一情形排除。
  - 这里采用反方乙的第二种方案：地位允许并列，UnderRank 用并列组的最差名次，capRank 用严格计数（与反方甲的建议一致）。
  - 在无并列时，本稿的定义退化为反方甲的版本（underRank_iff_best_of_injOn）。
  - 反方甲的两个反例分别由 underRankBest_not_imp_underPair 与「名次只用计数、不依赖取值」两点处理：standing 取 0 不再影响结论。
- 反方乙（并列）成立，处置同上。
- 反方乙（把 073:48 推广到 009:30）成立，照改：
  - 登记命名假设 H_parity_scope，精确中文保留「这里的」限定。
  - 009:30 状态机标 N，注明它依赖 H_parity_scope，并且缺少资金流向一维。
  - 增加与「重」的边界说明（`CONTEXT.md:24`、`:27`）。

---

## X4.2 比价是序层对象；与比值序列的接口

- **标签**：N。**落位**：(1) Xsec；(2) Fin，因为它连接 §2 X3 的比值序列这一扩展对象。

```lean
-- (1) Xsec
def DiscordantBy (v : S → ℚ) (I : Industry S) (i j : S) : Prop :=
  i ∈ I.members ∧ j ∈ I.members ∧ I.standing i < I.standing j ∧ v i < v j
theorem disc_invariant_common (φ : ℚ → ℚ) (hφ : StrictMono φ) :
    DiscordantBy (fun s => φ (mcap c s t)) I i j ↔ Discordant I c t i j
-- 例：全部价格同乘 λ > 0 时 φ x = λ x

-- (2) Fin（ChanLab.Fin.Xratio）
def ratio (c : Cap S) (i j : S) (t : ℕ) : ℚ := c.price i t / c.price j t
theorem change_iff_ratio_cross (hs : I.standing i < I.standing j) (hi : i ∈ I.members) (hj : j ∈ I.members)
    (hsh : ∀ u, t ≤ u → u ≤ t' → c.shares i u = c.shares i t ∧ c.shares j u = c.shares j t) :
    let κ := c.shares j t / c.shares i t
    (Discordant I c t i j ↔ ¬ Discordant I c t' i j) ↔ (ratio c i j t < κ ↔ ¬ ratio c i j t' < κ)
-- 等号约定：Discordant ⇔ ratio < κ（严格）；另一侧为 ratio ≥ κ
```

**精确中文。**
- 比价只依赖行业内市值的大小比较，所以对全部市值做同一个严格增变换（例如全市场同比例涨跌），比价不变。
- 对一对地位有先后（i 优于 j）的股票，股本不变时，它们的比价翻转，恰好是价格比值越过由股本决定的固定水平 κ = shares j / shares i。

**预期结论。** 两条都可证。

**原典依据。** D2：只依赖比较结果的部分放非 Fin 主题。总计划 §2 X3 注明，比值序列 K 线是「据 009:30 构造的扩展，不是原典比价系统」。

**证明思路。**
- 第一条：Discordant 只用到市值之间的 < 比较，严格增变换保持这些比较。
- 第二条：由 price > 0、shares > 0，mcap i < mcap j ⇔ p_i·sh_i < p_j·sh_j ⇔ p_i / p_j < sh_j / sh_i。有 hs 时，Discordant i j ⇔ ratio < κ。
- 读出：比值序列 K 线只有在穿越 κ_ij 时，才携带 073:48 意义上的比价信息；比值序列自身的笔与中枢不属于原典比价系统，这里只证穿越等价。可与 X1.5 对照：classOf 属度量层，比价属序层。

**反方意见的处置。**
- 反方甲（缺前提 standing i < standing j）成立，照改：加 hs、成员资格前提，以及 price > 0、shares > 0（并入 Cap 的字段），写明等号约定。
- 反方乙（落位）成立，照改：第二条移入 Fin。

---

## X4.3 比价不由价格史决定；与 106 截面分级的函数依赖分离

- **标签**：N。**落位**：Xsec。

```lean
theorem parity_not_price_function :
    ¬ ∃ g : (S → ℕ → ℚ) → ℕ → Finset (S × S), ∀ (I : Industry S) (c : Cap S) t, discSet I c t = g c.price t
theorem parity_not_price_standing_function :
    ¬ ∃ g : Industry S → (S → ℕ → ℚ) → ℕ → Finset (S × S), ∀ I c t, discSet I c t = g I c.price t
-- 注：草稿的 sectorStrength_factors 已删去。sectorStrength 的签名只含 (cp, B, H, now)，
--     「不读行业地位与股本」由类型直接给出，不是定理内容。
```

**精确中文。** 比价依赖外生的行业地位与股本：只知道价格史算不出比价；知道价格史与行业地位，不知道股本，也算不出。106 的分级与板块强弱指标按定义只读价格史，属于技术面的横向用法。

**预期结论。** 两条都可证（平凡）。概率意义上的独立性不能由此推出，另记 Open-empirical。

**原典依据。**
- 009:28 字符 0–53 [T1，缠师正文]：「首先，技术指标，都单纯涉及价量的输入而来，都不是独立的，只需要选择任意一个技术指标构成一个买卖程序就可以。」
- 009:24：乘法原则的承重部分不在 T1 区间内。
  - 字符 0–83 [二级，缠师正文]：「在数学中，有一个乘法原则可以完全解决这个问题。假设三个互相独立的程序的“早泄”率分别为30%、40%、30%」。
  - 字符 83–167 [T1，缠师正文]：「那么由这三个程序组成的程序组，其“早泄”率就是30%*40%*30%=3.6%」。
- 009:34 [二级，缠师正文]：「但原则是一致的，就是三个程序组之间必须是互相独立的」。
- 106:28 [增补，缠师正文]：「关键我们还可以打横来用，对所有股票按此进行分类」。
- 072:22 字符 47–92 [T1，缠师正文]：「技术面是三个独立系统里的一个，而另外两个，例如比价关系与基本面，可以配合决定你的介入种类。」
- 073:52 [二级，缠师正文]：「以上这个策略，就是基本面、比价关系，与技术面三个独立系统完美的组合」。

**证明思路与见证。**
- 第一条：S = {i, j}，股本都为 1，价格 i = 1、j = 2。行业 I₁ 中 i 优于 j，得 discSet = {(i, j)}；行业 I₂ 中 j 优于 i，得 discSet = ∅。价格相同而比价不同。
- 第二条：同一行业（i 优于 j）、同一价格（i = 1、j = 2），股本取 (1, 1) 时 discSet = {(i, j)}；取 (3, 1) 时 mcap i = 3 > 2，discSet = ∅。
- 读出：106 的分级只读价格输入，按 009:28 [T1] 属技术指标一类，所以既不能在乘法原则里充当比价系统，也不是独立于其他技术指标的第三个系统。这只是函数依赖层面的分离；009:24 [二级]、009:34 [二级] 所要求的独立是概率独立，不能由此推出。

**反方意见的处置。**
- 反方乙（009:24 层级标错，009:34 无层级、无逐字引文）成立，照改：009:24 按字符区间拆成 [二级] 与 [T1] 两段；009:34 标 [二级] 并逐字引用；三处一并补入 T 线准入清单。
- 反方甲、反方乙（sectorStrength_factors 是空命题）成立：
  - 删去该命题，改为注释。
  - 反方乙提议的替代命题「股本与地位变化下 sectorStrength 不变」同样由类型直接给出，不采用。
  - 改为新增 parity_not_price_standing_function，它有内容：说明股本也是比价的必要输入。

---

## X4.4 009:158 的「不是」：比价变动与热点轮动互不决定

- **标签**：N。**落位**：Xsec。

```lean
def avgRet (c : Cap S) (I : Industry S) (t : ℕ) : ℚ :=        -- t ≥ 1；等权平均的单期收益
  (Σ_{s ∈ I.members} (c.price s t / c.price s (t-1) - 1)) / I.members.card
def hot (tb : 并列取舍规则) (secs : Finset (Industry S)) (c : Cap S) (t : ℕ) : Industry S
  -- secs 中 avgRet 最大者；并列按 tb 取舍。这是网友 009:154 所说「热点」的一种形式化
theorem rotation_without_parity_change :
    ∃ tb secs c, (∀ t, 1 ≤ t → hot tb secs c t ≠ hot tb secs c (t+1)) ∧
      ∀ I ∈ secs, ∀ t t', discSet I c t = discSet I c t'
theorem parity_change_without_rotation :
    ∃ tb secs c, (∀ t, 1 ≤ t → hot tb secs c t = hot tb secs c (t+1)) ∧
      ∃ I ∈ secs, ∃ t t', discSet I c t ≠ discSet I c t'
```

**精确中文。** 热点可以每期轮换而比价不变；比价也可以变动而热点不换。所以比价关系不是热点轮动。

**预期结论。** 两条都可证（构造见证；见证中没有并列，tb 不起作用）。

**原典依据。**
- 009:154 是网友提问，只作背景，不作原文：「是不是指市场当下的热点。比如前一阶段的炒银行股，大盘股，然后现在的炒二线蓝筹和非蓝筹，是不是这个意思？」
- 009:158 [二级，缠师答疑回复]：「不是，市场个股之间有比价关系，这是市场的整体结构」。只作旁证。

**证明思路与见证。** 两个行业 I₁ = {a, b}、I₂ = {c, d}，股本都为 1，地位 a 优于 b、c 优于 d。
- **场景一**：t=0 时价格 a = 2、b = 1、c = 2、d = 1。从 t−1 到 t 这一步：t 为奇数时 I₁ 两股都乘 2、I₂ 不变；t 为偶数时 I₁ 不变、I₂ 两股都乘 2。
  - avgRet 依次为 (1, 0)、(0, 1)、……，热点每期轮换。
  - 行业内两股同比例变动，由 X4.2 第一条，市值次序不变，两行业的 discSet 恒为 ∅。
- **场景二**：t=0 时 a = 1、b = 2、c = 2、d = 1；t=1 时 a = 3、b = 11/5，c、d 不变；t ≥ 2 时 I₁ 两股每期都乘 11/10，I₂ 不变。
  - avgRet(I₁, 1) = 21/20，avgRet(I₁, t ≥ 2) = 1/10，I₂ 恒为 0，热点恒为 I₁。
  - discSet(I₁, 0) = {(a, b)}，discSet(I₁, 1) = ∅，比价发生变动。

**反方意见的处置。** 反方乙（载体类型对不上，argmax 并列未定）成立，照改：secs 改为 Finset (Industry S)；hot 的并列取舍作为参数 tb 写明；见证改为具体数值。

---

## X4.5 经验断言登记（不设 U 目标）

- **标签**：—（Open-empirical）。**落位**：Xsec/Open。

```lean
Open-empirical ParityStable    -- 量化口径：ParityChange 的发生频率，对比技术面状态（笔、段方向）的变化频率
Open-empirical MAPersistence   -- 量化口径：同一趋势中相继中枢的压制均线是否相同
Open-empirical RotationDwell   -- 量化口径：起点固定时各类别的停留时长分布
Open-empirical LeadingSector   -- 「领涨」口径为命名选择：自本次反弹公共起点的涨幅最大 / 率先启动
```

**精确中文。** 以下四条都是经验断言，只登记可测的统计口径，保留原文的「基本」「根据经验」「大致」「很有可能」等限定词，不写成定理。

**预期结论。** 不形式化为定理，登记为 Open-empirical。

**原典依据。**
- ParityStable：072:22 字符 92 起 [二级，缠师正文]：「比价关系也一样，一种比价确立后，就基本保持稳定了，不可能天天都变化。」
- MAPersistence：106:18 字符 0–115 [T1，缠师正文]：「特别地，根据经验，一个趋势中N个中枢对应的压制均线大致都是相同的，例如，第一中枢被89日均线压制了，那后面同趋势中后继的中枢，很有可能就会被同样的均线压制。」
- RotationDwell：106:38 [二级，缠师正文]：「此外，由于每类股票一旦在N类调整，要到N+1类，至少有很大一段时间折腾」。
- LeadingSector：106:42 [二级，缠师正文]：「最强的板块属于领涨板块，该板块的动态就十分关键了，此外，把所有板块的缠中说禅板块强弱指标列在一个图上，其轮动的次序与节奏就一目了然了」。

**证明思路（失效边界）。**
- **RotationDwell**：X1.3 已经否证了均线口径调整谓词下的全称版 Dwell D（D ≥ 2）与 MinDwell 2；笔口径的全称版 DwellPen 未决。原文的经验断言照登记，不受影响。
- **LeadingSector**：「领涨」按「自本次反弹公共起点的涨幅最大」读时，全称命题不成立。系统 (5)，公共起点 t=4：
  - 板块 {x}，x 收盘 [10,10,10,10,9,10]：t5 时 SMA5 = 49/5 ≤ 10，攻克，第 2 类；自起点涨幅 1/9。
  - 板块 {y}，y 收盘 [10,10,10,10,1,5]：t4、t5 时 SMA5 分别为 41/5 > 1、36/5 > 5，都未攻克，第 1 类；自起点涨幅 4。
  - 强弱指标 {x} = 2 > {y} = 1，但 {y} 涨幅更大。
  - 「领涨」按「率先启动」读时不给反例，只登记。

**反方意见的处置。**
- 反方甲（LeadingSector 的反例引用错误）成立，照改：换用两板块见证，并写明涨幅从本次反弹起点算起。
- 反方乙（「领涨」是解释选择，单股构不成板块反例）成立，照改：「领涨」的口径登记为命名选择，反例改用两个板块。
- 反方甲、反方乙（RotationDwell 的「全称版已在 X1.3 否证」）成立，照改：改为指向 X1.3 的 MinDwell 与均线口径的 Dwell，并写明笔口径未决。

---

## X4.6 第二利润最大定理的多标的推广（新增，Open 桩）

- **标签**：R(r)，r 为买卖点所用规则，待定。**落位**：Xsec/Open。属原典内生的 L8 组合层（D4），与 Fund 组 G9 共用载体。

```lean
namespace ChanLab.Xsec
structure MultiCtx (S : Type) where
  U : Finset S                 -- 可交易品种全集
  ℓ : Level                    -- 操作级别
  r : BlockRule                -- 买卖点所用规则
  sel : History → Finset S     -- 候选选择，外生：比价口径（须 H_parity_scope）或 106:38 的轮动口径
  holdMode : HoldMode          -- 同时持一个品种或多个品种，参数
def Pi2 (ctx : MultiCtx S) : Set Strategy
  -- 只在 U 内各品种的 ℓ 级买卖点上动作；同信息集；换股成本为 0（总计划 §4.3 出入登记 (5)）
def profitRate (σ : Strategy) (path) : ℚ
  -- 049:74：每次操作的平均利润 / 需要占用资金的平均时间；「干等」期间的分母口径另定
def aggressive (ctx : MultiCtx S) : Strategy
  -- 049:68：不参与中枢震荡，只在第三类买点买入，一旦形成新中枢就退出，再从 sel 中换入
Open SecondProfitMax (ctx : MultiCtx S) : Prop :=
  ∀ path, ∀ σ ∈ Pi2 ctx, profitRate σ path ≤ profitRate (aggressive ctx) path
Open ParitySwitchVariant : Prop   -- 073:44「按等市值换股」作为换股动作的变体；它与 049:68 的激进模式是否同一，原文未说
```

**精确中文。** 在固定操作级别下、对一组可交易品种、换股成本为 0 时，「只在第三类买点买入、一旦形成新中枢就退出并换股」的激进模式，其利润率（每次操作的平均利润除以占用资金的平均时间）在同信息集的策略类中最大。这是待定陈述，先找反例，再在命名假设下给出正确版本。

**预期结论。** 未决。按 G9 的同一方法，先交出题引擎找反例。候选方向有二：
- 第三类买点后新中枢形成、退出后原品种又出现更大的同级别上涨。
- 候选集中没有可操作级别的第三类买点，使利润率的分母口径失去意义；049:74 自己说「那也只能干等」。

**原典依据。**
- 049:72 [T1，缠师正文]：「缠中说禅第二利润最大定理：对于不同交易品种交易中，在确定的操作级别下，以上激进的缠中说禅操作模式的利润率最大。」
- 049:68 字符 0–76 [二级，缠师正文，未准入]：「以上的方法是对固定操作品种来说的，也就是不换股。还有一种更激进的操作方法，就是不断换股，也就是不参与中枢震荡，只在第三类买点买入，一旦形成新中枢就退出。」
- 049:74 [T1，缠师正文]：「这里所说的利润率，是指每次操作的平均利润/需要占用资金的平均时间」；「第二虽然激进，但也需要有激进的市场机会，如果这市场就没有可操作级别的第三类买点，那也只能干等」；「所以在实际操作中，两者不能偏废。」
- 073:44 [二级，缠师正文]：「一旦如此，就按等市值换股。」
- `CONTEXT.md:27`：第二套模式（不断换股）在「重」的链条之外，「换股依赖比价关系与选股层」。这是项目层的裁定，不是原文；「第二定理的换股由比价驱动」只作命名选择。
- 总计划 §4.3 出入登记 (5)：「G9 的第二定理推广放 X 组，前提是换股成本为 0」。

**证明思路。** 暂无。分工建议：G9（Fund 组）做第一利润最大定理（049:58 [T1]），X4.6 做第二定理；两者共用 Strategy、profitRate 与买卖点载体，避免重复定义。按 X4.1 的边界说明，X4.6 的换股不进入任何单个「重」的内部。

**反方意见的处置。** 反方甲（覆盖缺口：§4.3 (5) 交给 X 组的第二定理推广没有覆盖）成立，照改：补这一条 Open 桩。由于 049:72 原文没有提到比价，没有照反方的建议把 discSet 设为必选状态，而是把候选选择 sel 设为外生参数，比价口径作为其中一种取值。

---

## 依赖与防火墙

**按落位列出的导入。**
- **Xsec**（非 Fin）：
  - 主线 `formal_math`：smaSeq、emaSeq、Bar、hasInclusion、klineNormalize、`klineNormalize_of_inclusionFree`、PenRule、parsePens、SameOrderType、OrderEmb。
  - 在途 #2747 `ChanLab.Signal.kline_sameOrderType_full_invariance`（`formal_lab/ChanLab/Proved/Signal/OrderInvariance.lean`）：仅 X3.1 使用。
- **Fin**：
  - Xsec 的 posComb、CoOrdered、classOf、sectorStrength、Discordant。
  - #2746（已合入）`ChanLab.Option.Ratio` 的 SameSegOrderType、StructIso、TowerStructIso（`formal_lab/ChanLab/Proved/Option/RatioStructIso.lean`，台账 topic Option）：X3.3 的 R 版与 X3.4 使用。
  - 仿写不导入：`crossTime_ratio_structIso_of_margin`（`Proved/Option/RatioMonotone.lean:545`）。

**迁移风险与要求。** 总计划 D2 写明，#2744、#2746、#2747 放在 Tower、Signal、Base、Option 下的期权件，在第三批合入后开迁移票，统一搬到 Fin。照此迁移，下列纯结构件也会进入 Fin：
1. #2747 `formal_lab/ChanLab/Proved/Base/OrderInvariance.lean` 与 `Proved/Signal/OrderInvariance.lean`（`parsePens_mapEmb`、`segmentBase_mapEmb`、`segmentBase_sameOrderType`、`kline_sameOrderType_full_invariance`）。
2. #2746 `RatioStructIso.lean` 中的 SameSegOrderType、StructIso、TowerStructIso 定义，`structIso_of_sameSegOrderType`（`:1311`）、`towerStructIso_of_sameSegOrderType`（`:1328`），以及 `Refuted/Option/StructIsoImpliesOrderType.lean` 的 `StructIsoImpliesOrderType_refuted`（`:34`）。
3. #2744 `formal_lab/ChanLab/Proved/Base/KlineExpiryBounds.lean` 的步进下界。

要求迁移票按 D2「拆开 T-O1：纯结构部分（U）落到非 Fin 主题」先把这三组拆在非 Fin 主题，再迁移其余期权件。否则：
- X3.1 在 Xsec 中对 #2747 的导入会被 IMPORT_EDGE 拦下，只能把 X3.1 也搬进 Fin。
- X1.6 的线段推论无法在 Xsec 落地。
- 段层 StructIso 结论无法补回 X3.1。

本稿已经尽量减少依赖：X3.1 不再引用 StructIso；X2.1 的推论不再经 #2747；X1.5 只把 #2747 作注释对照。

**总计划需更新的事实。** §4.2 T-O1 一行写 #2746「在途」。#2746 已于 2026-12-10 合入（origin/main 3e405c318c，提交时间 2026-12-09 20:55 −0800）。#2747、#2744 仍为 OPEN。

---

## 引文层级总表与 T 线准入清单

- **[T1]**（核对了 tier1_candidate.jsonl 的字符区间）：
  - 106:16 字符 0–78；106:18 字符 0–115；106:22 字符 0–120（整行）；106:30 字符 0–61；106:40 字符 0–69（整行）。
  - 009:24 字符 83–167；009:28 字符 0–53；072:22 字符 47–92；020:58 字符 0–116（整行）。
  - 062:26（三个区间覆盖整行）；077:38 字符 0–181（整行）。
  - 049:58 字符 0–51；049:72 字符 0–55；049:74 字符 0–191（整行）。
- **[增补]**：106:28（整行）；073:42（整行）。
- **[二级]，缠师正文，建议列入 T 线准入清单**：
  - 106:14、106:24、106:26、106:34、106:38、106:42；106:16 字符 78 起；106:30 字符 61 起。
  - 009:24 字符 0–83；009:30；009:34。
  - 072:22 字符 92 起。
  - 073:44、073:48、073:52。
  - 049:68 字符 0–76。
- **[二级]，只作旁证**：
  - 缠师答疑回复：009:158、039:117。
  - 课间解盘：090:160、090:168、090:174（090:52 正文分界之后）；091:126（091:62 之后）；107:68（107:36 之后）。
- **只作背景，不作原文**：009:154（网友提问）。

---

## 未决事项与交主控事项

1. **落位裁定**。本稿建议：X1.7、X2.1、X3.2、X3.3、X3.4、X4.2 第二条落 Fin；其余落 Xsec，其中 X3.1 只含抽象组合子 posComb 与结构结论。请主控裁定。
2. **迁移票**。须先把 #2747 的两个 OrderInvariance 模块、#2746 的 StructIso 系列、#2744 的 KlineExpiryBounds 步进下界拆在非 Fin 主题，Xsec 才能导入（见上节）。
3. **待 decide 的机检项**：
   - X1.6 包含情形候选：parsePens 的实际输出。
   - X1.6 tight_gap3：parsePens penRuleGap3 的输出。
   - X2.1 的 penShape。
   - X3.4(a)：[0,2,1]、[1,2,0]、[1,4,1] 的 K 线层实现与 TowerStructIso 机检。
4. **交出题引擎**：
   - X1.3 DwellPen（笔口径的停留时长）。
   - X3.4(b) 最短实例（≤ 7 段、权重 {1, 2, 3}，含四个 ∃∃ 型判据）。
   - X4.6 第二利润最大定理的反例搜索。
5. **待登记的命名选择或命名假设**：
   - P1 均线类型与输入价；P2 逐时刻判据与并列口径；P3 起点算法与截面口径；P6 数据不足口径。
   - H_worst、H_align；InAdjustMA。
   - H_parity_scope；「低估」甲、乙两版；「领涨」口径；X4.6 的候选选择 sel 与持仓口径。
6. **分工**：X4.6 与 Fund 组 G9 共用载体，建议 G9 做第一定理，X 组做第二定理。
7. **总计划 §4.2** 中 #2746 的「在途」状态需要更新。

**过程记录（供主控）。** 起草阶段自报两处越界：把三个 PR 的 diff 临时写到 `/tmp/xtrack_ro`（已删除）；一次递归 grep 意外打印了 `wt/*/analysis/` 下某文件的几行内容（未利用）。反方乙自报一处越界：把两个校验脚本临时写到 `/tmp/xrev_scripts`（已删除）。本修订阶段只在 `/home/workspace/fm/tmp-work/tracks/batch1/` 下写了本文件；复算全部经标准输入在内存中运行；未读 `docs/adr/`、`.chanlun/definitions/`、`analysis/`、`rust/`；未做 git 写操作，未运行 lake、lean、cargo。
