# #2478：背驰回拉的六项前件

## 一、结论汇总表

**对 B-17 实际写下的「有限步越过或触及离开侧核沿」，推力衰竭和一致正回复两项合起来充分，逐一拿掉则都不充分。** 活性、惯性、在线背驰与最近枢配准可以单删，也可以同删。若将结论换成「后续某个离散样本落入闭核」，原来的六项也不充分。

| 删去的前件 | 越沿：余下前件能否推出 | 落核：余下前件能否推出 |
|:---|:---|:---|
| 活性 `LivenessHyp` | 可删，`drop_live` | 不能，`touch_variants_fail` |
| 惯性 `InertiaHyp` | 可删，`drop_inertia` | 不能，同一反模型 |
| 当下背驰 `divNow h d s.side` | 可删，`drop_now` | 不能，同一反模型 |
| 最近枢配准 | 可删，`drop_registration` | 不能，同一反模型 |
| 四项同时去掉 | 可删，`drop_four` | 不能，同一反模型 |

这里的「可删」说的是动力学定理的逻辑前件。若要把结论读成「**这一次已识别的背驰，回到它自己的最后一个中枢**」，还得说明确有背驰、锚定的是哪个枢。建议把两项前件的越沿定理作为数学依据，保留业务入口表达事件与目标的身份。本票没有改受锁声明。

## 二、A 项：主干命题和纸面论证

### 主干只给了命题，没有给证明

基线为 `Newchanlun/NewChanlun@d30836a667445adfa75ea4193db4a38af032f03f`。以下逐字取自 [Dynamics.lean:101 至 114](sources/Dynamics.lean#L101)：

```lean
def DivReturnsToCenterStmt (s : DynamicsInputs)
    (divNow : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop) : Prop :=
  let h := prefixOf s.price (s.onset + 1)
  let d := (s.readStage s.depth h).val
  LivenessHyp s.rule s.readStage s.depth s.livenessBound s.price →
  InertiaHyp s.price s.accelerationCap →
  ExhaustionHyp s.residual s.side s.onset s.thrustBudget →
  PullbackHyp s.anchor s.restore s.minRestoringForce →
  divNow h d s.side →
    (∃ z, d.recent 0 d.steps.length = some z ∧ z.core = s.anchor) →
    ∃ t, s.onset < t ∧
      match s.side with
      | .up => s.price t ≤ s.anchor.hi
      | .down => s.anchor.lo ≤ s.price t
```

`def … : Prop` 定义的是一个命题族，不是该命题的证明，也不是一条全局公理。在该提交的全部 `*.lean` 内按原名检索，仅有定义本身，**没有其他声明把它作为假设传入或调用**。见 [检索结果](logs/lean-references.txt)。另有三处非证明性记录：`formal_math/HISTORY.md:21`、`formal_math/formalization.yaml:1193` 和 `formal_math/statement-lock.json:3294`。本次探索定理 `original` 才对任意输入和判据给出原型不变的证明。

| 顺序 | 前件与主干行号 | 类型与实际约束 |
|:---|:---|:---|
| 1 | 活性，16 至 22、105 | 整条价格路径与指定级别读数器的联合假设。自任意 `since` 起，上下两个方向各能在统一步数界内找到已入段账的严格涨跌，来源端点必须在时间窗内。 |
| 2 | 惯性，26 至 27、106 | 整条路径的差分界。参数非负，每一时刻的二阶价格差分绝对值不超过同一上限。它不等于单步价格跳幅小于核宽。 |
| 3 | 衰竭，32 至 35、84 至 86、107 | 自离开时刻起的尾部假设。残余推力是价格二阶差分减去中间时刻的回复；其沿离开方向的正部，在任意有限前缀上的和都不超过同一个非负预算。 |
| 4 | 回复，40 至 42、108 | 锚、场函数与强度的全局假设。强度严格为正；低于核下沿时场值至少为该强度，高于上沿时场值至多为其负值。核内不约束，也没有回复力上界。 |
| 5 | `divNow`，101 至 105、109 | 当前时刻的事件条件。调用者提供一个历史、分解、方向上的谓词；命题只要求它在截至 `onset` 的同一前缀和分解上为真，未把它固定为某一种分类器。 |
| 6 | 最近枢配准，103 至 104、110 | 当前分解的身份条件：从第 0 段至当前切点取得最近枢，且其闭核恰等于 `s.anchor`。是存在性加等式，不是未来走势约束。 |

`DynamicsHypBundle`（91 至 96 行）另含柱组假设；柱组不是这六项之一。原命题既不要求离开当刻的价格已在核外，也没有传入回拉期限。结论中的不等式含等号，见证时刻必须严格晚于 `onset`。

### 找到纸证原件：#2322 裁定第 7.2 节

[原件第 284 至 292 行](/Volumes/AgentStorage/fm/tmp/fable-rulings/2322-RULINGS.md:284)，[带原行号的摘录](sources/2322-section7.2.txt)。指定的 [PR-1 报告第 44 行](/Volumes/AgentStorage/fm/tmp/2296-pr1/REPORT.md:44) 是台账口径，[极值预研报告第 873 至 888 行](/Volumes/AgentStorage/fm/tmp/fm-pre-block-extreme/REPORT.md:873) 抄的是命题，S7 语义裁定未载这段推导。[准备审计第 67 行](/Volumes/AgentStorage/fm/tmp/2296-ledger-gate-prep/PREP-AUDIT.md:67) 点明两项前件，[修订材料第 177 行](/Volumes/AgentStorage/fm/tmp/2296-decl-diff-d4/inputs/r2.md:177) 指向原件第 7.2 节。

以下按原件的上行例逐步展开。令起点为 `s`，第一根后续样本的时刻为 `a=s+1`，速度为 `v(t)=x(t)−x(t−1)`，预算为 `B`，回复下界为 `γ`。价格、速度和预算以下均按离散时钟计。

1. 若 `x(a) ≤ hi`，取 `a` 即得。否则，考虑 `x(a),…,x(a+m−1)` 仍全在上沿外的情形。这里只用了目标的否定或分情形，没有用活性、惯性或背驰。
2. 对每个核外中间价，**前件 4** 给出 `restore(x(a+i)) ≤ −γ`，其中 `γ>0`。由残余的**定义**，速度增量等于回复力加残余；这不是另加的运动方程。
3. 对前 `j` 步，残余之和不超过它的正部之和；**前件 3** 再给出与 `j` 无关的界 `B`。把速度递推相加得 `v(a+j) ≤ v(a)+B−γj`（`1≤j≤m`）。这里恰用到 3、4。
4. 再把速度相加，得 `x(a+m) ≤ x(a)+m(v(a)+B)−γm(m+1)/2`。原纸证取最小正整数 `M`，使 `x(a)−hi+M(max(v(a),0)+B)−γM(M+1)/2 ≤ 0`。因为 `γ>0`，负二次项终将占优。若此前没有越沿，最迟 `a+M` 时越沿。下行时把价格和残余同时取负，并把上沿换成负的下沿。
5. Lean 采用同一速度界，改以两次阿基米德比较消去二次式：先取足够晚的 `N` 使以后每步速度都不大于 `−1`，再累加直到低于上沿。证明的是票面原结论，包含上下两向。原件的显式期限是纸面附加读数，没有列作本次 Lean 定理。

最近枢配准从未进入不等式；`hi` 或 `lo` 从一开始就是该回复场所约束的锚边界。整段论证也无需由背驰分类器或双向活性来启动。

## 三、每条定理与反模型的陈述原文

以下是探索命名空间 `ChanExplore.B17` 中全部 27 条定理的陈述，保留源码顺序，省略证明体。逻辑缩写逐字如下，`Cross` 与 `Touch` 唯一的差异是后续样本的价格条件。

```lean
abbrev Test := Chan.Defs.Path.History ℚ → Decomposition ℚ → Dir → Prop
abbrev H (s : DynamicsInputs) := prefixOf s.price (s.onset + 1)
abbrev D (s : DynamicsInputs) := (s.readStage s.depth (H s)).val
abbrev Live (s : DynamicsInputs) := LivenessHyp s.rule s.readStage s.depth s.livenessBound s.price
abbrev Inertia (s : DynamicsInputs) := InertiaHyp s.price s.accelerationCap
abbrev Exhaust (s : DynamicsInputs) := ExhaustionHyp s.residual s.side s.onset s.thrustBudget
abbrev Pull (s : DynamicsInputs) := PullbackHyp s.anchor s.restore s.minRestoringForce
abbrev Now (s : DynamicsInputs) (q : Test) := q (H s) (D s) s.side
abbrev Registered (s : DynamicsInputs) := ∃ z, (D s).recent 0 (D s).steps.length = some z ∧ z.core = s.anchor
abbrev Cross (s : DynamicsInputs) := ∃ t, s.onset < t ∧
  match s.side with | .up => s.price t ≤ s.anchor.hi | .down => s.anchor.lo ≤ s.price t
abbrev Touch (s : DynamicsInputs) := ∃ t, s.onset < t ∧ s.anchor.lo ≤ s.price t ∧ s.price t ≤ s.anchor.hi
```

### [B17Cross.lean](ChanExplore/B17Cross.lean)

```lean
theorem scalar_cross (x f : ℕ → ℚ) (edge c B : ℚ) (hc : 0 < c)
    (budget : ∀ n, (Finset.range n).sum (fun i => max 0 (f i)) ≤ B)
    (step : ∀ i, edge < x (i+1) →
      (x (i+2) - x (i+1)) - (x (i+1) - x i) ≤ max 0 (f i) - c) :
    ∃ n : ℕ, 0 < n ∧ x n ≤ edge

theorem drop_four (s : DynamicsInputs) : Exhaust s → Pull s → Cross s

theorem drop_live (s : DynamicsInputs) (q : Test) :
    Inertia s → Exhaust s → Pull s → Now s q → Registered s → Cross s

theorem drop_inertia (s : DynamicsInputs) (q : Test) :
    Live s → Exhaust s → Pull s → Now s q → Registered s → Cross s

theorem drop_now (s : DynamicsInputs) :
    Live s → Inertia s → Exhaust s → Pull s → Registered s → Cross s

theorem drop_registration (s : DynamicsInputs) (q : Test) :
    Live s → Inertia s → Exhaust s → Pull s → Now s q → Cross s

theorem original (s : DynamicsInputs) (q : Test) : DivReturnsToCenterStmt s q

theorem touch_implies_cross (s : DynamicsInputs) : Touch s → Cross s
```

### [B17Market.lean](ChanExplore/B17Market.lean)

```lean
theorem mem_observed (h : List ℚ) (i : ℕ) (hi : 7 ≤ i) (ht : i+2 < h.length) :
    raw h i ∈ (reader 0 h).val.steps

theorem event_online : ConsolDivEntry rule analyse 0 3 obs .up spec .strict = true

theorem event_recent : (stage []).recent 0 (stage []).steps.length = some newZ ∧ newZ.core = anchor
```

### [B17Models.lean](ChanExplore/B17Models.lean)

```lean
theorem signal_and_registration (low : ℚ) (r : ℚ → ℚ) :
    Now (market low r) signal ∧ Registered (market low r)

theorem market_live (low : ℚ) (r : ℚ → ℚ) (hlt : low < 7) : Live (market low r)

theorem market_inertia (low : ℚ) (r : ℚ → ℚ) (h₁ : 1 ≤ low) (h₇ : low ≤ 7) :
    Inertia (market low r)

theorem inward_pull (low : ℚ) : Pull (market low inward)

theorem period_residual (low : ℚ) (r : ℚ → ℚ) (i : ℕ) :
    (market low r).residual (8+i) =
      (if i % 2 = 0 then 2*(7-low) - r low else 2*(low-7) - r 7) +
      (if i = 0 then 1 else 0)

theorem matched_budget (low : ℚ) (r : ℚ → ℚ)
    (h₁ : r low = 2*(7-low)) (h₂ : r 7 = 2*(low-7)) : Exhaust (market low r)

theorem stays_above (r : ℚ → ℚ) : ¬ Cross (market 6 r)

theorem no_finite_budget (B : ℚ) : ¬ ExhaustionHyp noBudget.residual .up 8 B

theorem exhaustion_necessary :
    Live noBudget ∧ Inertia noBudget ∧ Pull noBudget ∧ Now noBudget signal ∧
    Registered noBudget ∧ ¬ Exhaust noBudget ∧ ¬ Cross noBudget

theorem pullback_necessary :
    Live noPull ∧ Inertia noPull ∧ Exhaust noPull ∧ Now noPull signal ∧
    Registered noPull ∧ ¬ Pull noPull ∧ ¬ Cross noPull

theorem full_jump :
    Live jumping ∧ Inertia jumping ∧ Exhaust jumping ∧ Pull jumping ∧ Now jumping signal ∧
    Registered jumping ∧ Cross jumping ∧ ¬ Touch jumping

theorem bool_jump :
    DivCrossedCore rule analyse 0 3 obs [1] .up spec .strict = true ∧
    DivTouchedCore rule analyse 0 3 obs [1] .up spec .strict = false
```

### [B17Suffix.lean](ChanExplore/B17Suffix.lean)

```lean
theorem event_data :
    (stage []).steps.length = 7 ∧ (stage []).marks = [0,3] ∧
    (stage []).ledger.completed.length = 1 ∧ (stage []).ledger.centers = [oldZ,newZ] ∧
    newZ.core.lo = 3 ∧ newZ.core.hi = 5 ∧
    evalForce spec obs .up .earlier = some 6 ∧ evalForce spec obs .up .later = some 5 ∧
    jumping.residual 8 = 1 ∧ noPull.residual 8 = 1 ∧ noBudget.residual 8 = 15 ∧
    future 1 1 = [1]

theorem touch_variants_fail :
    let s := jumping
    (¬ (Live s → Inertia s → Exhaust s → Pull s → Now s signal → Registered s → Touch s)) ∧
    (¬ (Inertia s → Exhaust s → Pull s → Now s signal → Registered s → Touch s)) ∧
    (¬ (Live s → Exhaust s → Pull s → Now s signal → Registered s → Touch s)) ∧
    (¬ (Live s → Inertia s → Exhaust s → Pull s → Registered s → Touch s)) ∧
    (¬ (Live s → Inertia s → Exhaust s → Pull s → Now s signal → Touch s)) ∧
    (¬ (Exhaust s → Pull s → Touch s))

theorem all_jump_suffixes_miss (n : ℕ) :
    DivTouchedCore rule analyse 0 3 obs (future 1 n) .up spec .strict = false

theorem all_high_suffixes_miss (n : ℕ) :
    DivCrossedCore rule analyse 0 3 obs (future 6 n) .up spec .strict = false
```

## 四、C、D、E 项

### C：两项动力学前件为什么各自必需

三份模型共用九个构造的价格样本 `[5,2,4,1,7,2,5,3,8]`，时刻从 0 编到 8，方向向上。段账有七个已完成的相邻价格段，切点为 `[0,3]`，一个已完成块，两个不同中枢。后枢由 `7→2→5→3` 的三段产生，公共交为 **[3,5]**；时刻 8 的离开段 `3→8` 已可观察。与前段 `1→7` 相比，高点从 7 升至 8，端点差从 6 降至 5。项目的 `ConsolDivEntry` 在严格模式确实返回真，`divNow` 读取同一前缀和段表，不是一个恒真的占位符。以上读数见 `event_data`、`event_online`、`signal_and_registration`。

三模型均取预算 1、最低回复强度 1、惯性上界 14、活性步数界 13。自任意 `since` 起，取偶数 `j=2⌊since/2⌋+10`，在 `t=j+3≤since+13` 的已完成段表中可同时找到 `j→j+1` 的严格下跌与 `j+1→j+2` 的严格上涨。来源坐标、端点实价和方向都经 Lean 核实。形态与活性不靠空集、单点核、常值路径或空段表。

| 模型 | 时刻 8 起的价格 | 除去的前件或被反驳的结论 | 证据 |
|:---|:---|:---|:---|
| `noBudget` | `8,6,7,6,7,…` | 保留其余五项，删衰竭后不越沿 | `exhaustion_necessary`、`no_finite_budget` |
| `noPull` | `8,6,7,6,7,…` | 保留其余五项，删回复后不越沿 | `pullback_necessary` |
| `jumping` | `8,1,7,1,7,…` | 全部六项为真，越沿但永不落核 | `full_jump`、`touch_variants_fail` |

**删衰竭，纸证第 3 步失效。** `noBudget` 的场在核上方恒为 −12，在下方恒为 +12，确有一致正回复。第一个中间价是 6，二阶差分是 `7−2×6+8=3`，残余为 `3−(−12)=15`。此后残余交替为 10、14，故任何有限预算都压不住。不能再把每步推力加成固定的 `B`。从时刻 8 起，价格始终高于 5。

**删回复，纸证第 2 步失效。** `noPull` 保持同一条价格路径，把场改成 `restore(6)=+2`、`restore(7)=−2`，其他价位仍取原场。价格 6 明明在核上方，场却向外。第一步残余为 1，随后恒为 0；预算 1 正好用完。于是预算成立，而速度和里无法扣除 `γj`，价格仍只在 6、7 间往返。这两处是**删去必要项后**才会出现的漏洞；原纸证明确使用了这两项。

### D：越沿不等于样本落核

向上比较中，越沿只要求未来某个价格 `≤5`；落核还要求该价 `≥3`。向下比较则只要求未来价 `≥lo`，落核还要 `≤hi`。所以落核蕴含越沿，反向不成立。

* **B 的五个成功证明**全部针对原声明中的单侧价格结论，每一项都覆盖任意输入和上下两个方向。C 的两个反模型直接否定越沿，因而也否定落核。
* **换成离散落核**，`jumping` 是全六项均真的同一个反模型，也是四项逐删与四项同删的反模型。`inward` 在两侧给 ±12 的内向回复，第一笔同向残余恰为 1，以后为 0。时刻 9 的成交价从 8 跳到 1，此后只有 7 和 1。核宽是 2，惯性界 14 约束的是速度变化而非成交价步长。纸证第 4 步只给一侧不等式，不能从跳过区间推断有成交样本留在里面。这个失败不是某个已删前件「必需」，补齐六项也无济于事。
* **业务查询还检查在线判据、结构与后缀极值。** [Divergence.lean:302 至 325](sources/Divergence.lean#L302) 的 `confirmedBy` 还要当前在线背驰、读得到相应枢和比较窗、整个确认后缀不再刷新离开极值。一般的 `drop_four` 不会凭空推出完整布尔查询为真。在本例上有更直接的对照：对实际第一根后续样本 `[1]`，`DivCrossedCore=true` 而 `DivTouchedCore=false`；所有后续前缀的落核查询均为假。两个留在高位的 C 反模型上，所有后续前缀的越沿查询也均为假。这是 `bool_jump`、`all_jump_suffixes_miss` 和 `all_high_suffixes_miss`，不是有限时长观察。

### E：原文的对象、力度和价位边界

以下引文取自固定提交的 `docs/chanlun/text/blog/`。逐条按正本行号逐字核对，作者署名在各课第 12 行；所引行均在各自的「↑正文」之前，无行首编者注，也无行内夹注。界线为 [029:90](sources/029-第29课.md#L90)、[098:48](sources/098-第98课.md#L48)、[033:52](sources/033-第33课.md#L52)、[024:52](sources/024-第24课.md#L52)、[017:98](sources/017-第17课.md#L98)。

* [029:16](sources/029-第29课.md#L16)【正文】：「缠中说禅背驰-转折定理：某级别趋势的背驰将导致该趋势最后一个中枢的级别扩展、该级别更大级别的盘整或该级别以上级别的反趋势。」
* [029:30](sources/029-第29课.md#L30)【正文】：「该背驰段出现第一类买点发生反弹，显然，该反弹一定触及最后一个中枢的DD=min(dn)，也就是围绕该中枢震荡的最低点」。这里的最弱反弹只需触及 **DD**，正文明确说它是围绕中枢震荡的最低点，不能偷换成闭核下沿 **ZD**。
* [029:38](sources/029-第29课.md#L38)【正文】：「当反弹至少要重新触及最后一个中枢，这样，将发生转折，也就是出现盘整与上涨两种情况」。这是第 2、3 种结局的条件。第 52 行还说「是否重新回抽最后一个中枢里，如果不能，那第一种情况的可能就很大了」；第一次反弹未回枢，与笼统声称第一根或第一段必落核不同。
* [098:16](sources/098-第98课.md#L16)【正文】：「一个背驰后，无论是盘整背驰还是真正的背驰，理论只能保证其回拉原来的中枢，这是正确的思维方式，那么，回拉之后如何，这涉及预测。正确的思维是，把回拉后出现的情况进行完全的分类，根据每种分类对应的后果，决定你自己的对策。」这是「回拉原来的中枢」最直接的文字出处，没有规定离散采样算法。
* 第 24 课给出不可忽略的区分：[024:46](sources/024-第24课.md#L46)【正文】说「一旦出现背驰，其回跌，一定至少重新回到B 段的中枢里」；[024:44](sources/024-第24课.md#L44)【正文】的盘整背驰实例却是「其后的次级别回跌并不重新回到前面的中枢里」。不能把趋势背驰的断言无条件移给每一次盘整背驰后的次级回跌。

| 前件 | 原文能支撑到哪里 |
|:---|:---|
| 活性 | [017:60](sources/017-第17课.md#L60)【正文】说「对于下跌的走势来说，一旦完成，只能转化为上涨与盘整」。这是完成后的转化，不是从任意时刻起两向都在同一个步数上界内成段；后者是模型假设。 |
| 惯性 | [033:34](sources/033-第33课.md#L34)【正文】用「这就如同向天上抛球，力度大的如果还抛不高，那怎么能算力度大？」解释力度。没有给出对全部时刻的有理数二阶差分上界。 |
| 衰竭 | [033:26](sources/033-第33课.md#L26)【正文】：「对a+A+b+B+c，背驰的大概意思就是c段的力度比b的小了。」这是前后段相对强弱，有定性依据；全后缀残余推力正部累加有统一预算，是形式化选择。 |
| 一致正回复 | 同一行说「对无论向上或向下离开的，都有相同的回拉作用」。这支持中枢回拉的方向与对称性；一个作用于所有核外有理价格的一致正数下界，不是原文字面公式。 |
| `divNow` | 第 29 课的主语是「某级别趋势的背驰」，第 98 课也以「一个背驰后」开头。有事件依据，但原文没有把任意调用者传入的谓词都认作背驰。 |
| 最近枢配准 | 第 29 课指「该趋势最后一个中枢」，第 98 课指「原来的中枢」。有目标身份依据；取账本 `recent` 并逐值比对闭核是模型表达。 |

**旧教义只作旁证。** [beichi.md:652 至 657](sources/beichi.md#L652) 把趋势背驰写作「回跌/回升**至少**回到B段中枢内」，称其为严格保证；又写盘整背驰「回拉到原来的中枢内」，随后可能形成第三类点。第 41 行引的是 chan99 编纂版，本报告用上面的 098:16 单独核对了博文。[89 至 93 行](sources/beichi.md#L89) 收录三种转折分类；[99 至 104 行](sources/beichi.md#L99) 与 [623 至 631 行](sources/beichi.md#L623) 用相同回拉作用解释为什么弱的一侧会回来。[855 至 858 行](sources/beichi.md#L855) 为**离开段**区分核区间 [ZD,ZG] 与波动区间 [DD,GG]，并未把第 29 课最弱回弹的 DD 改成 ZD。第 674 行亦提及回拉，但所在段落第 669 行标为「生成态，待进一步验证」。

因此，旧教义保留了「为何回、回哪一个枢」的解释；若把「中枢内」具体落实成「至少有一个实际离散成交样本在闭核里」，强于本票六项所能保证的内容。这里的判决是形式模型的逻辑结果，不改写原文的三种走势结局。

## 五、没做完或证不出的

A 至 E 均已完成。越沿项没有未定或仅退化的判定；落核不是尚未找到证明，而是已有全六项反模型。票面另设的**非作者独审尚未进行**。本报告供独审核验，不替独审作出 PASS，不改台账、声明或票状态。

## 六、产物、校验与镜像

工作目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-2478-dyn/`。在该目录执行 `bash verify.sh` 可重建四个探索模块并打印全部公理。脚本在 `fm-pre-splitnine/NEW4` 读既有 Lake 环境，直接调用其 Lean 4.36.0，每次单线程编译一个新模块，不编译依赖。所有新构建输出都在本目录的 `build/`，镜像只收文本。

| 产物 | 内容 |
|:---|:---|
| [B17Cross.lean](ChanExplore/B17Cross.lean) | 单向标量引理、上下两向、五个削弱前件版、原声明的证明与落核蕴含越沿 |
| [B17Market.lean](ChanExplore/B17Market.lean) | 正宽中枢、非空已完成块、严格在线盘背、可读取的后续段及来源证明 |
| [B17Models.lean](ChanExplore/B17Models.lean) | 三个具体模型的前件、无限时间范围上的结论与首次跳穿的双查询 |
| [B17Suffix.lean](ChanExplore/B17Suffix.lean) | 市场的精确数值、落核六种版本的否证、任意长度后缀上的实际布尔查询 |
| [verify.sh](verify.sh)、[run-lean.sh](run-lean.sh)、[AuditAxioms.lean](AuditAxioms.lean) | 可复现的构建与核验入口 |
| [构建日志](logs/BUILD.log)、[公理日志](logs/AXIOMS.log)、[源码检查](logs/source-check.log) | 四个模块警告即失败构建通过。27 条定理的公理逐项均为 `propext, Classical.choice, Quot.sound` |
| [固定提交清单](logs/fixed.sha256)、[开工前](logs/before.sha256)、[收工后](logs/after.sha256)、[比较结论](logs/locked-diff.log) | `Chan/Defs` 与 `Chan/Hypotheses` 全部 28 个文件按路径逐项一致 |
| [资料目录](sources/)、[声明引用检索](logs/lean-references.txt) | 固定提交的材料、票面与纸证摘录 |
| [产物 SHA-256](logs/artifacts.sha256)、[镜像版报告 SHA-256](logs/report-mirror.sha256) | 前者逐文件列源码、证据、构建脚本与日志；后者核对推送时报告的字节。二进制构建输出列在本地 [构建产物 SHA-256](logs/build-products.sha256) |

**镜像分支**：`wip/fm-pre-research-mirror`，目录 `pre-research/fm-pre-2478-dyn/`。推送回执中的提交号由本地报告在单次同步后补入。镜像内可用 `git log -1 --format=%H --fixed-strings --grep='mirror(pre-research): 2478-dyn'` 取得本次发布的提交号。

**本次镜像提交 SHA**：[82eb60f08c323fc272153d6aa5be58bf8e1bd150](https://github.com/Newchanlun/NewChanlun/commit/82eb60f08c323fc272153d6aa5be58bf8e1bd150)。[推送回执](logs/MIRROR.log)及[本地交付摘要](logs/receipt.sha256)随本机报告保存。
