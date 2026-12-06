# 票 #2484 改述草案：FM-B17 越沿定理与背驰桥接假设的分离

本草案对应仓库 `Newchanlun/NewChanlun` 票 `#2484`（「[task] FM-B17 改述：越沿定理与背驰桥接假设的分离」）。草案仅提供改述方案、Lean 4.36.0 机器证据、锁差分实测与台账拟稿，不改动主干文件，不开 PR，不评论票，不改地图。后续交非作者独审，由主控定稿。

## 零、基线、产物与已定前提

- 主干基线提交：`Newchanlun/NewChanlun@6b25a7e9c46ca791c81db1362922497113f2aaf3`（远端 `origin/main`，Lean 工具链 `leanprover/lean4:v4.36.0`）。
- 草案目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-2484-b17/`（同步至分支 `wip/fm-pre-research-mirror` 的 `pre-research/fm-pre-2484-b17/`）。
- 配套 Lean 证据文件：
  - 拟定主干越沿定理模块：`lean/Chan/Proofs/DynamicsCrossing.lean`（5 条定理）。
  - 桥接假设候选、反模型与独立性证明：`lean/BridgeEvidence.lean`（30 条定理）。
  - 公理核验入口：`lean/AuditAxioms.lean`（35 条定理逐条核验，日志见 `logs/axioms.log`）。
  - 试编与锁差分脚本及结果：`scripts/run_trials.py`、`logs/trial-locks.json`。
  - 原文四步核对、教义摘录与引用检索日志：`logs/citations-check.txt`、`logs/beichi-check.txt`、`logs/refs-6b25a7e9c4.txt`、`logs/hygiene.log`。
- 已定前提（源自 `#2478`，不重开）：`pre-research/fm-pre-2478-dyn/`（27 条定理）与 `pre-research/fm-pre-2478-audit/`（独审 PASS 及 7 条补证定理）已在 Lean 4.36.0 内核证明，现行 `Chan.Hypotheses.DivReturnsToCenterStmt` 的六项前件中，活性（`LivenessHyp`）、惯性（`InertiaHyp`）、当下背驰（`divNow`）与最近枢配准四项对越沿结论逻辑上可省略，仅由推力衰竭（`ExhaustionHyp`）与一致正回复（`PullbackHyp`）两项即可推出越沿结论，且两项各自不可单删；若结论改为后续存在离散样本落入闭核，则六项合取仍存在反模型 `jumping`。

---

## 一、原文四步核对与逐句清点

本节按仓库纪律（`AGENTS.md` 博文四步核对口径）以固定提交 `6b25a7e9c4` 的博文正本 `docs/chanlun/text/blog/` 核对五处原文：票面点名的 `029:16`、`033:24`、`033:26`、`033:34`，以及主干 `Chan/Hypotheses/Dynamics.lean:100` 文档串现行引用的 `098:16`。核对日志留存 `logs/citations-check.txt`。

### 1.1 四步核对汇总表

三课作者署名均在各自第 12 行，正文界线（`---------↑正文---------`）分别为 `029:90`、`033:52`、`098:48`。五处核对结果如下：

| 处所 | 正本文件与行号 | 正文界行号 | 步 1 行号 | 步 2 逐字一致 | 步 3 界前且非行首注 | 步 4 无行内注 |
|---|---|---|---|---|---|---|
| `029:16` | `docs/chanlun/text/blog/029-第29课.md:16` | 90 | 通过 | 通过 | 通过（16 < 90，无行首注） | 通过 |
| `033:24` | `docs/chanlun/text/blog/033-第33课.md:24` | 52 | 通过 | 通过 | 通过（24 < 52，无行首注） | 通过 |
| `033:26` | `docs/chanlun/text/blog/033-第33课.md:26` | 52 | 通过 | 通过 | 通过（26 < 52，无行首注） | 通过 |
| `033:34` | `docs/chanlun/text/blog/033-第33课.md:34` | 52 | 通过 | 通过 | 通过（34 < 52，无行首注） | 通过 |
| `098:16` | `docs/chanlun/text/blog/098-第98课.md:16` | 48 | 通过 | 通过 | 通过（16 < 48，无行首注） | 通过 |

附记：`098:18` 虽在界前，但含行内编者注「（注：这个背驰非区间套，1分级别小转大）」，本草案不引用 `098:18`。`029:16`、`033:24`、`033:26`、`033:34`、`098:16` 五行均无编者注与不间断空格。

### 1.2 逐行逐句清点

#### 1. `029:16`

原文逐字：

> 缠中说禅背驰-转折定理：某级别趋势的背驰将导致该趋势最后一个中枢的级别扩展、该级别更大级别的盘整或该级别以上级别的反趋势。

逐句拆解：
- 仅此一句。属于**直接断言的具名定理陈述**，本行未给出论证、未用物理比喻、无模糊限定词。
- 可形式化命题骨架：若某级别趋势发生背驰，则后续走势落入三分支析取之一（该趋势最后一个中枢发生级别扩展；或出现该级别更大级别的盘整；或出现该级别以上级别的反趋势）。
- 上下文背景（`029:18`、`029:30`、`029:38`、`029:52`，均经界前无注核对）：`029:18` 明言「该定理的证明有点抽象，估计大多数的人都没兴趣，那就用一个例子来说明，也大致知道证明的轮廓」；`029:30` 的反证「否则，如果反弹连这都触及不了，就等于在下面又至少形成一个新的5分钟中枢，这与上中枢是最后一个矛盾」把「该中枢已是趋势最后一个中枢」作为已知前提，即以事后位置导出至少触及 `DD = min(dn)`，并未从当下背驰判据推导为何不能再形成新的同向中枢。

#### 2. `033:24`

原文逐字：

> 例如，对a+A+b+B+c，a完全可以有另一种释义，就是把a看成是围绕A这个中枢的一个波动，虽然A其实是后出现的，但不影响这种看法的意义。同样c也可以看成是针对B的一个波动，这样整个走势其实就简化为两个中枢与连接两者的一个走势。在最极端的情况下，在a+A+b+B+c的走势系列类型里，a和c并不是必然存在的，而b完全可以是一个跳空缺口，这样，整个走势就可以简化为两个孤零零的中枢。把这种看法推广到所有的走势中，那么任何的走势图，其实就是一些级别大小不同的中枢，把这些看成不同的星球，在当下位置上的星球对当下位置产生向上的力，当下位置下的产生向下的力，而这些所有力的合力构成一个总的力量，而市场当下的力，也就是当下买卖产生的力，买的是向上的力，卖的是向下的力，这也构成一个合力，前一个合力是市场已有走势构成的一个当下的力，后者是当下的交易产生的力，而研究这两种力之间的关系，就构成了市场研究的另一个角度，也就是另一种释义的过程。这是一个复杂的问题，以后会陆续说到，算是高中的课程了。

逐句拆解：
- 句 1（`例如，对a+A+b+B+c，...不影响这种看法的意义。`）：带「看成」限定，属走势多义性的视角切换，非动力学定理。
- 句 2（`同样c也可以看成是针对B的一个波动，...与连接两者的一个走势。`）：带「也可以看成」限定，属结构化简视角。
- 句 3（`在最极端的情况下，...简化为两个孤零零的中枢。`）：可形式化的结构边界说明，即 `a`、`c` 段非必存在，`b` 段可由跳空缺口承载（对应台账 B-18）。
- 句 4（`把这种看法推广到所有的走势中，...也就是另一种释义的过程。`）：带「看成」限定，属**定性物理比喻**（将不同级别中枢类比为星球引力合力，将当下买卖类比为另一合力）。此处给出的是方向直觉（上方中枢向上拉、下方中枢向下拉），未给出力的数学公式、未给出全核外一致正常数下界，亦未给出残余推力预算上界。
- 句 5（`这是一个复杂的问题，以后会陆续说到，算是高中的课程了。`）：作者明示此处暂不展开。

#### 3. `033:26`

原文逐字：

> 现在先别管什么力不力的，可以从纯粹中枢的角度对背驰给出另外的释义。对a+A+b+B+c，背驰的大概意思就是c段的力度比b的小了。那么，站在B这个中枢的角度，不妨先假设b+B+c是一个向上的过程，那么b可以看成是向下离开中枢B，而c可以看成是向上离开中枢B。所谓顶背驰，就是最后这个中枢，向上离开比向下离开要弱，而中枢有这样的特性，就是对无论向上或向下离开的，都有相同的回拉作用，既然向上离开比向下离开要弱，而向下离开都能拉回中枢，那向上的离开当然也能拉回中枢里，对于b+B+c向上的走势，这就构成顶背驰，而对于b+B+c向下的走势，就构成底背驰。对于盘整背驰，这种分析也一样有效。其实，站在中枢的角度，盘整背驰与背驰，本质上是一样的，只是力度、级别以及发生的中枢位置不同而已。

逐句拆解：
- 句 1（`现在先别管什么力不力的，可以从纯粹中枢的角度对背驰给出另外的释义。`）：明确搁置第 24 行的星球引力比喻，转入中枢角度的另一种释义。
- 句 2（`对a+A+b+B+c，背驰的大概意思就是c段的力度比b的小了。`）：带「大概意思」限定，给出趋势背驰的定性力度比较命题骨架：`force(c) < force(b)`。
- 句 3（`那么，站在B这个中枢的角度，不妨先假设b+B+c是一个向上的过程，那么b可以看成是向下离开中枢B，而c可以看成是向上离开中枢B。`）：带「不妨先假设」「可以看成」限定，将进入段 `b` 重新诠释为对 `B` 的向下离开，将离开段 `c` 诠释为向上离开。
- 句 4（`所谓顶背驰，...而对于b+B+c向下的走势，就构成底背驰。`）：包含一段**非形式的局部比较论证**，结构为：前提一 `force(c) < force(b)`；前提二直接断言中枢对向上和向下离开具有「相同的回拉作用」；前提三指出向下离开 `b` 已被拉回中枢；结论为较弱的向上离开 `c` 也能拉回中枢里（向下走势对称）。该论证省略了三项未证隐含公设（回拉关于力度的单调性、上下方向对称性、跨 `b`/`c` 不同时点的时间平移不变性，已由主干 B-31 `Chan.Audit.Literal.M19bD0StrengthenedPullbackModel` 拆出），且不含离散二阶差分残余推力预算或核外一致正常数回复场。
- 句 5（`对于盘整背驰，这种分析也一样有效。`）：直接断言该释义适用于盘整背驰。
- 句 6（`其实，站在中枢的角度，盘整背驰与背驰，本质上是一样的，只是力度、级别以及发生的中枢位置不同而已。`）：概念同构断言。

#### 4. `033:34`

原文逐字：

> 由于相应的a+A+b是一个1分钟的走势，那天故意提早开盘前发帖子，等于是现场直播B的形成，但1分钟的走势，估计能看到或保留的不多，那就用15分钟图来代替。02270945到02280945，刚好4小时，构成a+A+b，其中的A，在15分钟图上看不清楚，在1分钟图上是02271306到02271337，中枢的区间是2877到2894点，中枢波动的高点也就是b的起跌点是2915点。c段大致从02281100算起，这个c要反转成功，在相同级别内至少要表现出比b的力度不能小，这可以从MACD来辅助分析，也可以从一个最直观的位置来分析，就是必须能重新回来b的起跌点，这就如同向天上抛球，力度大的如果还抛不高，那怎么能算力度大？至于c能不能回到b的起跌点，那可以分析c内部的小级别，如果c出现顶背驰时还达不到该位置，那自然达不到了，所以这种分析都是当下的，不需要预测什么。有人问为什么要看2915点，道理就是这个。至于还让大家看5日线，只是怕大家看不懂的一个辅助办法，有了这么精确分析，所有的均线其实都没什么意义了。而c的力度不够，那就自然要回到B里，所以后面的走势就是极为自然的。站在这个角度，2888点的第一卖点没走，那么03011100的2859点也该走了，那也可以看成是对B的再次离开，这力度显然更小，当然要走了等回跌以后看情况再回补，而后面又出现了100点的回跌，然后出现底背驰，当然就是一个完美的回补点了。

逐句拆解（注：本行承接 `033:30` 的 `a+A+b+B` 中 `B` 级别大于 `A` 时从 `B` 直接反转的实盘解盘，不是标准同级两枢 `a+A+b+B+c` 趋势背驰）：
- 句 1 至 2：交代 15 分钟替代图及 2877 至 2894、2915 点等实盘坐标，属案例背景。
- 句 3（`c段大致从02281100算起，...力度大的如果还抛不高，那怎么能算力度大？`）：带「大致」限定；前半句给出反转成功的力度比较要求（`c` 力度不小于 `b`）与直观位置判据（回到 `b` 起跌点 2915）；后半句「这就如同向天上抛球，力度大的如果还抛不高，那怎么能算力度大？」属**定性物理类比**，仅说明力度应在位移高度上兑现，不蕴含 `InertiaHyp`（全时刻有理数二阶差分上界）或残余推力预算。
- 句 4 至 6：说明可用 `c` 内部小级别顶背驰当下判断能否到达 2915 点，均线仅作辅助。
- 句 7（`而c的力度不够，那就自然要回到B里，所以后面的走势就是极为自然的。`）：直接定性断语，沿用第 26、30 行的比较直觉，未给新论证。
- 句 8（`站在这个角度，...当然就是一个完美的回补点了。`）：带「也可以看成」限定的实盘复盘。

#### 5. `098:16`

原文逐字：

> 一个背驰后，无论是盘整背驰还是真正的背驰，理论只能保证其回拉原来的中枢，这是正确的思维方式，那么，回拉之后如何，这涉及预测。正确的思维是，把回拉后出现的情况进行完全的分类，根据每种分类对应的后果，决定你自己的对策。

逐句拆解：
- 句 1（`一个背驰后，...那么，回拉之后如何，这涉及预测。`）：**直接断言**理论保证的边界收束在「回拉原来的中枢」（同时覆盖盘整背驰与趋势背驰），明确声明回拉之后的走向超出理论保证范围、属于预测。本行未给出论证或类比，也未区分越沿与离散落核。
- 句 2（`正确的思维是，把回拉后出现的情况进行完全的分类，根据每种分类对应的后果，决定你自己的对策。`）：方法论原则，与 `029:16` 将回拉后走势分为三类形成结构对应。

### 1.3 特别回答：原文在「背驰」与「回拉中枢」之间做了什么

清点上述五处可见，原文在「背驰」与「回拉中枢」之间并非空白，但**没有公开可形式化的严格证明**，三类文本形态分布如下：
1. **直接断言**：`029:16`（背驰转折定理直接宣称三种结局，`029:18` 明说证明抽象、改用例子说明，`029:30` 反证以「已是最后一个中枢」为前提）与 `098:16`（直接宣称理论保证回拉原来的中枢，回拉之后不做保证）。
2. **定性物理类比**：`033:24`（多中枢如星球引力合力对阵当下买卖合力，并明示以后再说）与 `033:34`（向天上抛球，力度大则抛高）。均无数学方程。
3. **非形式局部比较论证**：`033:26`（及 `033:30`）假定中枢对上下离开有相同回拉作用，由前段 `b` 已被拉回推后段较弱的 `c` 也能拉回。该论证依赖未公开证明的全局单调性、上下对称性与时间平移不变性（见台账 B-31），更未建立「当下背驰判据为真」到「无限未来残余推力正部前缀和有界（`ExhaustionHyp`）」或「核外处处存在一致正回复下界（`PullbackHyp`）」的逻辑桥接。

---

## 二、乙的桥接假设：候选陈述、可推出性、反模型与既有假设关系

### 2.1 三种候选陈述的完整 Lean 原文

以下三种候选均使用主干 `Chan.Hypotheses.Dynamics` 现有类型（`DynamicsInputs`、`prefixOf`、`ExhaustionHyp`、`PullbackHyp`、`LivenessHyp`、`InertiaHyp`）与背驰判据参数 `divNow : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop`，不引入平行概念。在探索模块 `ChanResearch.B17Bridge`（`lean/BridgeEvidence.lean`）中已与主干编译核验，缩写 `DivPred := Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop`。

#### 候选 B1（固定预算版，`DivImpliesExhaustionHyp`）

```lean
def DivImpliesExhaustionHyp (s : DynamicsInputs)
    (divNow : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop) : Prop :=
  let h := prefixOf s.price (s.onset + 1)
  let d := (s.readStage s.depth h).val
  divNow h d s.side →
    (∃ z, d.recent 0 d.steps.length = some z ∧ z.core = s.anchor) →
    ExhaustionHyp s.residual s.side s.onset s.thrustBudget
```

语义：对给定输入 `s`，若当下背驰成立且最近枢配准到 `s.anchor`，则残余推力在预先写入 `s.thrustBudget` 的预算下衰竭。

#### 候选 B2（存在有限预算版，`DivImpliesFiniteExhaustionHyp`）

```lean
def DivImpliesFiniteExhaustionHyp (s : DynamicsInputs)
    (divNow : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop) : Prop :=
  let h := prefixOf s.price (s.onset + 1)
  let d := (s.readStage s.depth h).val
  divNow h d s.side →
    (∃ z, d.recent 0 d.steps.length = some z ∧ z.core = s.anchor) →
    ∃ budget : Rat, ExhaustionHyp s.residual s.side s.onset budget
```

语义：不要求调用方事先猜中具体数值 `s.thrustBudget`，若当下背驰成立且最近枢配准到 `s.anchor`，则存在某个非负有限预算 `budget : Rat` 使残余推力衰竭成立。配合任意预算版越沿定理 `crossing_of_exhaustion_pullback_budget`，同样推出越沿（`ChanResearch.B17Bridge.crossing_of_B2`）。

#### 候选 B3（叠加其余三项动力学前提的条件桥接版，`DivImpliesExhaustionUnderDynHyp`）

```lean
def DivImpliesExhaustionUnderDynHyp (s : DynamicsInputs)
    (divNow : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop) : Prop :=
  let h := prefixOf s.price (s.onset + 1)
  let d := (s.readStage s.depth h).val
  LivenessHyp s.rule s.readStage s.depth s.livenessBound s.price →
  InertiaHyp s.price s.accelerationCap →
  PullbackHyp s.anchor s.restore s.minRestoringForce →
  divNow h d s.side →
    (∃ z, d.recent 0 d.steps.length = some z ∧ z.core = s.anchor) →
    ∃ budget : Rat, ExhaustionHyp s.residual s.side s.onset budget
```

语义：测试「即使把活性、惯性与一致正回复三项假设都加进前件，背驰与最近枢配准能否推出存在有限推力预算」。

### 2.2 三问核查结果与 Lean 证据

#### 问 1：能否从现有定义推出？

**结论：B1、B2、B3 均不能从主干现有定义推出，三者都不是定理，而是需要显式假设的独立命题。** 即使将 `divNow` 实例化为主干真实的严格模式盘整背驰 `ConsolDivEntry`（或 `DivOnline`）或两中枢严格趋势背驰 `TrendDiv`，且同时满足活性、惯性、一致正回复与线性回复，推力衰竭对任何有限预算仍可不成立。

#### 问 2：有没有反模型？（具体输入与内核求值结果）

在 `lean/BridgeEvidence.lean` 中构造了两个非退化内核反模型，均基于基线 `6b25a7e9c4` 的 `Seg.ofBounds` 与 `DirectedEndpoints`：

1. **反模型 M1：`ChanResearch.B17Bridge.consolNoBudget`**（盘整背驰 `ConsolDivEntry = true`）
   - 构造输入：`rule = sameLevelRule 0 noCapRule`，`depth = 0`，`onset = 8`，`side = .up`，`anchor = [3, 5]`（宽度 2），`accelerationCap = 14`，`thrustBudget = 1`，`minRestoringForce = 1`，`livenessBound = 13`。
   - 价格轨迹：`obsC = [5, 2, 4, 1, 7, 2, 5, 3, 8]`（时刻 0 至 8），时刻 9 起奇偶交替 `6, 7, 6, 7, ...`，始终严格高于核上沿 5。
   - 回复场：`strongLinearInwardC p := if p < 3 then (3 - p) + 12 else if 5 < p then -(p - 5) - 12 else 0`（核外同时满足一致正回复强度 12 与线性回复 `κ = 1, slack = 0`）。
   - 内核求值结果：
     - `ConsolDivEntry baseRule analyseC 0 3 obsC .up specC .strict = true`（`ChanResearch.B17Bridge.consol_event_online`）；
     - `signalC` 与最近枢配准 `newZC.core = [3, 5]` 均真（`ChanResearch.B17Bridge.consol_signal_and_reg`）；
     - 时刻 8 起残余依次为 `16, 12, 15, 12, 15, ...`（均不小于 12，`ChanResearch.B17Bridge.period_residualC`），故对任意 `B : ℚ` 均无有限预算（`ChanResearch.B17Bridge.consolNoBudget_no_finite_budget`），且价格永不越沿（`ChanResearch.B17Bridge.consol_stays_above`）；
     - 汇总定理 `ChanResearch.B17Bridge.countermodel_consol_refutes_all_bridges`：在 `LivenessHyp`、`InertiaHyp`、`PullbackHyp`、`LinearPullbackHyp`、`signalC`、最近枢配准六项同真的情况下，同时证伪 `¬ DivImpliesExhaustionHyp consolNoBudget signalC`、`¬ DivImpliesFiniteExhaustionHyp consolNoBudget signalC` 与 `¬ DivImpliesExhaustionUnderDynHyp consolNoBudget signalC`。

2. **反模型 M2：`ChanResearch.B17Bridge.trendNoBudget`**（两中枢严格趋势背驰 `TrendDiv = true`，直接对应 `029:16`「某级别趋势的背驰」）
   - 构造输入：`rule = sameLevelRule 0 noCapRule`，`depth = 0`，`onset = 8`，`side = .up`，`anchor = [6, 7]`（宽度 1），`accelerationCap = 18`，`thrustBudget = 1`，`minRestoringForce = 1`，`livenessBound = 13`。
   - 价格轨迹：`obsT = [1, 4, 2, 3, 8, 5, 7, 6, 10]`（时刻 0 至 8），形成两个教义外缘严格向上分离的中枢：`oldZT`（段 0 至 2，核心 `[2, 3]`，外缘 `[1, 4]`）与 `newZT`（段 4 至 6，核心 `[6, 7]`，外缘 `[5, 8]`，`4 < 5` 严格分离）；连接段 `b`（`3→8`，端点差力度 5）与离开段 `c`（`6→10`，端点差力度 4 < 5，且创新高 `10 > 8`）。时刻 9 起价格奇偶交替 `8, 9, 8, 9, ...`，始终严格高于核上沿 7。
   - 回复场：`strongLinearInwardT p := if p < 6 then (6 - p) + 12 else if 7 < p then -(p - 7) - 12 else 0`。
   - 内核求值结果：
     - `oldZT.core = [2, 3]`、`newZT.core = [6, 7]`、`evalForce specT obsT .up .earlier = some 5`、`evalForce specT obsT .up .later = some 4`、`TrendDiv baseRule analyseT 0 0 obsT .up specT .strict = true`、`DivOnline baseRule analyseT 0 0 obsT .up specT .strict = true`（`ChanResearch.B17Bridge.trend_event_data`）；
     - 时刻 8 起残余依次为 `16, 12, 15, 12, 15, ...`（`ChanResearch.B17Bridge.trendNoBudget_residual`），对任意 `B : ℚ` 均无有限预算（`ChanResearch.B17Bridge.trendNoBudget_no_finite_budget`），且永不越沿（`ChanResearch.B17Bridge.trendNoBudget_stays_above`）；
     - 汇总定理 `ChanResearch.B17Bridge.countermodel_trend_refutes_all_bridges`：在 `LivenessHyp`、`InertiaHyp`、`PullbackHyp`、`LinearPullbackHyp`、`TrendDiv`（`signalT`）与最近枢配准同真的情况下，同时证伪 B1、B2、B3。

#### 问 3：与台账及其他动力学假设是否重复、是否互相蕴含？

先列出严格蕴含链（均为单向蕴含，反向均由内核反例分离）：

$$\mathrm{ExhaustionHyp} \implies \mathrm{B1} \implies \mathrm{B2} \implies \mathrm{B3}$$

- 正向蕴含定理：`ChanResearch.B17Bridge.exhaustion_implies_B1`、`ChanResearch.B17Bridge.B1_implies_B2`、`ChanResearch.B17Bridge.B2_implies_B3`。
- 三道反向分离定理：
  - `B1 ↛ ExhaustionHyp`：`ChanResearch.B17Bridge.B1_not_implies_exhaustion`（在 `consolNoBudget` 上取 `divNow := fun _ _ _ => False`，B1 成立但任意有限预算的 `ExhaustionHyp` 均不成立）。语义上，`ExhaustionHyp` 是无条件未来预算假设，而桥接假设将其条件化在当下背驰与最近枢配准之时，因此二者不重复。
  - `B2 ↛ B1`：`ChanResearch.B17Bridge.B2_not_implies_B1`（在 `consolJumpingZeroBudget = marketC 1 inwardC 0` 上，实际残余正部总和为 1 故 `∃ B, ExhaustionHyp ... B` 成立即 B2 为真，但 `s.thrustBudget = 0` 使 B1 为假）。
  - `B3 ↛ B2`：`ChanResearch.B17Bridge.B3_not_implies_B2`（在 `accelNoPullModel` 上，回复场恒零且自时刻 8 起 `priceAccel t = 8 + (t - 8)^2`，`PullbackHyp` 为假使 B3 空真成立，但 `signalC` 与配准成立且每步残余恒为 2 使任何有限预算均不成立，故 B2 为假）。

再列出与 `Chan/Hypotheses/Dynamics.lean` 其余假设及台账相关 B 条目的关系表：

| 对照假设或台账条目 | 所在位置 | 与 B1 / B2 / B3 的逻辑关系 | 证据或说明 |
|---|---|---|---|
| `ExhaustionHyp`（B-17、B-30） | `Chan/Hypotheses/Dynamics.lean:32` | `ExhaustionHyp → B1 → B2 → B3`，反向均不成立，**不重复** | `exhaustion_implies_B1`、`B1_not_implies_exhaustion` |
| `LivenessHyp`（B-23、B-24、B-30） | `Chan/Hypotheses/Dynamics.lean:16` | **双向互不蕴含，独立** | 正向 `countermodel_consol_refutes_all_bridges` / `countermodel_trend_refutes_all_bridges`；反向 `B1_not_implies_liveness_pullback_linear`（`constZeroModel`） |
| `InertiaHyp`（B-17、B-30） | `Chan/Hypotheses/Dynamics.lean:26` | **双向互不蕴含，独立** | 正向同上两反模型；反向 `B1_not_implies_inertia`（`quadZeroRestModel`，`price t = -t^3`、回复场恒零，残余 `-(6i+6) ≤ 0` 满足预算 0 而二阶差分无界） |
| `PullbackHyp`（B-17、B-30） | `Chan/Hypotheses/Dynamics.lean:40` | **双向互不蕴含，独立** | 正向同上两反模型；反向 `B1_not_implies_liveness_pullback_linear` |
| `LinearPullbackHyp`（#2322 U-7 对照） | `Chan/Hypotheses/Dynamics.lean:47` | **双向互不蕴含，独立** | 正向同上两反模型；反向 `B1_not_implies_liveness_pullback_linear` |
| `SymUnimodalBarGroupHyp`（024:28） | `Chan/Hypotheses/Dynamics.lean:55` | 作用对象为 `List Rat` 柱高，与 `DynamicsInputs` 载体正交，**不重复** | 类型域不相交 |
| `EfficientPriceMarket` / `NonIdenticalTrading`（B-30、030:24/32） | `Chan/Hypotheses/Dynamics.lean:149,156` | 作用对象为 `TaggedMarket`，主干无到 `DynamicsInputs` 的连接公理，**不重复** | 载体不同，分属微观市场层与离散轨迹动力学层 |
| B-15 / B-16 / B-18 / B-19 / B-20 / B-21 | `Chan/Defs/Dynamics/Divergence.lean` | 均为因果形态或事后确认布尔定义，不含未来推力界假设，**不重复** | 纯定义层，不产生动力学推力约束 |
| B-31 `M19bD0StrengthenedPullbackModel` | `Chan/Audit/Literal/DynamicsAndAudit.lean:167` | 抽离式三公设逻辑模型（抽象谓词 `pulledBack : Nat → LeaveDir → Int → Prop`），不连 `DynamicsInputs` 残余推力与回复场，**不重复** | 审计层字面模型，载体不同 |
| `ChanDyn/Thrust.lean` 与 `ChanDyn/Well.lean` | `ChanDyn/` | 独立研究模型 `ThrustModel`/`WellModel`，未接 `StageReader`/`Decomposition`/`divNow`，**不重复** | 探索研究层，载体不同 |

### 2.3 `BridgeEvidence.lean` 全部新增定理陈述汇总

全部 30 条定理已在 Lean 4.36.0 下以 `-DwarningAsError=true -DautoImplicit=false` 零告警编译通过，传递公理均落在 `[propext, Classical.choice, Quot.sound]` 内（见 `logs/axioms.log`）。其中组合与分离主定理全限定名与陈述如下：

```lean
theorem ChanResearch.B17Bridge.exhaustion_implies_B1 (s : DynamicsInputs) (divNow : DivPred)
    (he : ExhaustionHyp s.residual s.side s.onset s.thrustBudget) :
    DivImpliesExhaustionHyp s divNow

theorem ChanResearch.B17Bridge.B1_implies_B2 (s : DynamicsInputs) (divNow : DivPred)
    (hb : DivImpliesExhaustionHyp s divNow) :
    DivImpliesFiniteExhaustionHyp s divNow

theorem ChanResearch.B17Bridge.B2_implies_B3 (s : DynamicsInputs) (divNow : DivPred)
    (hb : DivImpliesFiniteExhaustionHyp s divNow) :
    DivImpliesExhaustionUnderDynHyp s divNow

theorem ChanResearch.B17Bridge.crossing_of_B1 (s : DynamicsInputs) (divNow : DivPred)
    (hbridge : DivImpliesExhaustionHyp s divNow)
    (hp : PullbackHyp s.anchor s.restore s.minRestoringForce)
    (hdiv : divNow (prefixOf s.price (s.onset + 1))
      (s.readStage s.depth (prefixOf s.price (s.onset + 1))).val s.side)
    (hreg : ∃ z, (s.readStage s.depth (prefixOf s.price (s.onset + 1))).val.recent 0
      (s.readStage s.depth (prefixOf s.price (s.onset + 1))).val.steps.length = some z ∧
      z.core = s.anchor) :
    ∃ t, s.onset < t ∧
      match s.side with
      | .up => s.price t ≤ s.anchor.hi
      | .down => s.anchor.lo ≤ s.price t

theorem ChanResearch.B17Bridge.crossing_of_B2 (s : DynamicsInputs) (divNow : DivPred)
    (hbridge : DivImpliesFiniteExhaustionHyp s divNow)
    (hp : PullbackHyp s.anchor s.restore s.minRestoringForce)
    (hdiv : divNow (prefixOf s.price (s.onset + 1))
      (s.readStage s.depth (prefixOf s.price (s.onset + 1))).val s.side)
    (hreg : ∃ z, (s.readStage s.depth (prefixOf s.price (s.onset + 1))).val.recent 0
      (s.readStage s.depth (prefixOf s.price (s.onset + 1))).val.steps.length = some z ∧
      z.core = s.anchor) :
    ∃ t, s.onset < t ∧
      match s.side with
      | .up => s.price t ≤ s.anchor.hi
      | .down => s.anchor.lo ≤ s.price t

theorem ChanResearch.B17Bridge.crossing_of_B3 (s : DynamicsInputs) (divNow : DivPred)
    (hbridge : DivImpliesExhaustionUnderDynHyp s divNow)
    (hl : LivenessHyp s.rule s.readStage s.depth s.livenessBound s.price)
    (hi : InertiaHyp s.price s.accelerationCap)
    (hp : PullbackHyp s.anchor s.restore s.minRestoringForce)
    (hdiv : divNow (prefixOf s.price (s.onset + 1))
      (s.readStage s.depth (prefixOf s.price (s.onset + 1))).val s.side)
    (hreg : ∃ z, (s.readStage s.depth (prefixOf s.price (s.onset + 1))).val.recent 0
      (s.readStage s.depth (prefixOf s.price (s.onset + 1))).val.steps.length = some z ∧
      z.core = s.anchor) :
    ∃ t, s.onset < t ∧
      match s.side with
      | .up => s.price t ≤ s.anchor.hi
      | .down => s.anchor.lo ≤ s.price t

theorem ChanResearch.B17Bridge.countermodel_consol_refutes_all_bridges :
    LivenessHyp consolNoBudget.rule consolNoBudget.readStage consolNoBudget.depth
      consolNoBudget.livenessBound consolNoBudget.price ∧
    InertiaHyp consolNoBudget.price consolNoBudget.accelerationCap ∧
    PullbackHyp consolNoBudget.anchor consolNoBudget.restore consolNoBudget.minRestoringForce ∧
    LinearPullbackHyp consolNoBudget.anchor consolNoBudget.restore 1 0 ∧
    signalC (prefixOf consolNoBudget.price 9) (consolNoBudget.readStage 0 (prefixOf consolNoBudget.price 9)).val .up ∧
    (∃ z, (consolNoBudget.readStage 0 (prefixOf consolNoBudget.price 9)).val.recent 0
      (consolNoBudget.readStage 0 (prefixOf consolNoBudget.price 9)).val.steps.length = some z ∧
      z.core = consolNoBudget.anchor) ∧
    (∀ B : ℚ, ¬ ExhaustionHyp consolNoBudget.residual .up 8 B) ∧
    (¬ ∃ t, consolNoBudget.onset < t ∧ consolNoBudget.price t ≤ consolNoBudget.anchor.hi) ∧
    ¬ DivImpliesExhaustionHyp consolNoBudget signalC ∧
    ¬ DivImpliesFiniteExhaustionHyp consolNoBudget signalC ∧
    ¬ DivImpliesExhaustionUnderDynHyp consolNoBudget signalC

theorem ChanResearch.B17Bridge.countermodel_trend_refutes_all_bridges :
    LivenessHyp trendNoBudget.rule trendNoBudget.readStage trendNoBudget.depth
      trendNoBudget.livenessBound trendNoBudget.price ∧
    InertiaHyp trendNoBudget.price trendNoBudget.accelerationCap ∧
    PullbackHyp trendNoBudget.anchor trendNoBudget.restore trendNoBudget.minRestoringForce ∧
    LinearPullbackHyp trendNoBudget.anchor trendNoBudget.restore 1 0 ∧
    signalT (prefixOf trendNoBudget.price 9) (trendNoBudget.readStage 0 (prefixOf trendNoBudget.price 9)).val .up ∧
    (∃ z, (trendNoBudget.readStage 0 (prefixOf trendNoBudget.price 9)).val.recent 0
      (trendNoBudget.readStage 0 (prefixOf trendNoBudget.price 9)).val.steps.length = some z ∧
      z.core = trendNoBudget.anchor) ∧
    (∀ B : ℚ, ¬ ExhaustionHyp trendNoBudget.residual .up 8 B) ∧
    (¬ ∃ t, trendNoBudget.onset < t ∧ trendNoBudget.price t ≤ trendNoBudget.anchor.hi) ∧
    ¬ DivImpliesExhaustionHyp trendNoBudget signalT ∧
    ¬ DivImpliesFiniteExhaustionHyp trendNoBudget signalT ∧
    ¬ DivImpliesExhaustionUnderDynHyp trendNoBudget signalT

theorem ChanResearch.B17Bridge.B1_not_implies_exhaustion :
    DivImpliesExhaustionHyp consolNoBudget (fun _ _ _ => False) ∧
    ∀ B : ℚ, ¬ ExhaustionHyp consolNoBudget.residual .up 8 B

theorem ChanResearch.B17Bridge.B2_not_implies_B1 :
    DivImpliesFiniteExhaustionHyp consolJumpingZeroBudget signalC ∧
    ¬ DivImpliesExhaustionHyp consolJumpingZeroBudget signalC

theorem ChanResearch.B17Bridge.B3_not_implies_B2 :
    DivImpliesExhaustionUnderDynHyp accelNoPullModel signalC ∧
    ¬ DivImpliesFiniteExhaustionHyp accelNoPullModel signalC

theorem ChanResearch.B17Bridge.B1_not_implies_liveness_pullback_linear :
    DivImpliesExhaustionHyp constZeroModel (fun _ _ _ => True) ∧
    ¬ LivenessHyp constZeroModel.rule constZeroModel.readStage constZeroModel.depth
        constZeroModel.livenessBound constZeroModel.price ∧
    ¬ PullbackHyp constZeroModel.anchor constZeroModel.restore constZeroModel.minRestoringForce ∧
    ¬ LinearPullbackHyp constZeroModel.anchor constZeroModel.restore 1 0

theorem ChanResearch.B17Bridge.B1_not_implies_inertia :
    DivImpliesExhaustionHyp quadZeroRestModel (fun _ _ _ => True) ∧
    ¬ InertiaHyp quadZeroRestModel.price quadZeroRestModel.accelerationCap
```

---

## 三、越沿定理（拟定落点 `Chan/Proofs/DynamicsCrossing.lean`）

### 3.1 完整定理陈述原文

证明模块 `lean/Chan/Proofs/DynamicsCrossing.lean` 仅导入 `Chan.Hypotheses.Dynamics`、`Mathlib.Algebra.Order.Archimedean.Basic`、`Mathlib.Tactic.Linarith`（符合 `verification/runner/run.py:2527-2528` 对 `Chan.Proofs` 的导入规则），完全使用主干现有类型与谓词，未造平行概念。五条定理的完整陈述原文如下：

```lean
theorem Chan.Proofs.DynamicsCrossing.scalar_crossing
    (x f : ℕ → ℚ) (edge c B : ℚ) (hc : 0 < c)
    (budget : ∀ n, (Finset.range n).sum (fun i => max 0 (f i)) ≤ B)
    (step : ∀ i, edge < x (i + 1) →
      (x (i + 2) - x (i + 1)) - (x (i + 1) - x i) ≤ max 0 (f i) - c) :
    ∃ n : ℕ, 0 < n ∧ x n ≤ edge

theorem Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback_raw
    (price : InfPath Rat) (onset : Nat) (side : Dir) (anchor : Bar Rat)
    (restore : Rat → Rat) (budget strength : Rat) :
    ExhaustionHyp
      (fun t => (price (t + 2) - price (t + 1)) - (price (t + 1) - price t) - restore (price (t + 1)))
      side onset budget →
    PullbackHyp anchor restore strength →
    ∃ t, onset < t ∧
      match side with
      | .up => price t ≤ anchor.hi
      | .down => anchor.lo ≤ price t

theorem Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback_budget
    (s : DynamicsInputs) (budget : Rat) :
    ExhaustionHyp s.residual s.side s.onset budget →
    PullbackHyp s.anchor s.restore s.minRestoringForce →
    ∃ t, s.onset < t ∧
      match s.side with
      | .up => s.price t ≤ s.anchor.hi
      | .down => s.anchor.lo ≤ s.price t

theorem Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback
    (s : DynamicsInputs) :
    ExhaustionHyp s.residual s.side s.onset s.thrustBudget →
    PullbackHyp s.anchor s.restore s.minRestoringForce →
    ∃ t, s.onset < t ∧
      match s.side with
      | .up => s.price t ≤ s.anchor.hi
      | .down => s.anchor.lo ≤ s.price t

theorem Chan.Proofs.DynamicsCrossing.divReturnsToCenter_of_exhaustion_pullback
    (s : DynamicsInputs)
    (divNow : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop) :
    DivReturnsToCenterStmt s divNow
```

若采用写法乙（新增桥接假设并删除旧 `DivReturnsToCenterStmt`），则用以下组合定理替代末条 `divReturnsToCenter_of_exhaustion_pullback`（以候选 B2 为例，已在 `scripts/run_trials.py` 的 `option_B_B2` 试编通过；B1 与 B3 对应版本同已试编通过）：

```lean
theorem Chan.Proofs.DynamicsCrossing.crossing_of_div_bridge (s : DynamicsInputs)
    (divNow : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop) :
    let h := prefixOf s.price (s.onset + 1)
    let d := (s.readStage s.depth h).val
    DivImpliesFiniteExhaustionHyp s divNow →
    PullbackHyp s.anchor s.restore s.minRestoringForce →
    divNow h d s.side →
    (∃ z, d.recent 0 d.steps.length = some z ∧ z.core = s.anchor) →
    ∃ t, s.onset < t ∧
      match s.side with
      | .up => s.price t ≤ s.anchor.hi
      | .down => s.anchor.lo ≤ s.price t
```

### 3.2 与 `#2478` 研究目录定理的对应关系

| 本模块定理 | `#2478` 对应定理（`ChanExplore.B17`） | 关系 | 说明 |
|---|---|---|---|
| `scalar_crossing` | `B17Cross.lean` 的 `scalar_cross` | 同义 | 类型与证明策略一致，归入 `Chan.Proofs.DynamicsCrossing` |
| `crossing_of_exhaustion_pullback_raw` | 无直接同名定理 | 加强（改述） | 平铺主干字段，不要求调用方构造 `DynamicsInputs` 中未参与证明的 `rule`、`readStage`、`depth`、`accelerationCap`、`livenessBound` 五项字段 |
| `crossing_of_exhaustion_pullback_budget` | 无直接同名定理 | 加强（参数化） | 允许独立传入预算参数 `budget : Rat` 而非锁定 `s.thrustBudget`，以便与候选 B2（存在有限预算）直接衔接 |
| `crossing_of_exhaustion_pullback` | `B17Cross.lean` 的 `drop_four` | 同义 | 展开缩写 `Exhaust`、`Pull`、`Cross` 后与 `drop_four` 定义相等 |
| `divReturnsToCenter_of_exhaustion_pullback` | `B17Cross.lean` 的 `original` | 同义 | 直接给出主干现行 `DivReturnsToCenterStmt` 的证明（仅用于保留原声明的写法丙） |
| `crossing_of_div_bridge`（写法乙组合定理） | `#2478` 无对应定理 | 新增 | 将显式桥接假设与越沿定理拼接回带 `divNow` 和最近枢配准的业务结论 |

---

## 四、三种写法对语句锁的影响、引用处置、PR 拆分与副本试编

### 4.1 门禁角色规则实核（`precheck.py` 与 `EnvGates.lean`）

经实读基线 `6b25a7e9c4` 的 `formal_math/verification/precheck/precheck.py:28-39` 与 `formal_math/verification/auditor/Auditor/EnvGates.lean:32-33`：

1. **PR 角色路径归属**（`precheck.py:28-39`）：
   - `decl`：`Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Audit/Literal/`、`Chan/Proxy/`、`ChanChallenge/`、`ChanDyn/`、`sources/`、`blueprint/`、`statement-lock.json`、`formalization.yaml`、`garbage-signoffs.yaml`、`HISTORY.md`。**`Chan/Hypotheses/` 明确归属 `decl` 角色**；`decl` 不能动 `Chan/Proofs/` 与 `ChanTest/`。
   - `proof`：`Chan/Thm/`、`Chan/Proofs/`、`Chan/Exec/`、`Chan/Final/`、`Chan/Final.lean`、`Chan.lean`、`ChanTest/`、`ChanDyn/`、`ChanExplore/`、`ChanExplore.lean`。`proof` 不能动 `Chan/Defs/`、`Chan/Hypotheses/`、`statement-lock.json`、`formalization.yaml`、`HISTORY.md`。
   - `audit`：`Chan/Audit/Math/`、`Chan/Audit/Separation/`、`Chan/Audit/Cases/`、`ChanTest/`。
2. **受锁模块前缀**（`EnvGates.lean:32-33`）：`lockedMod` 涵盖 `Chan.Defs`、`Chan.Hypotheses`、`Chan.Audit.Literal`、`ChanChallenge`。因此 `Chan/Hypotheses/Dynamics.lean` 内的声明改动均进入 `statement-lock.json`，而 `Chan/Proofs/` 不进入声明锁。

### 4.2 全仓 `DivReturnsToCenterStmt` 引用检索与三种写法下的处置

在基线 `6b25a7e9c4` 全仓检索（排除 `.git` 与禁止触碰的旧目录 `formal/`，见 `logs/refs-6b25a7e9c4.txt`），`DivReturnsToCenterStmt` 共命中 4 处，且无任何 Lean 模块导入 `Chan.Hypotheses.Dynamics` 或调用该声明：

| 命中位置 | 性质 | 写法甲（删旧 / 就地改写） | 写法乙（拆成越沿定理 + 桥接假设） | 写法丙（原形不动） |
|---|---|---|---|---|
| `formal_math/Chan/Hypotheses/Dynamics.lean:101` | 受锁定义本体 | 删去该定义（或就地改为两前件定义） | 删去 `DivReturnsToCenterStmt`，新增桥接假设定义（如 `DivImpliesFiniteExhaustionHyp`） | 保持不动 |
| `formal_math/statement-lock.json:3428` | 声明锁条目 | 删去该键（或更新该键哈希） | 删去 `Chan.Hypotheses.DivReturnsToCenterStmt`，新增桥接假设键 | 保持不动 |
| `formal_math/HISTORY.md:21` | 原典修订台账 B-17 | 按甲版拟稿重写 B-17 | 按乙版拟稿重写 B-17 | 按丙版拟稿重写 B-17 |
| `formal_math/formalization.yaml:1193` | 机读台账 B-17 `history_revision`（及 `:1138-1140` `target_modules`） | 与 `HISTORY.md:21` 同步更新（若选删旧，`target_modules` 仍留 `Chan.Hypotheses.Dynamics` 因 `ExhaustionHyp`/`PullbackHyp` 在此） | 与 `HISTORY.md:21` 同步更新 | 与 `HISTORY.md:21` 同步更新 |

注：`formal_math/formalization.yaml:1509` 的 `"Chan.Hypotheses.Dynamics"` 属于 B-24（引用 `LivenessHyp`），三种写法均不受影响。

### 4.3 三种写法的语句锁差分、目录改动面、PR 拆分与副本试编实测

已在临时副本上对 6 个具体落地变体（甲-删旧、甲-就地改写、乙-B2、乙-B1、乙-B3、丙-原形不动）逐一用 Lean 4.36.0（`-DwarningAsError=true -DautoImplicit=false`）实际试编，并运行主干 `Auditor.EnvGates` 计算完整锁差分（基线 `Chan.Hypotheses.*` 122 条锁键与 `statement-lock.json` 100% 匹配，实测输出见 `logs/trial-locks.json`）。**6 个变体全部零告警编译通过，均无多余派生锁键（如 `match_1`）产生。**

| 写法与变体 | 受锁声明：删 | 受锁声明：改 | 受锁声明：增 | `Chan/Defs` | `Chan/Hypotheses` | `Chan/Proofs` | `Chan/Audit` | PR 拆分与角色 | 副本试编 |
|---|---|---|---|---|---|---|---|---|---|
| 甲（删旧版，`option_A_delete`） | `Chan.Hypotheses.DivReturnsToCenterStmt`（`2d03d46f...`） | 无 | 无 | 不动 | 改 `Dynamics.lean`（删原命题） | 增 `DynamicsCrossing.lean` | 不动 | 2 张：先 `decl` PR（删声明 + 锁 + 两份台账），后 `proof` PR（新增越沿定理模块） | 通过（零告警） |
| 甲（就地改写版，`option_A_inplace`） | 无 | `Chan.Hypotheses.DivReturnsToCenterStmt`（`2d03d46f...` 改为 `a83e8b6e...`） | 无 | 不动 | 改 `Dynamics.lean`（改写为两前件命题） | 增 `DynamicsCrossing.lean` | 不动 | 2 张：先 `decl` PR（改声明 + 锁 + 两份台账），后 `proof` PR（新增越沿定理模块） | 通过（零告警） |
| 乙（候选 B2，`option_B_B2`） | `Chan.Hypotheses.DivReturnsToCenterStmt`（`2d03d46f...`） | 无 | `Chan.Hypotheses.DivImpliesFiniteExhaustionHyp`（`c0316716...`） | 不动 | 改 `Dynamics.lean`（删旧命题，增 B2 桥接假设） | 增 `DynamicsCrossing.lean`（越沿定理 + `crossing_of_div_bridge`） | 不动（可选另开 `audit` 或在 `proof` 的 `ChanTest/` 放反模型回归） | 2 张：先 `decl` PR（换声明 + 锁 + 两份台账），后 `proof` PR（越沿定理、组合定理及可选 `ChanTest/` 见证） | 通过（零告警） |
| 乙（候选 B1，`option_B_B1`） | `Chan.Hypotheses.DivReturnsToCenterStmt`（`2d03d46f...`） | 无 | `Chan.Hypotheses.DivImpliesExhaustionHyp`（`c218a579...`） | 不动 | 改 `Dynamics.lean`（删旧命题，增 B1 桥接假设） | 增 `DynamicsCrossing.lean` | 同上 | 2 张（`decl` + `proof`） | 通过（零告警） |
| 乙（候选 B3，`option_B_B3`） | `Chan.Hypotheses.DivReturnsToCenterStmt`（`2d03d46f...`） | 无 | `Chan.Hypotheses.DivImpliesExhaustionUnderDynHyp`（`aff784c8...`） | 不动 | 改 `Dynamics.lean`（删旧命题，增 B3 桥接假设） | 增 `DynamicsCrossing.lean` | 同上 | 2 张（`decl` + `proof`） | 通过（零告警） |
| 丙（原形不动，`option_C_keep`） | 无 | 无 | 无 | 不动 | 不动 | 增 `DynamicsCrossing.lean`（若落主干证明） | 不动 | 若仅改台账：1 张 `decl` PR（只改 `HISTORY.md` 与 `formalization.yaml`）；若同步落主干证明：2 张（`decl` 改两份台账 + `proof` 增 `DynamicsCrossing.lean`） | 通过（零告警） |

注：上述精确 SHA-256 哈希全文记录于 `logs/trial-locks.json`：
- 旧键 `Chan.Hypotheses.DivReturnsToCenterStmt`：`2d03d46fa0a6412902f5eea0493d2fa32c2eadec2cff0d06f660ec2c13fe1964`
- 甲（就地改写）新键 `Chan.Hypotheses.DivReturnsToCenterStmt`：`a83e8b6ec65c9b1267dd4edd43999b49309cc9dbfedae62c11564e0ebeb13a87`
- 乙-B2 新键 `Chan.Hypotheses.DivImpliesFiniteExhaustionHyp`：`c03167163d7dddaa14d504e51b2aa0aaa704990e6e0cad49439a018f5fb2f125`
- 乙-B1 新键 `Chan.Hypotheses.DivImpliesExhaustionHyp`：`c218a579d93acb689868f885d2b8bf7dd36c4f0d38d1b0fbd68ab4025cc047f5`
- 乙-B3 新键 `Chan.Hypotheses.DivImpliesExhaustionUnderDynHyp`：`aff784c809962770f2f8a9c890ddd4554c06cb211259ed32fd517aa7685a6691`

附注关于做法细节：若写法乙考虑「不删 `DivReturnsToCenterStmt` 而额外再增一条桥接假设」，则声明锁变为「删 0 改 0 增 1」，但主干 `Chan/Hypotheses/Dynamics.lean` 会同时保留一条已知含四项逻辑多余前件且本身可证的旧声明与一条新桥接假设，语义重叠。

---

## 五、旁证汇总（仅作旁证摆出）

### 5.1 旧线地图 `#854` 的结论

出处：`gh issue view 854 -R Newchanlun/NewChanlun`（标题「力度与背驰的精确定义：测度论重建与『背驰必转折』的可证性」，状态 `CLOSED`）。核心结论摘录：
- 地图正文明写「验收测试执行不了（`#869` 第 4 问裁定）」：`NE_q`（`Div_q ⟹ ¬Ext_q`）是力度定义的验收测试，但六轮推导已定死它在公开原文范围内无法执行，因为 `Div_q` 属动力学、而 `¬Ext_q` 是未来的形态事件，二者之间的桥（`EM_q` 的逆否）缠师没有公开。
- 关图划出项 A 明写：`072:34` 所言「前提转化为某些几何结构」在 `#864` 已精确化为「微观异质性如何限制价格结构的未来支持」，但原文没有交付；继续攻「定理那一格」需要新语料或新公理。

### 5.2 `.chanlun/definitions/beichi.md` 的相关裁定

出处：基线 `6b25a7e9c4` 的 `.chanlun/definitions/beichi.md`（全文 1024 行，核对日志见 `logs/beichi-check.txt`）：
- 第 41 行与第 47 行：第 41 行收录的「理论只能保证其回拉原来的走势中枢」实出编纂版 `chan99 0016:21`，非博文第 24 课原文（博文对应正本为 `098:16`）。
- 第 89 至 93 行与第 99 至 104 行：分别收录 `029:16` 背驰转折定理三分支与 `033:26` 中枢对称回拉释义。
- 第 524 至 536 行（`#869` 第 3 问裁定）：将主命题定为 `NE_q : Div_q(T_q^d, τ) ⟹ ¬Ext_q(T_q^d)`，并说明为何不取无时间指标的 `TU_q`（因 `017:22` 与 `017:36` 无条件成立，若无时间点约束则 `Div_q` 未起作用）。
- 第 574 至 579 行（`#869` 第 4 问裁定）：原文逐字「但六轮推导（`analysis/beichi_*.md`）已定死：这道测试在公开原文范围内无法执行」，指出「`Div_q` 是力度比较/动力学，`¬Ext_q` 是未来的形态事件，二者之间的桥即 `EM_q` 的逆否，缠师没有公开」。
- 第 623 至 631 行：从中枢角度复述 `033:26` 对称回拉直觉。
- 第 652 至 657 行：「背驰后的理论保证」写趋势背驰「回跌/回升至少回到 B 段中枢内」（称严格理论保证）、盘整背驰「回拉到原来的中枢内 / 但不一定大幅反转，可能形成第三类买卖点后继续原方向」。
- 第 669 至 674 行：标注「结论（生成态，待进一步验证）」，其中第 674 行写「背驰一定导致至少回拉到中枢」。

### 5.3 `#2322` 裁定第 7.2、7.3 节

出处：`/Volumes/AgentStorage/fm/tmp/fable-rulings/2322-RULINGS.md` 第 284 至 313 行（并见 `gh issue view 2322 -R Newchanlun/NewChanlun --comments` 结论摘要）。

- **第 7.2 节「论证」（`2322-RULINGS.md:284-306`）要点与原文摘录**：
  - 第 (1) 项（`:286-292`）给出选项 B（一致正回复 `PullbackHyp zone restore γ`）加推力预算（`ExhaustionHyp r .up s B`）推出有限步越沿的纸面证明与显式期限 `M`；第 292 行原文逐字：「这个证明只用了回复假设与衰竭假设，没有用到惯性假设、活性假设与柱组假设。这本身是 M19b 红线第 3 条要求保留的“逐项剥离”信息。」
  - 第 (2) 项（`:294-300`）给出三个精确反例证明线性回复假设（选项 A）推不出越沿（带误差时区间外有平衡点 `x ≡ 2`；无误差时 `x(t) = 2^(-t)` 无限逼近不触沿；有阻尼时零外力仍不到达）。
  - 第 (3) 项（`:302`）说明与 `033:26`/`033:30` 的对应：一致正下界是支持「中枢有相同回拉作用」比较论证的定量下界形式，同时保持回复函数为任意函数以兼容 `033:24` 多中枢合力读法。
  - 第 (4) 至 (5) 项（`:304-306`）排除参数化下界族（下确界趋零时可构造有限预算永不越沿反例），并指出一致正回复与线性回复不可比、作为并列假设保留。
- **第 7.3 节「三条必须写明的限制」（`2322-RULINGS.md:308-313`）要点与原文摘录**：
  1. 第 310 行：「**只有下界，没有上界，所以会过冲。**」周期轨道满足一致正回复与零推力预算却永不落核，因此能证的是越沿而非落核。
  2. 第 311 行：「**与作用范围有界不能同时假设。**」研究库的 `WellBoundedRange`（`ChanDyn/Well.lean:34-38`）与 `PullbackHyp` 联立无解，同时作前提会使命题空真。
  3. 第 312 行：「**研究库的落核型命题有显式反例。**」`ChanDyn/Thrust.lean:37-43` 的 `ReturnUnderBudgetStmt` 在核 `[-1, 1]`、回复力 4、外力恒零、初位 2、初速 0、预算 0 下三前提成立而对任意期限 `BoundedReturn` 不成立。

---

## 六、台账 B-17 三版拟稿

以下三版拟稿均满足 `HISTORY.md` B-17 正文与 `formalization.yaml` B-17 `history_revision` 逐字一致的要求，仅登记有 Lean 定理或内核见证支撑的事实。

### 6.1 写法甲拟稿（以删旧版为例；若采就地改写版，把「删去旧六前件命题」改为「将原声明改写为两前件命题」）

> 收窄动力学保证为两前件越沿定理，证明落于 Chan/Proofs/DynamicsCrossing.lean（Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback 及平铺参数版 crossing_of_exhaustion_pullback_raw），并从 Chan/Hypotheses/Dynamics.lean 删去旧六前件命题 Chan.Hypotheses.DivReturnsToCenterStmt：依 #2478 与 #2484，原六项前件中活性（LivenessHyp）、惯性（InertiaHyp）、当下背驰（divNow）与最近枢配准四项对越沿结论逻辑上可省略，仅由推力衰竭（ExhaustionHyp）与一致正回复（PullbackHyp）两项即可推出离开时刻之后存在严格更晚时刻越过或触及离开侧核沿（与 Chan/Defs/Dynamics/Divergence.lean 的 DivCrossedCore、DivTouchedCore 显式区分越沿与离散落核；若结论改为后续存在离散样本落入闭核，原六项合取仍存在反模型，见 #2478）；推力衰竭与一致正回复两项各自不可单删（反模型见 #2478）。本越沿定理不包含当下背驰谓词，背驰与未来推力衰竭之间在公开原文中无严格数学桥接（见 029:16、033:24、033:26、033:34、098:16 四步核对及 #854、#2322 旁证）；029:16 三种结局继续按回拉后完全分类处理，实盘样本待独立行情数据回归。

### 6.2 写法乙拟稿（以候选 B2 `DivImpliesFiniteExhaustionHyp` 为例；若取 B1 或 B3，替换对应声明名与预算表述）

> 依 #2478 与 #2484，将原 B-17 六前件混合命题 Chan.Hypotheses.DivReturnsToCenterStmt 拆分为已证数学定理与显式经验桥接假设两部分，并从 Chan/Hypotheses/Dynamics.lean 删去旧混合声明：（1）越沿定理落于 Chan/Proofs/DynamicsCrossing.lean（Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback_budget、crossing_of_exhaustion_pullback 与 crossing_of_exhaustion_pullback_raw），证明仅由推力衰竭（ExhaustionHyp）与一致正回复（PullbackHyp）即可推出离开时刻之后存在严格更晚时刻越过或触及离开侧核沿（与 Chan/Defs/Dynamics/Divergence.lean 的 DivCrossedCore、DivTouchedCore 显式区分越沿与离散落核；若结论改为后续离散样本落入闭核则原六项合取仍有反模型，见 #2478；推力衰竭与一致正回复各自不可单删）；（2）在 Chan/Hypotheses/Dynamics.lean 新增显式背驰桥接假设 Chan.Hypotheses.DivImpliesFiniteExhaustionHyp，陈述当下背驰（divNow）且最近枢配准到 s.anchor 时存在某个非负有限预算使推力衰竭成立，并在 Chan/Proofs/DynamicsCrossing.lean 给出组合定理 crossing_of_div_bridge（由该桥接假设、一致正回复、当下背驰与最近枢配准推出越沿）。该桥接假设属独立经验假设，原文 033:24/033:26/033:34 仅有定性物理比喻与局部比较说理、029:16/098:16 为直接断言，不可由主干现有定义推出：在严格在线盘整背驰（ConsolDivEntry = true）与两中枢严格趋势背驰（TrendDiv = true）两个非退化内核反模型上，活性、惯性、一致正回复、线性回复、当下背驰与最近枢配准同时成立而对任意有限预算推力衰竭均不成立，且该桥接假设与主干既有动力学假设均不重复（详见 #2484 证据）；029:16 三种结局继续按回拉后完全分类处理，实盘样本待独立行情数据回归。

### 6.3 写法丙拟稿（命题原形不动，证明落于 `Chan/Proofs/DynamicsCrossing.lean`）

> 维持 Chan.Hypotheses.DivReturnsToCenterStmt（Chan/Hypotheses/Dynamics.lean:101-114）原形不变，不动声明锁，仅要求后续存在时刻越过或触及离开侧核沿（与 Chan/Defs/Dynamics/Divergence.lean 的 DivCrossedCore、DivTouchedCore 显式区分越沿与离散落核），将 029:16 背驰转折定理三种结局改写为回拉后的完全分类（去无条件必然），实盘样本待独立行情数据回归。依 #2478 与 #2484，原命题已由机器证明成立（Chan/Proofs/DynamicsCrossing.lean 的 divReturnsToCenter_of_exhaustion_pullback），且其六项前件中活性（LivenessHyp）、惯性（InertiaHyp）、当下背驰（divNow）与最近枢配准四项对越沿结论逻辑上可省略，仅由推力衰竭（ExhaustionHyp）与一致正回复（PullbackHyp）两项即可推出越沿（crossing_of_exhaustion_pullback 与 crossing_of_exhaustion_pullback_raw），该两项各自不可单删；若结论改为后续存在离散样本落入闭核则六项合取仍存在反模型（见 #2478）。当下背驰在现行命题的推导中不起逻辑作用，其与推力衰竭之间的桥接在主干现有定义下不可推出（见 #2484 反模型见证）。

---

## 七、三种写法得失对照与起草人倾向

### 7.1 客观得失对照（事实部分）

| 维度 | 写法甲（删旧或两前件改写 + 越沿定理） | 写法乙（越沿定理 + 显式桥接假设） | 写法丙（原形不动 + 改记台账） |
|---|---|---|---|
| 数学结构诚实度 | 越沿定理去除四项多余前件，表述最精炼；但 B-17 声明面不再出现 `divNow` 与最近枢配准 | 把可证算术核心（越沿定理）与不可证经验缺口（桥接假设）显式拆开，组合定理保留背驰回拉业务接口 | 保留一条已证含四项多余前件且可证恒真的命题在 `Chan/Hypotheses/` 中，背驰参数在证明中被忽略 |
| 与原文 `029:16`/`098:16`/`033:26` 的对应 | 诚实反映两前件可证部分不含背驰，但「背驰回拉中枢」的经验桥梁仅留于文档台账、不在 Lean 声明中显式成文 | 与原文清点及 `#854`/`#2322` 一致：已证部分归 `Chan/Proofs/`，原文缺证的「背驰推出推力衰竭」显式标为 `Chan/Hypotheses/` 的独立假设 | 形式上保留了背驰参数，但易让读者误以为六前件共同承重，需依赖台账文字才能看清背驰未起作用 |
| 语句锁改动 | 删 1 键（或改 1 键） | 删 1 键，增 1 键（总键数不变，仍为 122 条） | 零改动 |
| 现有调用方破坏面 | 零（全仓无 Lean 调用方） | 零（全仓无 Lean 调用方） | 零 |
| PR 数量 | 2 张（`decl` + `proof`） | 2 张（`decl` + `proof`） | 改台账且落主干证明同样为 2 张（`decl` + `proof`）；若不落主干证明则 1 张 `decl` |

### 7.2 起草人倾向（与上文事实分开陈述）

起草人倾向 **写法乙，且桥接假设取候选 B2（`DivImpliesFiniteExhaustionHyp`，存在有限预算版）**，并同步删去旧的 `DivReturnsToCenterStmt`。

理由中**数学事实部分**：
1. `#2478` 与本草案已证，越沿结论由推力衰竭与一致正回复两项即得，其余四项可省略；
2. 本草案的两个非退化内核反模型（盘整背驰 `consolNoBudget` 与两中枢趋势背驰 `trendNoBudget`）已证，B1、B2、B3 均不能从主干现有定义推出，确实构成独立假设，且与既有动力学假设均不重复；
3. `B2_not_implies_B1` 已证，B1 把结论绑死在输入结构预先填好的 `s.thrustBudget` 数值上，会因预算参数填小而对实际总推力有限的轨道判假；而 B2 仅断言存在有限预算，配合 `crossing_of_exhaustion_pullback_budget` 已足以与 `PullbackHyp` 推出越沿（`crossing_of_B2`）；
4. 与 B3 相比，B2 不把在越沿证明中未起作用的 `LivenessHyp` 与 `InertiaHyp` 再次塞回桥接假设的前件里；
5. 全仓对 `DivReturnsToCenterStmt` 零 Lean 调用方，删旧增新不产生下游迁移成本，且 `option_B_B2` 已在副本试编通过并测出精确单键替换锁差分。

理由中**工程与表达取舍部分**（非数学强制，供独审与主控裁决）：
1. 在「声明最精简（甲）」「显式标出经验缺口（乙）」「零锁变更（丙）」三者之间，选择把「背驰到推力衰竭」这个核心经验缺口以独立声明固定在 `Chan/Hypotheses/`，便于后续 FM-42 或实证回归直接以该声明为锚点，而非仅留在自然语言台账里；
2. 若主控偏好尽量少增受锁假设名、认为 B-17 只需在主干保留已证的纯动力学越沿定理并把缺口留于文档与 B-31，则写法甲（删旧版 `option_A_delete`）在数学上同样干净无瑕；
3. 若主控希望 `Chan/Hypotheses/Dynamics.lean` 暂零锁变动，写法丙亦可成立，但代价是 `Chan/Hypotheses/` 内继续挂着一条可由四行代码证明、且 `divNow` 参数被忽略的旧命题。

---

## 八、未做完或未决事项

1. **待裁定项（不属本起草任务范围）**：
   - 最终采纳写法甲、乙还是丙；若采写法乙，定夺候选 B2、B1 还是 B3（以及是否同时将 `BridgeEvidence.lean` 中的反模型与分离见证并入 `proof` PR 的 `ChanTest/` 或另开 `audit` PR 放入 `Chan/Audit/Separation/`）；若采写法甲，定夺删去 `DivReturnsToCenterStmt`（`option_A_delete`）还是就地改写（`option_A_inplace`）。
2. **未做项（按任务边界刻意不做）**：
   - 未修改主干任何文件，未开 `decl` / `proof` PR，未在票 `#2484` 发表评论，未改地图。
   - 未在 Linux `prlimit` 环境下运行完整七步门禁 `precheck.py` / `runner/run.py`（`precheck.py:95-96` 明确限制仅支持 Linux `/usr/bin/prlimit` 环境；本机为 macOS，已完成等价的 Lean 4.36.0 `-DwarningAsError=true -DautoImplicit=false` 试编、`Auditor.EnvGates` 精确锁差分计算、公理核验与源码卫生检查，完整七步门禁将在后续 `decl` / `proof` PR 的 CI 中实跑）。
   - 未探索将 `EfficientPriceMarket`、`NonIdenticalTrading`（`TaggedMarket` 载体）桥接到 `DynamicsInputs` 残余推力预算的形式化公理（属独立课题，超出 B-17 改述范围）。
