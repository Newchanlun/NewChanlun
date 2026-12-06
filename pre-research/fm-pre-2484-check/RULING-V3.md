## 结论草稿第二版（主控 Claude Fable 5.2 起草；已按第一轮核对的 10 处替换文字修订）

证据：草案 `pre-research/fm-pre-2484-b17/`（镜像提交 `90e9d01410`，起草 `gemini-4-neon`）；独审 `pre-research/fm-pre-2484-audit/`（镜像提交 `bb3f16fe27`，`gpt-6.2-astra`，含补证 `B17Audit`）。第一轮核对 `pre-research/fm-pre-2484-check/`（镜像提交 `282777d71c`，`gemini-4-neon`）。基线主干 `6b25a7e9c4`。

### 一、已核实的事实

F1. 越沿只需两项。`ExhaustionHyp`（对任意给定预算）与 `PullbackHyp` 推出：离开时刻之后存在严格更晚的时刻，价格越过或触及离开侧核沿（草案 `Chan.Proofs.DynamicsCrossing.crossing_of_exhaustion_pullback_budget`、`crossing_of_exhaustion_pullback`、`crossing_of_exhaustion_pullback_raw`）。单删这两项中的任一项，都有保留其余五项而不越沿的反例（#2478 的 `exhaustion_necessary`、`pullback_necessary`）。这是一组充分条件，不是每次越沿的必要条件。

F2. 现行 `Chan.Hypotheses.DivReturnsToCenterStmt` 是定理。它对任意 `s` 与任意 `divNow` 成立（草案 `divReturnsToCenter_of_exhaustion_pullback`），证明不使用活性、惯性、`divNow` 与最近枢配准这四项前件。

F3. 把 `098:16` 的断言按本包既有接口操作化为 B0：

```lean
def B0 (s : DynamicsInputs)
    (q : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop) : Prop :=
  let h := prefixOf s.price (s.onset + 1)
  let d := (s.readStage s.depth h).val
  q h d s.side →
    (∃ z, d.recent 0 d.steps.length = some z ∧ z.core = s.anchor) →
    ∃ t, s.onset < t ∧
      match s.side with
      | .up => s.price t ≤ s.anchor.hi
      | .down => s.anchor.lo ≤ s.price t
```

它是现行 `DivReturnsToCenterStmt` 去掉四项动力学前件（活性、惯性、推力衰竭、一致正回复）后剩下的部分（仅形参名 `divNow` 改写为 `q`）。该操作化引入了离散时刻、抽象背驰谓词参数 `q`、显式最近枢配准与带等号的单侧核沿不等式（且未要求 `onset` 时价格在核外）；其中把「回拉」写成「越过或触及离开侧核沿」沿用 #2322 U-3、U-7 的口径，`098:16` 本身没有区分越沿与落入中枢。

F4. B0 不能由主干定义推出。在盘整背驰（`consolNoBudget`）与两中枢趋势背驰（`trendNoBudget`）两个反模型上，主干背驰判据（`ConsolDivEntry`、`DivOnline` 与 `TrendDiv`、`DivOnline`）在所给前缀上算得为真，最近枢配准、活性、惯性、一致正回复、线性回复（`κ = 1, slack = 0`）均成立，而价格永不越沿，从而 B0 为假（草案 `countermodel_consol_refutes_all_bridges`、`countermodel_trend_refutes_all_bridges`、`consol_event_online`、`trend_event_data`，独审 `B17Audit.two_refute_b0` 与 `Supplement.lean` 内核重算）。这两个模型的读层器与分析器是为给定前缀构造的，结论是「主干接口上没有这条普遍蕴含」，不是行情上的失败率。

F5. B0 不是只能空真成立。独审 `B17Audit.active_agreement` 给出背驰与配准都为真、且确实越沿的模型。

F6. 经过推力预算的三个桥（B1 固定预算、B2 存在有限预算、B3 再带活性惯性回复前件）也都不能由主干定义推出（同两个反模型），彼此有严格的单向蕴含 `ExhaustionHyp → B1 → B2 → B3`。它们与 B0 的关系：一般输入上互不可比（`B17Audit.finite_without_crossing`：三桥与事件均真而 B0 为假；`B17Audit.crossed_without_budget`：事件、活性、惯性、一致正回复、线性回复与 B0 均真，而对任意有限预算均违反 `ExhaustionHyp`，且 B3 为假）；一致正回复成立时，B2 直接推出 B0（`B17Audit.b2_p`），B1 经草案 `B1_implies_B2` 接 `B17Audit.b2_p`（或直接由草案 `crossing_of_B1`）推出 B0；仅有一致正回复时 B3 推不出 B0（`B17Audit.b3_p_without_crossing`），需活性、惯性与一致正回复同立才推出 B0（`B17Audit.b3_lip`）；以上反向均不成立（`B17Audit.crossed_without_budget`）。

F7. 原文（五处均四步核对通过）。`098:16` 直接断言背驰后「理论只能保证其回拉原来的中枢」，并要求对回拉后的情况分类；`029:16` 直接断言趋势背驰后的三种结局；`033:24` 先作中枢与连接段的结构视角简化，再以星球引力与买卖合力作类比；`033:26` 对同一中枢的一对离开作比较（明说上下有相同的回拉作用）；`033:34` 兼有抛球类比、具体点位判断与案例断语。五处都没有出现「未来残余推力的有限预算」这个量，也没有给出从背驰到回拉的形式证明（`033:26` 仅有基于单对比较的文字说理）。

F8. `033:26` 的一对离开比较可以另写成一个局部候选。主干 B-31 已有相关审计对象：无约束时比较论证有自由赋值反例，加上全局单调、上下对称、时间不变三项则可证（独审 `B17Audit.free_pair_fails`、`B17Audit.strengthened_pair_closes`）。但其中抽象的「被拉回」没有接到具体价格路径上的核沿事件。

### 二、裁定

1. 在本包现行定义与接口（不预支推力衰竭）下，将「背驰回拉中枢」操作化为 B0 时，它是一条经验假设，不是定理。依据 F4、F5、F7。

2. 现行 `DivReturnsToCenterStmt` 不再充当 B-17 的命题，删去。依据 F2：它对任意 `s : DynamicsInputs` 与任意合法类型的 `divNow` 都可证，背驰与最近枢配准在其中不起逻辑作用；留在 `Chan/Hypotheses/` 会让人误以为「背驰回中枢」已被形式化为一条待检假设，而它在逻辑上仅凭六项前件中的推力衰竭与一致正回复即已成立，是被 F1 两前件定理（前件更少、结论相同）所蕴含的永真弱推论。票面的写法丙（原形不动）因此不取。

3. 票面的写法甲（只留两前件定理）单独也不取：定理要落，但只落定理的话，原文的断言在形式化里没有对应物。

4. B-17 的命题取 B0 的形状，作为 `Chan/Hypotheses/` 里的显式经验假设；两前件越沿定理落 `Chan/Proofs/`，并给出充分条件定理：存在预算的 `ExhaustionHyp` 加 `PullbackHyp` 对任意 `q` 推出 `DivReturnsToCenterHyp s q`（实际推出其越沿后件，不使用 `q` 与配准前件）。取 B0 而不取 B1 至 B3 的理由是 F6、F7：推力预算是本包引入的机制量，所核原文没有出现；B1 在事件成立时断言预设预算下的推力衰竭，B2 与 B3 在各自前件成立时断言存在满足全时域 `ExhaustionHyp` 的有限推力预算，而在 `crossed_without_budget` 中，事件、活性、惯性、一致正回复、线性回复与 B0（在 `t = 9` 越沿）均成立，却因越沿后持续振荡使全时域残余和发散、对任意有理数预算均违反 `ExhaustionHyp` 且否定 B1 至 B3。因此，存在有限推力预算不是 B0（即使叠加活性、惯性、一致正回复、线性回复）的逻辑推论。B0 按本包既有接口操作化 `098:16`，不再额外引入推力预算机制承诺。

5. B1、B2、B3 登记为机制型备选（在一般输入上与 B0 互不可比；在附加一致正回复，或对 B3 再附加活性与惯性后，各自严格强于 B0 并作为其充分条件的三种假设），定义、蕴含链与分离见证留在 #2484 的研究与独审目录，不入主干受锁声明。

6. `033:26` 的局部比较候选登记为未接通：它与价格路径上的越沿事件之间没有形式化的联系，本票不处理。

7. `029:16` 的趋势背驰三分支不是本票结论的一部分；台账 B-17 里不把越沿定理写成三分支的依据。

### 三、落地（另走 PR，各经独立验收）

- `decl` PR：`Chan/Hypotheses/Dynamics.lean` 删 `DivReturnsToCenterStmt`，增 B0（拟名 `DivReturnsToCenterHyp`）；语句锁删 1 键增 1 键；两份台账 B-17 同步改写。在基线 `6b25a7e9c4` 排除已归档旧目录 `formal/` 后的全仓范围内，对旧名的引用只有该定义、锁与两份台账，没有 Lean 下游。
- `proof` PR：`Chan/Proofs/DynamicsCrossing.lean`（越沿定理与上述充分条件定理）；`ChanTest/` 里放 B0 的两个反模型、一个非空真见证与「已越沿而无有限预算」见证。
- 「现行命题可证」这一事实随旧声明删除而不再有主干定理与之对应，出处留在 #2478 与 #2484 的研究目录，台账照实写。

### 四、更正（草案里的说法，以独审为准）

- 草案自报 35 条定理，实际 37 条。
- 「独立假设」只指各自不能由主干定义推出；B1 至 B3 之间有严格单向蕴含，并不相互独立。
- 「与既有动力学假设均不重复」只对活性、惯性、一致正回复、线性回复四项有双向分离见证；对柱组、交易市场、B-31 等是接口层面的观察，不是独立性定理。
- `033:26` 的「三项隐含公设」是本包给出的一组充分条件，不是原文说的；在三条全局公设中，原文明说过的对应项只有该中枢对上下离开有相同的回拉作用（且针对该中枢而非全局公理）。
- 改述不是把旧命题「等价拆开」：新假设不由旧命题推出。

### 五、落地试编（第一轮核对人在基线副本上的实测，供落地票使用）

- 三个文件零告警编过：`Chan/Hypotheses/Dynamics.lean`（删旧增新）、`Chan/Proofs/DynamicsCrossing.lean`（四条越沿定理加一条充分条件定理 `divReturnsToCenterHyp_of_exists_exhaustion_pullback`）、`ChanTest/DynamicsCrossingWitnesses.lean`（两个反模型、一个非空真见证、一个「已越沿而无有限预算」见证；41 个定义、11 条定理）。两个新模块都不导入 `ChanExplore` 或研究命名空间。
- 语句锁差分：删 `Chan.Hypotheses.DivReturnsToCenterStmt`（`2d03d46f…`），增 `Chan.Hypotheses.DivReturnsToCenterHyp`（`be0f80cf…`），改 0 键；完整锁保持 3560 键。
- `decl` PR 四个文件（`Dynamics.lean`、语句锁、两份台账），`proof` PR 两个文件（`DynamicsCrossing.lean`、`DynamicsCrossingWitnesses.lean`）；预检的路径与形状规则未拦下任何一项。
- 这是 macOS 上的试编与审计程序实跑，不等于 Linux 七步门禁通过；七步由落地 PR 各自跑。
