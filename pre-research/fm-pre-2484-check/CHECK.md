# 票 #2484 独审补证与结论草稿非作者核对报告

核对对象：
1. 独审目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-2484-audit/`（镜像 `bb3f16fe276b3df5ab339583e5e6fed792ea9f76` 的 `pre-research/fm-pre-2484-audit/`，命名空间 `B17Audit` 与报告 `AUDIT.md`）。经 `diff -rq` 核对，本地审计目录与镜像一致；本地草案目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-2484-b17/` 与镜像 `90e9d0141026f332152de9c753445a178f5cb059` 一致。
2. 主控 Claude Fable 5.2 起草的结论草稿全文。

基线：`formal_math` 主干提交 `6b25a7e9c46ca791c81db1362922497113f2aaf3`；Lean 工具链 `v4.36.0`；编译选项 `--threads=2 -DwarningAsError=true -DautoImplicit=false`。

## K1 补证重编与公理扫描

重编结果：在基线 `6b25a7e9c46ca791c81db1362922497113f2aaf3` 的私有 `git archive` 副本上，依次从源码编译依赖模块、`Chan/Proofs/DynamicsCrossing.lean`、`BridgeEvidence.lean`、`B17Cross.lean`、`Supplement.lean`、`InterfaceAudit.lean`，以及 `PrintSupplement.lean`、`PrintInterface.lean`、`PrintAll.lean`，均零错误、零告警通过（开启 `-DwarningAsError=true -DautoImplicit=false`）。

禁用标识符扫描：对审计目录 5 个 `.lean` 文件（`Supplement.lean`、`InterfaceAudit.lean`、`PrintAll.lean`、`PrintSupplement.lean`、`PrintInterface.lean`）、草案目录 3 个 `.lean` 文件（`Chan/Proofs/DynamicsCrossing.lean`、`BridgeEvidence.lean`、`AuditAxioms.lean`）及依赖 `B17Cross.lean` 去注释后按禁用词清单（`sorry`、`admit`、`axiom`、`unsafe`、`partial`、`opaque`、`implemented_by`、`extern`、`native_decide`、`include_str`、`eval%`、`by_elab`、`run_tac`、`run_cmd`、`run_meta`、`run_elab`、`sudo`、`trace`、`success_if_fail_with_msg`、`#eval`、`#eval!`、`#exit`、`sorryAx`、`ofReduceBool`、`trustCompiler`、`lcProof`）扫描，总命中数为 0。

传递公理检查：通过 Lean 元程序枚举 `B17Audit` 命名空间内所有非内部定理常量，共 12 条（另有 14 条 `def`/`abbrev` 辅助声明：`B0`、`B1`、`B2`、`B3`、`E`、`Event`、`I`、`L`、`Lin`、`P`、`asym`、`lowCap`、`passed`、`yes`）。12 条 `B17Audit.*` 定理中，2 条无公理依赖，10 条仅依赖 `[propext, Classical.choice, Quot.sound]`，非白名单公理数为 0。同步复验草案 37 条定理，每条均仅依赖 `[propext, Classical.choice, Quot.sound]`。

### `B17Audit` 全部定理名单与完整陈述（12 条）

1. `B17Audit.nonneg_budget_iff`（公理：`[propext, Classical.choice, Quot.sound]`）
```lean
theorem B17Audit.nonneg_budget_iff (s : DynamicsInputs) :
    (∃ b : Rat, ExhaustionHyp s.residual s.side s.onset b) ↔
    ∃ b : Rat, 0 ≤ b ∧ ExhaustionHyp s.residual s.side s.onset b
```

2. `B17Audit.b2_p`（公理：`[propext, Classical.choice, Quot.sound]`）
```lean
theorem B17Audit.b2_p (s : DynamicsInputs) (q : DivPred) :
    B2 s q → P s → B0 s q
```

3. `B17Audit.b3_lip`（公理：`[propext, Classical.choice, Quot.sound]`）
```lean
theorem B17Audit.b3_lip (s : DynamicsInputs) (q : DivPred) :
    B3 s q → L s → I s → P s → B0 s q
```

4. `B17Audit.active_agreement`（公理：`[propext, Classical.choice, Quot.sound]`）
```lean
theorem B17Audit.active_agreement :
    Event yes signalC ∧ L yes ∧ I yes ∧ P yes ∧ E yes ∧
    B1 yes signalC ∧ B2 yes signalC ∧ B3 yes signalC ∧ B0 yes signalC
```

5. `B17Audit.two_refute_b0`（公理：`[propext, Classical.choice, Quot.sound]`）
```lean
theorem B17Audit.two_refute_b0 :
    ¬ B0 consolNoBudget signalC ∧ ¬ B0 trendNoBudget signalT
```

6. `B17Audit.crossed_without_budget`（公理：`[propext, Classical.choice, Quot.sound]`）
```lean
theorem B17Audit.crossed_without_budget :
    Event passed signalC ∧ L passed ∧ I passed ∧ P passed ∧ Lin passed ∧
    B0 passed signalC ∧ (∀ b : Rat, ¬ ExhaustionHyp passed.residual .up 8 b) ∧
    ¬ B3 passed signalC
```

7. `B17Audit.finite_without_crossing`（公理：`[propext, Classical.choice, Quot.sound]`）
```lean
theorem B17Audit.finite_without_crossing :
    Event consolNoPull signalC ∧ E consolNoPull ∧ B1 consolNoPull signalC ∧
    B2 consolNoPull signalC ∧ B3 consolNoPull signalC ∧ ¬ B0 consolNoPull signalC
```

8. `B17Audit.vacuous`（公理：`[propext, Classical.choice, Quot.sound]`）
```lean
theorem B17Audit.vacuous (s : DynamicsInputs) :
    B0 s (fun _ _ _ => False)
```

9. `B17Audit.free_pair_fails`（公理：`[]`）
```lean
theorem B17Audit.free_pair_fails :
    Chan.Audit.Literal.b31_localPairwiseArgumentUnforced
```

10. `B17Audit.strengthened_pair_closes`（公理：`[]`）
```lean
theorem B17Audit.strengthened_pair_closes :
    Chan.Audit.Literal.m19bD0_strengthenedPullbackClosure
```

11. `B17Audit.b2_p_without_event`（公理：`[propext, Classical.choice, Quot.sound]`）
```lean
theorem B17Audit.b2_p_without_event :
    B2 consolNoBudget (fun _ _ _ => False) ∧ P consolNoBudget ∧
    ¬ ChanExplore.B17.Cross consolNoBudget
```

12. `B17Audit.b3_p_without_crossing`（公理：`[propext, Classical.choice, Quot.sound]`）
```lean
theorem B17Audit.b3_p_without_crossing :
    Event lowCap signalC ∧ L lowCap ∧ P lowCap ∧ Lin lowCap ∧
    B3 lowCap signalC ∧ ¬ B0 lowCap signalC
```

## K2 补证的含义与独立见证重算

独立验证方法：在 `CheckK2.lean` 中仅调用主干函数（`prefixOf`、`ConsolDivEntry`、`TrendDiv`、`DivOnline`、`recent`、`DynamicsInputs.residual`）与具体输入定义，以 `decide +kernel` 直接重算，不调用 `B17Audit.*` 或草案待验定理的结论作为求值输入；另以独立 Python 脚本重算残余序列、价格尾与二阶差分极值。

### 1. `B17Audit.B0` 与 F3、现行 `DivReturnsToCenterStmt` 并排对照

经逐字符比对，`Supplement.lean` 第 11 至 20 行的 `B17Audit.B0` 与结论草稿 F3 代码块完全逐字一致（`B0_VERBATIM_MATCH = True`）。

与主干 `formal_math/Chan/Hypotheses/Dynamics.lean` 第 101 至 114 行并排对照：

| 构成部分 | 现行 `DivReturnsToCenterStmt` | `B17Audit.B0` |
|:--|:--|:--|
| 参数列表 | `(s : DynamicsInputs) (divNow : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop) : Prop` | `(s : DynamicsInputs) (q : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop) : Prop`（仅形参名 `divNow` 改为 `q`，类型相同） |
| 局部绑定 | `let h := prefixOf s.price (s.onset + 1)` 与 `let d := (s.readStage s.depth h).val` | 逐字相同 |
| 四项动力学前件 | `LivenessHyp ... → InertiaHyp ... → ExhaustionHyp ... → PullbackHyp ... →` | 已全部去掉 |
| 剩余主体 | `divNow h d s.side → (∃ z, d.recent 0 d.steps.length = some z ∧ z.core = s.anchor) → ∃ t, s.onset < t ∧ match s.side with \| .up => s.price t ≤ s.anchor.hi \| .down => s.anchor.lo ≤ s.price t` | 逐字相同（仅 `divNow` 写为 `q`） |

结论：`B17Audit.B0` 确为现行 `DivReturnsToCenterStmt` 去掉 `LivenessHyp`、`InertiaHyp`、`ExhaustionHyp`、`PullbackHyp` 四项前件后剩下的部分（在形参改名 `divNow` 为 `q` 意义下 alpha 等价）。

### 2. `B17Audit.two_refute_b0`

陈述：`¬ B0 consolNoBudget signalC ∧ ¬ B0 trendNoBudget signalT`。

独立重算：
- 盘整模型 `consolNoBudget := marketC 6 strongLinearInwardC 1`：前缀 `prefixOf consolNoBudget.price 9 = [5,2,4,1,7,2,5,3,8] = obsC`；主干函数直接算得 `ConsolDivEntry = true`、`DivOnline = true`；最近枢 `newZC` 核为 `[3,5] = anchorC`；尾价在 `t > 8` 交替为 `6, 7`（恒大于上沿 `5`），不越沿；活性（`6 < 7`，步数界 13）、惯性（实算前 30 步最大二阶差为 11，全轨道上界 14）、一致正回复（参数 1，实测外向内强度至少 12）、线性回复（`κ = 1, slack = 0`）均成立；残余 `[8..13]` 为 `[16, 12, 15, 12, 15, 12]`。
- 趋势模型 `trendNoBudget`：前缀 `prefixOf trendNoBudget.price 9 = [1,4,2,3,8,5,7,6,10] = obsT`；主干函数直接算得 `TrendDiv = true`、`DivOnline = true`；两中枢核 `[2,3]` 与 `[6,7]`，最近枢 `newZT` 核为 `[6,7] = anchorT`；尾价在 `t > 8` 交替为 `8, 9`（恒大于上沿 `7`），不越沿；活性（`8 < 9`，步数界 13）、惯性（实算前 30 步最大二阶差为 8，全轨道上界 18）、一致正回复、线性回复均成立；残余 `[8..13]` 为 `[16, 12, 15, 12, 15, 12]`。

引用精确度注记：`B17Audit.two_refute_b0` 本身的陈述只断言 `¬ B0 consolNoBudget signalC ∧ ¬ B0 trendNoBudget signalT`，未在其类型里合取 `L`、`I`、`P`、`Lin` 与 `ConsolDivEntry`/`TrendDiv`；后几项在草案 `countermodel_consol_refutes_all_bridges`、`countermodel_trend_refutes_all_bridges`、`consol_event_online`、`trend_event_data` 及 `Supplement.lean` 末尾 `example` 中证得。

### 3. `B17Audit.active_agreement`

陈述：`Event yes signalC ∧ L yes ∧ I yes ∧ P yes ∧ E yes ∧ B1 yes signalC ∧ B2 yes signalC ∧ B3 yes signalC ∧ B0 yes signalC`，其中 `yes := marketC 1 inwardC 1`。

核实 `signalC` 与背驰判据：
- `signalC` 定义于 `BridgeEvidence.lean:277-278`：`fun h d side => d.steps = (readerC 0 h).val.steps ∧ DivOnline baseRule analyseC 0 3 h side specC .strict = true`。
- `DivOnline` 是主干 `Chan/Defs/Dynamics/Divergence.lean:296` 定义的在线背驰函数（`TrendDiv || ConsolDiv`）。独立内核求值确认在 `prefixOf yes.price 9` 上 `ConsolDivEntry = true` 且 `DivOnline = true`，且最近枢为 `newZC`（核 `[3,5] = yes.anchor`）。
- 独立重算 `yes`：尾价在 `t > 8` 交替为 `1, 7`，`t = 9` 时 `yes.price 9 = 1 ≤ 5 = yes.anchor.hi`，确已越沿（`1 < 3`，跳过闭核 `[3,5]`）；残余 `[8..13]` 为 `[1, 0, 0, 0, 0, 0]`，有限总和为 `1 ≤ thrustBudget = 1`；活性（`1 < 7`）、惯性（实算最大二阶差 13 ≤ 14）、一致正回复（`inwardC` 在核外给 ±12）均真。

### 4. `finite_without_crossing`、`crossed_without_budget`、`b2_p`、`b3_lip`、`b2_p_without_event`、`b3_p_without_crossing` 与 F6 核对

独立重算结果：
- `B17Audit.finite_without_crossing`：模型 `consolNoPull := marketC 6 wrongC 1`（`wrongC 6 = 2`，破坏 `PullbackHyp`）。前缀同 `obsC`，背驰与配准真；残余 `[8..13] = [1, 0, 0, 0, 0, 0]`，满足预算 `1` 的 `ExhaustionHyp`（`E` 真），故 `B1, B2, B3` 全真；尾价 `6, 7` 恒大于 `5`，故 `¬ B0`。
- `B17Audit.crossed_without_budget`：模型 `passed := marketC 1 asym 1`（`asym x = if x < 3 then 3 - x + 1 else if 5 < x then -(x - 5) - 12 else 0`）。前缀同 `obsC`，`Event`、`L`、`I`、`P`、`Lin` 均真；`t = 9` 价 `1 ≤ 5` 故 `B0` 真；残余 `[8..13] = [10, 2, 9, 2, 9, 2]`（`t ≥ 9` 起 `2, 9` 周期交替，每项至少 `2`），故对任意 `b : Rat` 均违反 `ExhaustionHyp passed.residual .up 8 b`，进而 `¬ B3 passed signalC`（由 `B1 → B2 → B3` 亦得 `¬ B2` 与 `¬ B1`）。须注意：该轨道在 `t = 9` 越沿后持续在 `1` 与 `7` 之间无穷振荡，使全时域 `∀ length` 的残余和发散。
- `B17Audit.b2_p`：`∀ s q, B2 s q → P s → B0 s q`（直接包装草案 `crossing_of_B2`）。
- `B17Audit.b3_lip`：`∀ s q, B3 s q → L s → I s → P s → B0 s q`（直接包装草案 `crossing_of_B3`）。
- `B17Audit.b2_p_without_event`：`B2 consolNoBudget (fun _ _ _ => False) ∧ P consolNoBudget ∧ ¬ ChanExplore.B17.Cross consolNoBudget`。说明 `B2` 加 `P` 推出条件命题 `B0`，不推出无背驰事件时的实际越沿。
- `B17Audit.b3_p_without_crossing`：`lowCap := { consolNoBudget with accelerationCap := 0 }`，实算 `t = 0` 处二阶差绝对值 `|(4 - 2) - (2 - 5)| = 5 > 0`，使 `¬ I lowCap`，从而 `B3 lowCap signalC` 空真；而 `Event`、`L`、`P`、`Lin` 均真且 `¬ B0 lowCap signalC`。说明仅有 `P`（即使加上 `L` 与 `Lin`）不足以由 `B3` 推出 `B0`。

与 F6 三句核对：
1. 「一般输入上互不可比」：为真。正向反例由 `B17Audit.finite_without_crossing`（`B1, B2, B3` 全真而 `¬ B0`）支撑；反向反例由 `B17Audit.crossed_without_budget`（`B0` 真而 `¬ B3`，配合 `B1 → B2 → B3` 得 `¬ B2` 与 `¬ B1`）支撑。
2. 「一致正回复成立时 B1、B2 各自推出 B0」：命题为真，但引用不完整。`B2 ∧ P → B0` 直接由 `B17Audit.b2_p` 支撑；`B1 ∧ P → B0` 在 `B17Audit` 中**没有**单独定理，而是经 `ChanResearch.B17Bridge.B1_implies_B2` 接 `B17Audit.b2_p` 得出（或直接由 `ChanResearch.B17Bridge.crossing_of_B1` 展开 `B0` 得出）。另外，F6 括号中未提及 B3 在仅有一致正回复时推不出 B0（`B17Audit.b3_p_without_crossing`），需 `L ∧ I ∧ P` 才推出 B0（`B17Audit.b3_lip`）。
3. 「反向不成立」：为真，由 `B17Audit.crossed_without_budget` 支撑（在该模型上 `P`、`L`、`I`、`Lin`、`B0` 均真而 `¬ B3`，因而 `¬ B2` 且 `¬ B1`）。

### 5. `B17Audit.free_pair_fails` 与 `B17Audit.strengthened_pair_closes`

所证主干命题（均定义于 `Chan/Audit/Literal/DynamicsAndAudit.lean`）：
- `B17Audit.free_pair_fails` 证的是 `Chan.Audit.Literal.b31_localPairwiseArgumentUnforced`：
  `∃ p : B31PairwiseLeaveCase, p.downPulledBack = true ∧ p.upLeaveForce < p.downLeaveForce ∧ p.upPulledBack = false`（见证 `⟨5, 4, true, false⟩`，零公理）。
- `B17Audit.strengthened_pair_closes` 证的是 `Chan.Audit.Literal.m19bD0_strengthenedPullbackClosure`：
  `∀ (m : M19bD0StrengthenedPullbackModel) (t1 t2 : Nat) (fb fc : Int), m.pulledBack t1 .down fb → fc < fb → m.pulledBack t2 .up fc`（零公理），其中 `M19bD0StrengthenedPullbackModel` 装有全局力度单调性 `monotone`、全局方向对称性 `symmetric`、全局时间平移不变性 `timeInvariant` 三项。

与 F8 转述核对：相符。主干两命题确为 B-31 审计对象，分别刻画无约束自由赋值反例与装入三条全局公设后的封闭推导（具体均写作前段向下离开 `b` 被拉回、后段向上离开 `c` 严格更弱 `fc < fb` 的单向形式），且抽象谓词 `pulledBack : Nat → LeaveDir → Int → Prop` 未与价格路径 `InfPath Rat` 上的核沿不等式建立联系。

## K3 结论草稿逐句核对

结论草稿总体核对结论：`VERDICT: BLOCK`（核心结论与落地架构有证据支撑且 K4 试编全绿，但裁定 5 括号内将 B1、B2、B3 无限定称为「给 B0 提供充分条件的三种更强假设」与 `B17Audit.finite_without_crossing` 直接矛盾，属不为真；另有多条事实与裁定须补齐限定条件、量词或引证出处；按下方替换文字逐条修改后可放行）。

### 逐条核对结果表

| 条目 | 判定 | 核对要点 |
|:--|:--|:--|
| F1 | 为真 | 三条越沿定理与 `#2478` 的 `exhaustion_necessary`、`pullback_necessary` 均核实相符；首句「越沿只需两项」在现行六前件语境下指两项已足够，尾句已明确其为充分条件而非必要条件。 |
| F2 | 为真 | `divReturnsToCenter_of_exhaustion_pullback` 对任意 `s : DynamicsInputs` 与任意 `divNow` 成立，证明确未使用活性、惯性、`divNow` 与最近枢配准四项前件。 |
| F3 | 须加限定 | `B0` 确为现行 `DivReturnsToCenterStmt` 删去四项动力学前件后的剩余部分（仅形参名 `divNow` 改为 `q`），但首句「原文字面的断言写成 B0」过满：`B0` 已按本包接口操作化（离散时刻、抽象谓词参数 `q`、显式最近枢配准、未约束 `onset` 处于核外、含等号单侧核沿不等式）。 |
| F4 | 须加限定 | 两个反模型上的全部事实均成立，但括号仅引 `B17Audit.two_refute_b0` 不完整：该定理陈述仅证 `¬ B0 consolNoBudget signalC ∧ ¬ B0 trendNoBudget signalT`，活性、惯性、一致正回复、线性回复与主干 `ConsolDivEntry`/`DivOnline`/`TrendDiv` 布尔值来自草案 `countermodel_*_refutes_all_bridges`、`consol_event_online`、`trend_event_data` 及 `Supplement.lean` 末尾 `example`。 |
| F5 | 为真 | `B17Audit.active_agreement` 给出 `Event yes signalC`（主干 `DivOnline` 与 `ConsolDivEntry` 均为 `true`）及 `L, I, P, E, B1, B2, B3, B0` 同真且 `t = 9` 价 `1 ≤ 5` 越沿的见证。 |
| F6 | 须加限定 | 三桥不可由定义推出、严格单向链及与 B0 一般输入互不可比均真；但 `B1 ∧ P → B0` 在 `B17Audit` 中无单独定理，需由草案 `B1_implies_B2` 接 `B17Audit.b2_p`（或草案 `crossing_of_B1`）得出；另应补明仅有一致正回复时 B3 推不出 B0（`B17Audit.b3_p_without_crossing`），B3 需 `L ∧ I ∧ P` 才推 B0（`B17Audit.b3_lip`），并标明反向不成立出处 `B17Audit.crossed_without_budget`。 |
| F7 | 须加限定 | `098:16`、`029:16`、`033:26`、`033:34` 概括未超出原文；`033:24` 前半段先作结构视角简化，后半段才作星球与买卖合力类比，仅称「是类比」略简；末句宜明确「没有给出从背驰到回拉的形式证明（`033:26` 仅有单对比较的文字说理）」。 |
| F8 | 为真 | `B17Audit.free_pair_fails` 与 `B17Audit.strengthened_pair_closes` 分别零公理证明主干 `b31_localPairwiseArgumentUnforced` 与 `m19bD0_strengthenedPullbackClosure`（二者均具体写前段向下离开被拉回、后段向上离开更弱 `fc < fb` 的单向形式），且抽象 `pulledBack` 未接价格路径核沿事件。 |
| 裁定 1 | 须加限定 | 核心判断由 F4、F5、F7 支撑，宜明确限定「在本包现行定义与接口（不预支推力衰竭）下，将『背驰回拉中枢』操作化为 B0 时是一条经验假设，不是定理」。 |
| 裁定 2 | 须加限定 | 量词应补全为「对任意 `s` 与任意 `divNow` 都可证」（原句略去 `s`）；且「它实际说的是『推力衰竭加一致正回复推出越沿』」不严谨，它字面陈述是六项前件合取推出越沿，只是其余四项未参与推导，故逻辑上已被 F1 两前件定理蕴含，成为永真弱推论而非待检假设。 |
| 裁定 3 | 为真 | 属于清晰的建模取舍声明，所依事实（两前件越沿定理不含背驰，单落该定理将使原文断言无 Lean 声明对应物）成立。 |
| 裁定 4 | 须加限定 | 选 B0 不选 B1 至 B3 的取舍由 F6、F7 支持，但三处表述须收紧：（1）一般输入上 B1 至 B3 与 B0 互不可比，不能笼统称「多断言了」；仅在各自能推出 B0 的环境前件下（B1/B2 附 `P`，B3 附 `L ∧ I ∧ P`）它们才强于 B0 且附加推力预算承诺（且 B1 承诺预设预算 `s.thrustBudget`，非仅存在预算）；（2）`crossed_without_budget` 确切证的是在主干全时域 `ExhaustionHyp`（对任意有限长度求和统一有界）口径下，满足 `Event, L, I, P, Lin` 且已满足 B0 越沿（`t = 9` 价 `1 ≤ 5`）的轨道可因越沿后持续振荡而对任意有理数预算违反 `ExhaustionHyp`，因此存在有限预算不是 B0（即使叠加 `L, I, P, Lin`）的逻辑推论，不宜笼统写成「回拉可以在没有任何有限预算时发生」；（3）「B0 只把原文说的那句话摆出来」过满，应写为按本包既有接口操作化 `098:16` 而不额外附加推力预算机制；充分条件定理宜对齐落地陈述为推出 `DivReturnsToCenterHyp s q`（对任意 `q`）。 |
| 裁定 5 | 不为真 | 括号内「给 B0 提供充分条件的三种更强假设」与 `B17Audit.finite_without_crossing` 直接矛盾：在一般输入上 B1、B2、B3 均真时 B0 可为假，三者既不是 B0 的无条件充分条件，也不是比 B0 更强的假设；须在附加环境前件（B1、B2 附 `PullbackHyp`；B3 附 `LivenessHyp ∧ InertiaHyp ∧ PullbackHyp`）后才各自推出 B0。 |
| 裁定 6 | 为真 | 由 F8 支撑，未接通登记与范围边界清晰。 |
| 裁定 7 | 为真 | 由 F7 支撑，`029:16` 趋势三分支确非越沿定理结论。 |
| 落地 1 | 须加限定 | K4 实测确认语句锁删 1 键增 1 键、四文件均合 `decl` 规则且无 Lean 下游；但「全仓对旧名的引用只有该定义、锁、两份台账」应限定为「在基线 `6b25a7e9c4` 排除已归档旧目录 `formal/` 后的全仓范围内」。 |
| 落地 2 | 为真 | K4 实测确认 `Chan/Proofs/DynamicsCrossing.lean` 与 `ChanTest/` 新见证模块均归属 `proof` 角色，无需修改 `lakefile.toml`、`Chan.lean` 或 `ChanTest/Probe.lean`，零告警编过并通过全部静态与环境门禁。 |
| 落地 3 | 为真 | 删去 `DivReturnsToCenterStmt` 后主干不再保留以其为结论的定理，出处留于 `#2478` 与 `#2484` 研究镜像并由台账照实记载。 |
| 更正 1 | 为真 | 草案自报 35 条（`BridgeEvidence.lean` 30 条），实为 37 条（漏计 `mem_observedC`、`mem_observedT`）。 |
| 更正 2 | 为真 | B1 至 B3 存在严格单向蕴含 `B1 → B2 → B3`，并不相互独立。 |
| 更正 3 | 为真 | 双向分离定理仅覆盖活性、惯性、一致正回复、线性回复（具体参数 `κ = 1, slack = 0`）四项，其余为接口层面观察。 |
| 更正 4 | 须加限定 | 末句「原文明说的只有上下相同的回拉作用」应限定为「在三条全局公设中，原文明说过的对应项只有该中枢对上下离开有相同的回拉作用（且非全局公理）」，避免被误读为 `033:26` 未提及强弱比较等其他前提。 |
| 更正 5 | 为真 | 旧命题可证而新假设存在反模型，新假设不由旧命题推出，不是等价拆分。 |

### 全部替换文字（改前与改后）

**1. F3（须加限定）**

改前：
原文字面的断言写成 B0：
（代码块同原文）
它就是现行命题去掉四项动力学前件（活性、惯性、推力衰竭、一致正回复）后剩下的部分。其中把「回拉」写成「越过或触及离开侧核沿」沿用 #2322 U-3、U-7 的口径；`098:16` 本身没有区分越沿与落入中枢。

改后：
把 `098:16` 的断言按本包既有接口操作化为 B0：
（代码块同原文）
它是现行 `DivReturnsToCenterStmt` 去掉四项动力学前件（活性、惯性、推力衰竭、一致正回复）后剩下的部分（仅形参名 `divNow` 改写为 `q`）。该操作化引入了离散时刻、抽象背驰谓词参数 `q`、显式最近枢配准与带等号的单侧核沿不等式（且未要求 `onset` 时价格在核外）；其中把「回拉」写成「越过或触及离开侧核沿」沿用 #2322 U-3、U-7 的口径，`098:16` 本身没有区分越沿与落入中枢。

**2. F4（须加限定）**

改前：
B0 不能由主干定义推出。盘整背驰与两中枢趋势背驰两个反模型里，主干的背驰判据在所给前缀上为真，最近枢配准、活性、惯性、一致正回复、线性回复都成立，价格却永不越沿（独审 `B17Audit.two_refute_b0`）。这两个模型的读层器与分析器是为给定前缀构造的，结论是「主干接口上没有这条普遍蕴含」，不是行情上的失败率。

改后：
B0 不能由主干定义推出。在盘整背驰（`consolNoBudget`）与两中枢趋势背驰（`trendNoBudget`）两个反模型上，主干背驰判据（`ConsolDivEntry`/`DivOnline` 与 `TrendDiv`/`DivOnline`）在所给前缀上算得为真，最近枢配准、活性、惯性、一致正回复、线性回复（`κ = 1, slack = 0`）均成立，而价格永不越沿，从而 `B0` 为假（草案 `countermodel_consol_refutes_all_bridges`、`countermodel_trend_refutes_all_bridges`、`consol_event_online`、`trend_event_data`，独审 `B17Audit.two_refute_b0` 与 `Supplement.lean` 内核重算）。这两个模型的读层器与分析器是为给定前缀构造的，结论是「主干接口上没有这条普遍蕴含」，不是行情上的失败率。

**3. F6（须加限定）**

改前：
经过推力预算的三个桥（B1 固定预算、B2 存在有限预算、B3 再带活性惯性回复前件）也都不能由主干定义推出（同两个反模型），彼此有严格的单向蕴含 `ExhaustionHyp → B1 → B2 → B3`。它们与 B0 的关系：一般输入上互不可比（`B17Audit.finite_without_crossing`：三桥都真而不越沿；`B17Audit.crossed_without_budget`：已越沿而任何有限预算都不成立）；一致正回复成立时 B1、B2 各自推出 B0（`B17Audit.b2_p`），反向不成立。

改后：
经过推力预算的三个桥（B1 固定预算、B2 存在有限预算、B3 再带活性惯性回复前件）也都不能由主干定义推出（同两个反模型），彼此有严格的单向蕴含 `ExhaustionHyp → B1 → B2 → B3`。它们与 B0 的关系：一般输入上互不可比（`B17Audit.finite_without_crossing`：三桥与事件均真而 `¬ B0`；`B17Audit.crossed_without_budget`：事件、`L`、`I`、`P`、`Lin` 与 `B0` 均真而对任意有限预算均违反 `ExhaustionHyp`，且 `¬ B3`）；一致正回复成立时，B2 直接推出 B0（`B17Audit.b2_p`），B1 经 `B1_implies_B2` 接 `B17Audit.b2_p`（或直接由草案 `crossing_of_B1`）推出 B0；仅有一致正回复时 B3 推不出 B0（`B17Audit.b3_p_without_crossing`），需活性、惯性与一致正回复同立才推出 B0（`B17Audit.b3_lip`）；以上反向均不成立（`B17Audit.crossed_without_budget`）。

**4. F7（须加限定）**

改前：
原文（五处均四步核对通过）。`098:16` 直接断言背驰后「理论只能保证其回拉原来的中枢」，并要求对回拉后的情况分类；`029:16` 直接断言趋势背驰后的三种结局；`033:24` 是类比；`033:26` 对同一中枢的一对离开作比较（明说上下有相同的回拉作用）；`033:34` 兼有类比、点位判断与案例断语。五处都没有出现「未来残余推力的有限预算」这个量，也没有给出从背驰到回拉的证明。

改后：
原文（五处均四步核对通过）。`098:16` 直接断言背驰后「理论只能保证其回拉原来的中枢」，并要求对回拉后的情况分类；`029:16` 直接断言趋势背驰后的三种结局；`033:24` 先作中枢与连接段的结构视角简化，再以星球引力与买卖合力作类比；`033:26` 对同一中枢的一对离开作比较（明说上下有相同的回拉作用）；`033:34` 兼有抛球类比、具体点位判断与案例断语。五处都没有出现「未来残余推力的有限预算」这个量，也没有给出从背驰到回拉的形式证明（`033:26` 仅有基于单对比较的文字说理）。

**5. 裁定 1（须加限定）**

改前：
1. 「背驰回拉中枢」在本包里是一条经验假设，不是定理。依据 F4、F5、F7。

改后：
1. 在本包现行定义与接口（不预支推力衰竭）下，将「背驰回拉中枢」操作化为 B0 时，它是一条经验假设，不是定理。依据 F4、F5、F7。

**6. 裁定 2（须加限定）**

改前：
2. 现行 `DivReturnsToCenterStmt` 不再充当 B-17 的命题，删去。依据 F2：它对任意 `divNow` 都可证，背驰在其中不起逻辑作用；留在 `Chan/Hypotheses/` 会让人以为「背驰回中枢」已被形式化为一条待检假设，而它实际说的是「推力衰竭加一致正回复推出越沿」，这件事由 F1 的定理更强地表达（前件更少、结论相同）。票面的写法丙（原形不动）因此不取。

改后：
2. 现行 `DivReturnsToCenterStmt` 不再充当 B-17 的命题，删去。依据 F2：它对任意 `s : DynamicsInputs` 与任意合法类型的 `divNow` 都可证，背驰与最近枢配准在其中不起逻辑作用；留在 `Chan/Hypotheses/` 会让人误以为「背驰回中枢」已被形式化为一条待检假设，而它在逻辑上仅凭六项前件中的推力衰竭与一致正回复即已成立，是被 F1 两前件定理（前件更少、结论相同）所蕴含的永真弱推论。票面的写法丙（原形不动）因此不取。

**7. 裁定 4（须加限定）**

改前：
4. B-17 的命题取 B0 的形状，作为 `Chan/Hypotheses/` 里的显式经验假设；两前件越沿定理落 `Chan/Proofs/`，并给出「存在预算的推力衰竭加一致正回复推出 B0 的结论」这条充分条件定理。取 B0 而不取 B1 至 B3 的理由是 F6、F7：预算是本包引入的机制量，原文没有；B1 至 B3 在各自前件成立时都多断言了「存在有限推力预算」，而回拉可以在没有任何有限预算时发生（`crossed_without_budget`），所以这一项不是原文那句话的推论。B0 只把原文说的那句话摆出来。

改后：
4. B-17 的命题取 B0 的形状，作为 `Chan/Hypotheses/` 里的显式经验假设；两前件越沿定理落 `Chan/Proofs/`，并给出充分条件定理：存在预算的 `ExhaustionHyp` 加 `PullbackHyp` 对任意 `q` 推出 `DivReturnsToCenterHyp s q`（实际推出其越沿后件，不使用 `q` 与配准前件）。取 B0 而不取 B1 至 B3 的理由是 F6、F7：推力预算是本包引入的机制量，所核原文没有出现；B1 在事件成立时断言预设预算下的推力衰竭，B2 与 B3 在各自前件成立时断言存在满足全时域 `ExhaustionHyp` 的有限推力预算，而在 `crossed_without_budget` 中，`Event`、`L`、`I`、`P`、`Lin` 与 `B0`（在 `t = 9` 越沿）均成立，却因越沿后持续振荡使全时域残余和发散、对任意有理数预算均违反 `ExhaustionHyp` 且否定 B1 至 B3。因此，存在有限推力预算不是 B0（即使叠加 `L`、`I`、`P`、`Lin`）的逻辑推论。B0 按本包既有接口操作化 `098:16`，不再额外引入推力预算机制承诺。

**8. 裁定 5（不为真）**

改前：
5. B1、B2、B3 登记为机制型备选（给 B0 提供充分条件的三种更强假设），定义、蕴含链与分离见证留在 #2484 的研究与独审目录，不入主干受锁声明。

改后：
5. B1、B2、B3 登记为机制型备选（在一般输入上与 B0 互不可比；在附加一致正回复，或对 B3 再附加活性与惯性后，各自严格强于 B0 并作为其充分条件的三种假设），定义、蕴含链与分离见证留在 #2484 的研究与独审目录，不入主干受锁声明。

**9. 落地 1（须加限定）**

改前：
- `decl` PR：`Chan/Hypotheses/Dynamics.lean` 删 `DivReturnsToCenterStmt`，增 B0（拟名 `DivReturnsToCenterHyp`）；语句锁删 1 键增 1 键；两份台账 B-17 同步改写。全仓对旧名的引用只有该定义、锁、两份台账，没有 Lean 下游。

改后：
- `decl` PR：`Chan/Hypotheses/Dynamics.lean` 删 `DivReturnsToCenterStmt`，增 B0（拟名 `DivReturnsToCenterHyp`）；语句锁删 1 键增 1 键；两份台账 B-17 同步改写。在基线 `6b25a7e9c4` 排除已归档旧目录 `formal/` 后的全仓范围内，对旧名的引用只有该定义、锁与两份台账，没有 Lean 下游。

**10. 更正 4（须加限定）**

改前：
- `033:26` 的「三项隐含公设」是本包给出的一组充分条件，不是原文说的；原文明说的只有上下相同的回拉作用。

改后：
- `033:26` 的「三项隐含公设」是本包给出的一组充分条件，不是原文说的；在三条全局公设中，原文明说过的对应项只有该中枢对上下离开有相同的回拉作用（且针对该中枢而非全局公理）。

## K4 落地可行性试编报告

### 1. 试编与门禁结果

在基线 `6b25a7e9c46ca791c81db1362922497113f2aaf3` 的私有副本上，以与主干 `lakefile.toml` 一致的严格参数（`--threads=2 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.unusedVariables=true`）实测：
- 修改 `Chan/Hypotheses/Dynamics.lean`（删 `DivReturnsToCenterStmt`，增 `DivReturnsToCenterHyp`）：零错误、零告警编译通过。
- 新增 `Chan/Proofs/DynamicsCrossing.lean`（含 4 条越沿定理与 1 条充分条件定理，不导入 `ChanExplore` 或研究命名空间）：零错误、零告警编译通过。
- 新增 `ChanTest/DynamicsCrossingWitnesses.lean`（含 B0 的两个反模型、非空真见证、「已越沿而无有限预算」见证，不导入 `ChanExplore` 或研究命名空间）：零错误、零告警编译通过。
- 传递公理核验：`Chan.Proofs.DynamicsCrossing` 的 5 条定理与 `ChanTest.DynamicsCrossingWitnesses` 的 4 条公开定理（及全部私有定理，经 `fm_audit env` 复验）均仅依赖 `[propext, Classical.choice, Quot.sound]`，非白名单公理数为 0。
- 主干 `Auditor` 实跑结果（以基线 `formal_math/verification/auditor` 编译 `fm_audit`）：
  - `fm_audit headers`（3 个模块）：`["result","headers","green",3]`
  - `fm_audit shape-plan`（全包 79 个模块）：`["result","shape-plan","green",79]`
  - `fm_audit shape`（3 个目标模块逐一以经 SHA-256 核验的外部库闭包实跑）：
    - `Chan.Hypotheses.Dynamics`：`["result","shape","green",1]`（21 条命令）
    - `Chan.Proofs.DynamicsCrossing`：`["result","shape","green",1]`（11 条命令）
    - `ChanTest.DynamicsCrossingWitnesses`：`["result","shape","green",1]`（62 条命令）
  - `fm_audit env`（`ChanTest.Probe` + 3 个目标模块，含 Gate 3 与 Gate 6a）：`["result","env","green",4]`（输出 122 条锁条目）
- 基线 `formal_math/verification/precheck/precheck.py` 实调 `allowed`、`TRUSTED_SURFACE` 与 `shape_entry`：
  - `decl` 角色 4 个文件全部 `allowed=True`、`trusted_surface=False`、`shape_entry_issues=0`。
  - `proof` 角色 2 个文件全部 `allowed=True`、`trusted_surface=False`、`shape_entry_issues=0`。
  - 无需修改 `formal_math/lakefile.toml`（`Chan.*` 与 `ChanTest.+` 自动匹配新文件）、`formal_math/Chan.lean` 或 `formal_math/ChanTest/Probe.lean`。
  - 注：macOS 局部运行未执行 Linux `/usr/bin/prlimit` 沙箱全流程，完整七步门禁由后续 PR 的 Linux CI 执行。

### 2. 主干 `Auditor.EnvGates` 实算语句锁差分

先验证基线 `Chan.Hypotheses.Dynamics` 导出的 122 个键与主干 `statement-lock.json`（总计 3560 键，其中 `Chan.Hypotheses.*` 122 键）100% 一致；改动后实算差分如下：
- 删除（1 键）：
  - `Chan.Hypotheses.DivReturnsToCenterStmt`：`2d03d46fa0a6412902f5eea0493d2fa32c2eadec2cff0d06f660ec2c13fe1964`
- 修改（0 键）：无
- 新增（1 键）：
  - `Chan.Hypotheses.DivReturnsToCenterHyp`：`be0f80cfd2522f850737e0b8ac51ed546c3fd44597c756aed8642423cc15d64f`
- 键数变化：`Chan.Hypotheses.*` 保持 122 键，完整 `statement-lock.json` 保持 3560 键。
- 形参名不变性验证：将 `DivReturnsToCenterHyp` 第二个形参名由 `divNow` 改为 `q` 后重算，`FM-lock-v3` 摘要完全相同（`be0f80cfd2522f850737e0b8ac51ed546c3fd44597c756aed8642423cc15d64f`），因 `EnvGates.exprCode` 采用 de Bruijn 编号且不序列化绑定名。

### 3. `ChanTest` 新模块定义计数与预检拦截检查

`ChanTest/DynamicsCrossingWitnesses.lean` 仅搬运四个见证所需最小模型构造，共新增：
- 41 个非定理定义（36 个 `def` + 5 个 `abbrev`）：
  - 公共层（7 个）：`DivPred`、`baseRule`、`mkEdge`、`mkEndpoints`、`rawSeg`、`observedFrom`、`plainDecomp`
  - 盘整模型族（20 个）：`obsC`、`bookC`、`oldZC`、`newZC`、`anchorC`、`firstBlockC`、`stageC`、`readerC`、`frameC`、`analyseC`、`specC`、`signalC`、`priceC`、`strongLinearInwardC`、`inwardC`、`asymInwardC`、`marketC`、`consolNoBudget`、`consolActiveAgreement`、`consolCrossedNoBudget`
  - 趋势模型（14 个）：`obsT`、`bookT`、`oldZT`、`newZT`、`anchorT`、`stageT`、`readerT`、`frameT`、`analyseT`、`specT`、`signalT`、`priceT`、`strongLinearInwardT`、`trendNoBudget`
- 11 条定理（4 条公开见证定理：`wit_consol_refutes_divReturnsToCenterHyp`、`wit_trend_refutes_divReturnsToCenterHyp`、`wit_active_agreement`、`wit_crossed_without_budget`；7 条 `private theorem` 辅助引理）。
- 拦截检查：经 `precheck.py` 路径/形状规则与 `fm_audit headers` / `shape-plan` / `shape` / `env` 实测，没有任何一项被拦下。

### 4. 两张 PR 各自的文件清单

- `decl` PR（4 个文件，全部位于 `ROLES["decl"]`，不触碰受信面）：
  1. `formal_math/Chan/Hypotheses/Dynamics.lean`（删 `DivReturnsToCenterStmt`，增 `DivReturnsToCenterHyp`）
  2. `formal_math/statement-lock.json`（删 `Chan.Hypotheses.DivReturnsToCenterStmt`，增 `Chan.Hypotheses.DivReturnsToCenterHyp`）
  3. `formal_math/HISTORY.md`（同步改写 B-17 条目）
  4. `formal_math/formalization.yaml`（同步改写 B-17 条目）
- `proof` PR（2 个文件，全部位于 `ROLES["proof"]`，不触碰受信面，不改 `lakefile.toml` 或 `Chan.lean`）：
  1. `formal_math/Chan/Proofs/DynamicsCrossing.lean`（越沿定理与充分条件定理）
  2. `formal_math/ChanTest/DynamicsCrossingWitnesses.lean`（四个见证模块）

### 5. 试编通过的核心声明原文

`Chan/Hypotheses/Dynamics.lean` 中的 `DivReturnsToCenterHyp`（含文档串）：
```lean
/-- B-17 的显式经验假设。在离开时刻读取同一前缀及其最近中枢，当给定背驰判据与最近枢配准成立时，
后续存在严格更晚的时刻越过或触及离开侧核沿（按 #2322 U-3/U-7 口径，不要求样本落入闭核）。
[098:16] 「一个背驰后，无论是盘整背驰还是真正的背驰，理论只能保证其回拉原来的中枢，这是正确的思维方式，那么，回拉之后如何，这涉及预测。正确的思维是，把回拉后出现的情况进行完全的分类，根据每种分类对应的后果，决定你自己的对策。」 -/
def DivReturnsToCenterHyp (s : DynamicsInputs)
    (divNow : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop) : Prop :=
  let h := prefixOf s.price (s.onset + 1)
  let d := (s.readStage s.depth h).val
  divNow h d s.side →
    (∃ z, d.recent 0 d.steps.length = some z ∧ z.core = s.anchor) →
    ∃ t, s.onset < t ∧
      match s.side with
      | .up => s.price t ≤ s.anchor.hi
      | .down => s.anchor.lo ≤ s.price t
```

`Chan/Proofs/DynamicsCrossing.lean` 中的充分条件定理完整陈述：
```lean
/-- B-17 充分条件定理：若存在某个有限推力预算使 `ExhaustionHyp` 成立且一致正回复 `PullbackHyp` 成立，
则对任意背驰判据 `q`，`DivReturnsToCenterHyp s q` 均成立。 -/
theorem divReturnsToCenterHyp_of_exists_exhaustion_pullback (s : DynamicsInputs)
    (q : Chan.Defs.Path.History Rat → Decomposition Rat → Dir → Prop)
    (he : ∃ budget : Rat, ExhaustionHyp s.residual s.side s.onset budget)
    (hp : PullbackHyp s.anchor s.restore s.minRestoringForce) :
    DivReturnsToCenterHyp s q
```
