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
