Refs #2560

本 PR 按独立核验结论（分支 `wip/fm-pre-research-mirror` 提交 `1f1b1fd085786178a8eaabfd9cbef79e1709ad90` 的 `pre-research/fm-pre-2560-audit/AUDIT.md`）与仓外研究稿（同分支提交 `35a2e991b4efd4e6aa33032aa53d1e37ac346b91` 的 `pre-research/fm-pre-2560-pen/`），将票 #2560 的七项一般性质证明与配套内核见证整理入库至 `formal_math/Chan/Proofs/` 与 `formal_math/ChanTest/`（角色 `proof`）。

## 一、七项结论与全限定定理名

1. **第 1 项（预算充分 `R-5`）**：对任意线性序价格类型、笔规则、合并 K 线列与破平策略，设扫描到的局部分型数为 n。从解析器实际折栈得到的锚链出发，成功修补至多 2n² 次；以 2n²+1 为燃料返回的链，再从链首调用 `Chan.Defs.Base.penPivots.penRepair` 必得 `none`，因而满足 `Chan.Defs.Base.penChoicesSaturated`。无额外输入前提。
   - `Chan.Proofs.PenInvariantsBudget.r5_penPivots_budget_sufficient`
   - `Chan.Proofs.PenInvariantsBudget.r5_saturatePivots_reaches_fixpoint`
   - `Chan.Proofs.PenInvariantsBudget.penChoicesSaturated_of_penRepair_none`（单向蕴含，反向不成立）
   - `Chan.Proofs.PenInvariantsBudget.penPivots_choicesSaturated`
2. **第 2 项（`INV-1` 输出合法与分解）**：`Chan.Defs.Base.penPivots` 的输出对任意输入同时满足强化分解谓词 `Chan.Defs.Base.ValidPenDecomp`（`S⁺`）与裁定前旧版分解谓词 `Chan.Proofs.PenInvariantsOldDecomp.ValidPenDecompOld`（旧 `S`）；非空分型集上输出非空且不被候选集中任何合法笔同时从两端严格压过；保序子列、合法相邻边与连接不截断直接复用既有主干定理。
   - `Chan.Proofs.PenSublist.penPivots_sublist`（复用既有主干，不依赖 `R-5`）
   - `Chan.Proofs.PenBridge.penPivots_isChain_validPenPair`（复用既有主干，不依赖 `R-5`）
   - `Chan.Proofs.PenBridge.parsePens_length_eq`（复用既有主干，不依赖 `R-5`）
   - `Chan.Proofs.PenInvariantsDecomp.inv1_nonempty_of_scan_nonempty`（不依赖 `R-5`）
   - `Chan.Proofs.PenInvariantsDecomp.inv1_chainUndominated`（不依赖 `R-5`）
   - `Chan.Proofs.PenInvariantsDecomp.inv1_choicesSaturated`（依赖 `R-5`）
   - `Chan.Proofs.PenInvariantsDecomp.inv1_validPenDecomp`（`S⁺`，依赖 `R-5`）
   - `Chan.Proofs.PenInvariantsDecomp.inv1_validPenDecompOld`（旧 `S`，依赖 `R-5`）
   - `Chan.Proofs.PenInvariantsOldDecomp.validPenDecompOld_of_validPenDecomp`（`S⁺` 蕴含旧 `S`）
3. **第 3 项（`INV-2` 序对偶）**：价格类型取 `OrderDual P`、合并 K 线取 `Chan.Proofs.PenInvariantsDual.dualMergedBar`（基于 `Chan.Defs.Path.dualBar` 并交换 `lowAt`/`highAt`）、破平策略 `tie` 保持不变时，`penPivots`、`parsePens`、`penOnlineState`、`ValidPenDecomp` 与 `ValidPenDecompOld` 严格等变或双向等价；`klineNormalize` 翻转初始包含方向后端到端取笔同样严格等变。不依赖 `R-5`。
   - `Chan.Proofs.PenInvariantsDual.inv2_penPivots_dual`
   - `Chan.Proofs.PenInvariantsDual.inv2_parsePens_dual`
   - `Chan.Proofs.PenInvariantsDual.inv2_penOnlineState_dual`
   - `Chan.Proofs.PenInvariantsDual.validPenDecompOld_dual`
   - `Chan.Proofs.PenInvariantsDual.inv2_validPenDecomp_dual`
   - `Chan.Proofs.PenInvariantsDual.klineNormalize_dual`
   - `Chan.Proofs.PenInvariantsDual.inv2_parsePens_klineNormalize_dual`
4. **第 4 项（`INV-P1` 至 `INV-P3` 栈底极性与全局最优极值）**：扫描非空时在线折栈非空且栈底帧首代表与第一个局部分型同性质；单步折栈保持极性不变式，栈底帧首代表仅被同性质严格更优的新分型替换；输出链恒含首极性的全历史最优极值（允许等值）。不依赖 `R-5`。
   - `Chan.Proofs.PenInvariantsPolarity.inv_p1_stack_bottom_kind`
   - `Chan.Proofs.PenInvariantsPolarity.inv_p2_stack_bottom_monotone_replace`
   - `Chan.Proofs.PenInvariantsPolarity.inv_p3_penPivots_has_global_best`
   - `Chan.Proofs.PenInvariantsPolarity.inv_p3_penPivots_has_global_extreme`
5. **第 5 项（`T-U1-2` 条件唯一性）**：保留 `Chan.Defs.Base.IsInclusionFree bars`，在 `r.requireDisjointFractal = false` 且 `scanLocalFractals bars` 相邻两两成笔时，满足旧 `S` 的分解恰为全表，且全表满足 `S⁺`（同时也是 `S⁺` 唯一解及任意破平策略下 `penPivots` 的输出）。
   - `Chan.Proofs.PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule`
   - `Chan.Proofs.PenInvariantsUniqueness.item5_tu12_unique_decomp`
6. **第 6 项（`R-10` 开启不相交开关的条件唯一性）**：在 `r.requireDisjointFractal = true` 时对应命题同样成立，统一由 `tu12_r10_unique_decomp_any_rule` 给出并显式区分旧 `S` 与 `S⁺`。
   - `Chan.Proofs.PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule`
   - `Chan.Proofs.PenInvariantsUniqueness.item6_r10_unique_decomp_disjoint`
7. **第 7 项（状态判据）**：`penOnlineState r bars tie = none`、`penPivots r bars tie = []`、`scanLocalFractals bars = []` 三者两两等价，不依赖 `R-5`。
   - `Chan.Proofs.PenInvariantsState.penPivots_eq_nil_iff_scanLocalFractals_eq_nil`
   - `Chan.Proofs.PenInvariantsState.penOnlineState_eq_none_iff_penPivots_eq_nil`
   - `Chan.Proofs.PenInvariantsState.item7_penOnlineState_none_equiv`

## 二、研究稿全部定理与见证的去向表

### 2.1 研究稿 32 条主定理与见证去向

| 来源文件 | 来源名 | 去向路径 | 去向名（或不入库理由） |
|---|---|---|---|
| `R5_Budget.lean` | `Fm2560.r5_penPivots_budget_sufficient` | `formal_math/Chan/Proofs/PenInvariantsBudget.lean` | `Chan.Proofs.PenInvariantsBudget.r5_penPivots_budget_sufficient` |
| `R5_Budget.lean` | `Fm2560.r5_saturatePivots_reaches_fixpoint` | `formal_math/Chan/Proofs/PenInvariantsBudget.lean` | `Chan.Proofs.PenInvariantsBudget.r5_saturatePivots_reaches_fixpoint` |
| `R5_Budget.lean` | `Fm2560.penPivots_choicesSaturated` | `formal_math/Chan/Proofs/PenInvariantsBudget.lean` | `Chan.Proofs.PenInvariantsBudget.penPivots_choicesSaturated` |
| `INV1_Decomp.lean` | `Fm2560.inv1_sublist` | 不重复入库 | 原为单行包装，直接复用主干 `Chan.Proofs.PenSublist.penPivots_sublist` |
| `INV1_Decomp.lean` | `Fm2560.inv1_isChain_validPenPair` | 不重复入库 | 原为单行包装，直接复用主干 `Chan.Proofs.PenBridge.penPivots_isChain_validPenPair` |
| `INV1_Decomp.lean` | `Fm2560.inv1_nonempty_of_scan_nonempty` | `formal_math/Chan/Proofs/PenInvariantsDecomp.lean` | `Chan.Proofs.PenInvariantsDecomp.inv1_nonempty_of_scan_nonempty` |
| `INV1_Decomp.lean` | `Fm2560.inv1_chainUndominated` | `formal_math/Chan/Proofs/PenInvariantsDecomp.lean` | `Chan.Proofs.PenInvariantsDecomp.inv1_chainUndominated` |
| `INV1_Decomp.lean` | `Fm2560.inv1_choicesSaturated` | `formal_math/Chan/Proofs/PenInvariantsDecomp.lean` | `Chan.Proofs.PenInvariantsDecomp.inv1_choicesSaturated` |
| `INV1_Decomp.lean` | `Fm2560.inv1_validPenDecomp` | `formal_math/Chan/Proofs/PenInvariantsDecomp.lean` | `Chan.Proofs.PenInvariantsDecomp.inv1_validPenDecomp` |
| `INV1_Decomp.lean` | `Fm2560.inv1_validPenDecompOld` | `formal_math/Chan/Proofs/PenInvariantsDecomp.lean` | `Chan.Proofs.PenInvariantsDecomp.inv1_validPenDecompOld` |
| `INV1_Decomp.lean` | `Fm2560.inv1_parsePens_length_eq` | 不重复入库 | 原为单行包装，直接复用主干 `Chan.Proofs.PenBridge.parsePens_length_eq` |
| `INV2_Dual.lean` | `Fm2560.inv2_penPivots_dual` | `formal_math/Chan/Proofs/PenInvariantsDual.lean` | `Chan.Proofs.PenInvariantsDual.inv2_penPivots_dual` |
| `INV2_Dual.lean` | `Fm2560.inv2_parsePens_dual` | `formal_math/Chan/Proofs/PenInvariantsDual.lean` | `Chan.Proofs.PenInvariantsDual.inv2_parsePens_dual` |
| `INV2_Dual.lean` | `Fm2560.inv2_penOnlineState_dual` | `formal_math/Chan/Proofs/PenInvariantsDual.lean` | `Chan.Proofs.PenInvariantsDual.inv2_penOnlineState_dual` |
| `INV2_Dual.lean` | `Fm2560.validPenDecompOld_dual` | `formal_math/Chan/Proofs/PenInvariantsDual.lean` | `Chan.Proofs.PenInvariantsDual.validPenDecompOld_dual` |
| `INV2_Dual.lean` | `Fm2560.inv2_validPenDecomp_dual` | `formal_math/Chan/Proofs/PenInvariantsDual.lean` | `Chan.Proofs.PenInvariantsDual.inv2_validPenDecomp_dual` |
| `INV2_Dual.lean` | `Fm2560.klineNormalize_dual` | `formal_math/Chan/Proofs/PenInvariantsDual.lean` | `Chan.Proofs.PenInvariantsDual.klineNormalize_dual` |
| `INV2_Dual.lean` | `Fm2560.inv2_parsePens_klineNormalize_dual` | `formal_math/Chan/Proofs/PenInvariantsDual.lean` | `Chan.Proofs.PenInvariantsDual.inv2_parsePens_klineNormalize_dual` |
| `INV_P123.lean` | `Fm2560.inv_p1_stack_bottom_kind` | `formal_math/Chan/Proofs/PenInvariantsPolarity.lean` | `Chan.Proofs.PenInvariantsPolarity.inv_p1_stack_bottom_kind` |
| `INV_P123.lean` | `Fm2560.inv_p2_stack_bottom_monotone_replace` | `formal_math/Chan/Proofs/PenInvariantsPolarity.lean` | `Chan.Proofs.PenInvariantsPolarity.inv_p2_stack_bottom_monotone_replace` |
| `INV_P123.lean` | `Fm2560.inv_p3_penPivots_has_global_best` | `formal_math/Chan/Proofs/PenInvariantsPolarity.lean` | `Chan.Proofs.PenInvariantsPolarity.inv_p3_penPivots_has_global_best` |
| `INV_P123.lean` | `Fm2560.inv_p3_penPivots_has_global_extreme` | `formal_math/Chan/Proofs/PenInvariantsPolarity.lean` | `Chan.Proofs.PenInvariantsPolarity.inv_p3_penPivots_has_global_extreme` |
| `TU12_R10_Uniqueness.lean` | `Fm2560.tu12_r10_unique_decomp_any_rule` | `formal_math/Chan/Proofs/PenInvariantsUniqueness.lean` | `Chan.Proofs.PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule` |
| `TU12_R10_Uniqueness.lean` | `Fm2560.item5_tu12_unique_decomp` | `formal_math/Chan/Proofs/PenInvariantsUniqueness.lean` | `Chan.Proofs.PenInvariantsUniqueness.item5_tu12_unique_decomp` |
| `TU12_R10_Uniqueness.lean` | `Fm2560.item6_r10_unique_decomp_disjoint` | `formal_math/Chan/Proofs/PenInvariantsUniqueness.lean` | `Chan.Proofs.PenInvariantsUniqueness.item6_r10_unique_decomp_disjoint` |
| `StateCriterion.lean` | `Fm2560.penPivots_eq_nil_iff_scanLocalFractals_eq_nil` | `formal_math/Chan/Proofs/PenInvariantsState.lean` | `Chan.Proofs.PenInvariantsState.penPivots_eq_nil_iff_scanLocalFractals_eq_nil` |
| `StateCriterion.lean` | `Fm2560.penOnlineState_eq_none_iff_penPivots_eq_nil` | `formal_math/Chan/Proofs/PenInvariantsState.lean` | `Chan.Proofs.PenInvariantsState.penOnlineState_eq_none_iff_penPivots_eq_nil` |
| `StateCriterion.lean` | `Fm2560.item7_penOnlineState_none_equiv` | `formal_math/Chan/Proofs/PenInvariantsState.lean` | `Chan.Proofs.PenInvariantsState.item7_penOnlineState_none_equiv` |
| `R5_StepWitnesses.lean` | `Fm2560Witness.witness_saw7_steps` | `formal_math/ChanTest/PenInvariantsWitnesses.lean` | `ChanTest.PenInvariantsWitnesses.witness_saw7_steps` |
| `R5_StepWitnesses.lean` | `Fm2560Witness.witness_saw13_steps` | `formal_math/ChanTest/PenInvariantsWitnesses.lean` | `ChanTest.PenInvariantsWitnesses.witness_saw13_steps` |
| `R5_StepWitnesses.lean` | `Fm2560Witness.witness_climb14_steps` | `formal_math/ChanTest/PenInvariantsWitnesses.lean` | `ChanTest.PenInvariantsWitnesses.witness_climb14_steps`（按独审核实订正为升秩） |
| `R5_StepWitnesses.lean` | `Fm2560Witness.witness_climb24_steps` | `formal_math/ChanTest/PenInvariantsWitnesses.lean` | `ChanTest.PenInvariantsWitnesses.witness_climb24_steps`（按独审核实订正为升秩） |

### 2.2 研究稿共享辅助、未入库项与独审补齐见证去向

| 来源文件 | 来源名 | 去向路径 | 去向名（或不入库理由） |
|---|---|---|---|
| `PenCommon.lean` | `Fm2560.penPivots_sublist` | 不入库 | 主干已有 `Chan.Proofs.PenSublist.penPivots_sublist`，不再发布第二份子列证明 |
| `PenCommon.lean` | `option_all_eq_true_iff` 等 5 条 `List`/`Option` 小辅助 | `formal_math/Chan/Proofs/PenInvariantsBase.lean` | 降为 `private`，不与 `PenBridge` 私有辅助形成重复导出 |
| `PenCommon.lean` | `EdgeRel`、`MemberInv`、`ClusterInv`、`StackInv`、扫描位置及折栈/修补保持引理（共 14 项） | `formal_math/Chan/Proofs/PenInvariantsBase.lean` | `Chan.Proofs.PenInvariantsBase.*` |
| `INV1_Decomp.lean` | `penChoicesSaturatedOld`、`ValidPenDecompOld`、`penChoicesSaturatedOld_of_new`、`validPenDecompOld_of_validPenDecomp` | `formal_math/Chan/Proofs/PenInvariantsOldDecomp.lean` | `Chan.Proofs.PenInvariantsOldDecomp.*`（拆分出独立基础模块，解耦旧 S 定义与预算证明） |
| `R5_Budget.lean` | `pivotRank`、`chainPotential`、`preferPivot_irrefl`、`preferPivot_trans`、`pivotRank_pos`、`pivotRank_le_length`、`pivotRank_lt_of_prefer`、`chainPotential_le_two_mul_sq`、`penRepair_potential_lt`、`saturatePivots_fixpoint_of_budget`、`penChoicesSaturated_of_penRepair_none` | `formal_math/Chan/Proofs/PenInvariantsBudget.lean` | `Chan.Proofs.PenInvariantsBudget.*` |
| `INV_P123.lean` | `StackPolInv`、`betterExtreme_eq_true_iff` | `formal_math/Chan/Proofs/PenInvariantsPolarity.lean` | `Chan.Proofs.PenInvariantsPolarity.*`；其余 12 项仅本文件内部使用的辅助（含 `StackBestInv`、`ClusterMatchesTail`、`StackTimeOrd` 等）改为 `private` |
| `INV2_Dual.lean` | 7 个对偶映射定义与 5 条跨模块/定义依赖引理（`classifyTriple_dual`、`isInclusionFree_dualMergedBar_iff`、`dualLocalFractal_extreme`、`scanLocalFractals_dual`、`validPenPair_dual`） | `formal_math/Chan/Proofs/PenInvariantsDual.lean` | `Chan.Proofs.PenInvariantsDual.*`；其余 17 项仅本文件内部使用的中间引理改为 `private` |
| `TU12_R10_Uniqueness.lean` | 10 条仅本文件内部使用的几何与链索引辅助引理 | `formal_math/Chan/Proofs/PenInvariantsUniqueness.lean` | 全部改为 `private` |
| 独审 `RankWitnesses.lean` | `climb14Increases`、`climb24Increases`、`climb14EarlierDrops` | `formal_math/ChanTest/PenInvariantsWitnesses.lean` | `ChanTest.PenInvariantsWitnesses.witness_climb14_preferLater_rank_increase`、`witness_climb24_preferLater_rank_increase`、`witness_climb14_preferEarlier_rank_drop`（真实降秩见证：`exClimb14` 配 `.preferEarlier`，秩由 6 降到 5，势能由 17 升到 32） |
| 独审 `StepAudit.lean` | `AuditSteps.saturatedNeedNotBeFixed` | `formal_math/ChanTest/PenInvariantsWitnesses.lean` | `ChanTest.PenInvariantsWitnesses.witness_choicesSaturated_not_fixpoint`（单向蕴含反向反例） |
| 独审 `Cases.lean` | `switchPair`/`offGood`/`onGood`/`offBad`/`onBad` 与 `topToBottom` | `formal_math/ChanTest/PenInvariantsWitnesses.lean` | `ChanTest.PenInvariantsWitnesses.witness_r10_disjoint_switch_separation` 与 `witness_dual_top_to_bottom` |
| 研究稿 Python 脚本 | `r5_step_growth.py`、`probe_r10.py` | 不入库 | 属仓外探索脚本，不进入 `formal_math/` |

## 三、适配改动清单

全部保留定理的数学陈述均未弱化结论、未加强前提、未更换被证对象。为适配主干规范所做改动逐处如下：

1. **模块制与精确导入**：全部 9 个文件统一采用 `module`、`public import`、`@[expose] public section` 与精确包内命名空间 `Chan.Proofs.PenInvariants*`、`ChanTest.PenInvariantsWitnesses`，移除研究稿 `Fm2560.`/`Fm2560Witness.` 前缀与 32 行裸 `#print axioms`。
2. **打破研究稿串行导入**：
   - 将旧 S 定义与一般蕴含单独拆至 `PenInvariantsOldDecomp`（仅导入 `Chan.Defs.Base.Pen`），使 `PenInvariantsDual` 仅导入 `Chan.Defs.Path.Symmetry`、`Chan.Defs.Base.Pen` 与 `PenInvariantsOldDecomp`，彻底脱离对预算模块的编译依赖；
   - `PenInvariantsPolarity` 仅导入 `PenInvariantsBase`，不再导入预算模块；
   - `PenInvariantsState` 仅导入 `Chan.Proofs.PenSublist` 与 `PenInvariantsPolarity`，完全脱离预算模块，`penPivots_eq_nil_iff_scanLocalFractals_eq_nil` 直接调用 `inv_p3_penPivots_has_global_best` 与 `PenSublist.penPivots_sublist`。
3. **复用既有主干定理**：删除研究稿 `PenCommon.penPivots_sublist` 与 `INV1_Decomp` 中 3 条单行包装定理，在 `PenInvariantsDecomp` 与 `PenInvariantsState` 中直接引用 `Chan.Proofs.PenSublist.penPivots_sublist`、`Chan.Proofs.PenBridge.penPivots_isChain_validPenPair`、`Chan.Proofs.PenBridge.parsePens_length_eq`。
4. **可见性收紧**：将各证明模块仅本文件内部使用的辅助定义与引理改为 `private`（`PenInvariantsBase` 5 处、`PenInvariantsPolarity` 12 处、`PenInvariantsDual` 17 处、`PenInvariantsUniqueness` 10 处）；`ChanTest.PenInvariantsWitnesses` 中出现在见证陈述签名里的构造与读取函数保持公开，所有证明道模块均未导入 `ChanTest.*`。
5. **文档串与独审勘误**：为全部公开定理补齐文档串（标明对应项、前提与主干声明全限定名），并按独审核实更正 `exClimb14` 与 `exClimb24` 在 `.preferLater` 下为升秩的说明，补入 `exClimb14` 配 `.preferEarlier` 的真实降秩见证、饱和反向反例与 R-10 开关分离见证。

## 四、七步验收读数与公理汇总

- 基线提交：`ffa1f20a528b31c8e71a733b2d13e6b1436b5ecb`
- 角色：`proof`（仅新增 `formal_math/Chan/Proofs/PenInvariants*.lean` 8 份与 `formal_math/ChanTest/PenInvariantsWitnesses.lean` 1 份，共 9 个文件、92 个公开声明，其中 62 条公开定理）
- `formal_math/verification/runner/run.py` 七步实测（总退出码 `0`）：
  1. `precheck`：GREEN（0.5s，`role=proof`）
  2. `fetch`：GREEN（3.0s，受信 840 个文件，内容 103 个模块，9 个依赖缓存匹配清单）
  3. `auditor`：GREEN（4.7s）
  4. `headers`：GREEN（0.1s，103 个文件头）
  5. `shape`：GREEN（123.5s，103 个文件分 26 组库导入，4030 条命令，传递闭包 3426 个模块）
  6. `build`：GREEN（64.8s，`lake build` 3750 jobs 全部成功，9 个新增模块单模块耗时 0.48s 至 10s，均远低于 2 分钟与 8 GiB 上限）
  7. `env`：GREEN（6.7s，103 个模块，3562 条锁行，声明锁零差分）
- 仓外全量公理与文档串核验：
  - 全部 62 条新增公开定理逐条 `#print axioms`：41 条为 `[propext, Quot.sound]`，19 条为 `[propext, Classical.choice, Quot.sound]`，2 条为 `[propext]`；零 `sorry`、零 `native_decide`、零自定义公理。
  - 全部 38 处文档串反引号全限定名经仓外 `#check` 逐一解析通过；#2321 盘点 4.2 节精确陈述经仓外 `exact` 双向核验通过。

## 五、未做与未核实事项

- 未修改 `formal_math/Chan/Defs/Base/Pen.lean` 中的预算注释（该处属 `decl` 角色职责，由后续对应 PR 指向已落地的全限定定理名）。
- 未测试 `L > 80` 的修补步数实测分布，也未证明最坏修补步数的渐近下界（已证普遍上界为 `2n²`，紧性未定）。

作者模型：gemini-4-neon。

