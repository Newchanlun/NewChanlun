# 票 #2560 笔解析器七项不变量研究与形式化证明报告

## 0. 任务元信息与基线核实

- **目标议题**：`Newchanlun/NewChanlun#2560`（FM 笔解析器不变量：预算充分性、对偶、栈底极性与唯一性命题）
- **任务目录**：`/Volumes/AgentStorage/fm/tmp/fm-pre-2560-pen/`
- **基线主干（开工实核）**：`origin/main` @ `74f4d38f7e3ded7075ea71effb9f2c0ef46e5e47`（远端 `git ls-remote origin refs/heads/main` 同值），取只读 `git archive` 副本在任务目录临时 `build/` 内编译，未修改主工作区、只读 Mathlib 缓存及 `rust/`、`formal/` 目录
- **裁定原文**：`origin/evidence/2321-fable-rulings` @ `cafc9adeed14b7e9a11adc1fb861b322f60cf2df` 的 `formal_math/evidence/2321-fable-rulings/RULINGS.md`
- **独审起点复核**（`wip/fm-pre-research-mirror` @ `a04d281f7fdb58560ea898604c252f7964b91477` 对应本机 `/Volumes/AgentStorage/fm/tmp/fm-pre-close-2321-audit/`）：
  - `Sublist.lean`（SHA-256 `4f6b3e270268aecf570731b954b86e150199260a95cabffe4c3f2870ab3e073c`）在基线 `74f4d38f7e` 上重新编译退出码 `0`，`AuditSublist.penPivots_sublist` 依赖公理 `[propext, Classical.choice, Quot.sound]`。
  - `Exhaustive.lean`（SHA-256 `9b909a53537b4404c6883c31b3b68f16b3f0b48fa4d1a59880ee59e0d6266a2c`）在基线 `74f4d38f7e` 上重新编译退出码 `0`。
- **编译器版本**：`Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- **统一编译命令模板**：
  `lean -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.unusedVariables=true -DwarningAsError=true -R /Volumes/AgentStorage/fm/tmp/fm-pre-2560-pen -o "$OUT/<Mod>.olean" /Volumes/AgentStorage/fm/tmp/fm-pre-2560-pen/<Mod>.lean`
  （其中 `LEAN_PATH` 指向任务目录只读编译输出 `$OUT` 及只读缓存 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages/*/.lake/build/lib/lean`）。
- **门禁核对**：全部 8 个 Lean 文件编译退出码均为 `0`，零 `sorry`、零 `native_decide`、零自定义公理（`grep -rn -E "\bsorry\b|\bnative_decide\b|^\s*axiom\b" *.lean` 零命中，完整记录见 `verify_all.log`）。

## 1. 七项结论总览

| 序号 | 议题清单项 | 结论类别 | 一句话说明 | 主定理文件 |
|---:|---|---|---|---|
| 1 | 预算充分（`R-5`） | 定理 | 势能论证完全成立：`saturatePivots` 在 `2 * allPivots.length ^ 2`（故 `2 * allPivots.length ^ 2 + 1`）步内对任意线性序、规则、合并 K 线列与破平策略必达不动点 `penRepair = none` | `R5_Budget.lean` |
| 2 | `INV-1` | 定理 | 已拆分为独立引理并证全：子列、合法边链、非空输出、`penChainUndominated`、连接不截断五项不依赖第 1 项；`penChoicesSaturated`、强化 `ValidPenDecomp`（`S⁺`）与旧 `ValidPenDecompOld`（旧 `S`）依赖第 1 项并全部证出 | `INV1_Decomp.lean` |
| 3 | `INV-2`（对偶） | 定理 | 价格取 `OrderDual P`、合并 K 线取 `dualMergedBar`（交换 `lowAt`/`highAt`）、破平策略 `tie` 保持不变时，`penPivots`、`parsePens`、`penOnlineState`、`ValidPenDecomp` 与 `ValidPenDecompOld` 严格等变；`klineNormalize` 翻转开头包含方向后端到端亦严格等变 | `INV2_Dual.lean` |
| 4 | `INV-P1` 至 `INV-P3` | 定理 | 证出在线折栈栈底性质恒等于首局部分型性质（`INV-P1`）、栈底仅被同性质严格更优者替换（`INV-P2`）、收尾输出链恒含首极性全历史最优极值（允许等值，`INV-P3`） | `INV_P123.lean` |
| 5 | `T-U1-2` | 定理 | 保留无包含前提，在 `r.requireDisjointFractal = false` 且 `scanLocalFractals bars` 相邻两两成笔时，满足旧 `S` 的分解恰为全表，且全表满足 `S⁺`（同时也是 `S⁺` 唯一解及 `penPivots` 输出） | `TU12_R10_Uniqueness.lean` |
| 6 | `R-10` | 定理 | 不相交开关 `r.requireDisjointFractal = true` 时对应命题同样成立（与第 5 项统一于 `tu12_r10_unique_decomp_any_rule`）：保留无包含前提并区分旧 `S` 与 `S⁺`，两者分解均恰为全表 | `TU12_R10_Uniqueness.lean` |
| 7 | 状态判据 | 定理 | `penOnlineState r bars tie = none`、`penPivots r bars tie = []`、`scanLocalFractals bars = []` 三者等价（不依赖第 1 项） | `StateCriterion.lean` |

## 2. 第 1 项专项（`R-5` 预算充分性）：势能证明与步数增长实测

### 2.1 势能论证核查与形式化证明

对 `Chan/Defs/Base/Pen.lean:249-251` 注释的逐项数学核验结果如下（形式化于 `R5_Budget.lean`）：

1. **严格偏序与秩**：在任意 `[LinearOrder P]` 与 `tie : PenTiePolicy` 下，`penPivots.preferPivot tie` 非自反（`preferPivot_irrefl`）且传递（`preferPivot_trans`）。定义候选秩 `pivotRank tie allPivots x := 1 + (allPivots.filter (fun y => penPivots.preferPivot tie x y)).length`，对所有 `x ∈ allPivots` 满足 `1 ≤ pivotRank tie allPivots x ≤ n`（其中 `n = allPivots.length`），且 `preferPivot tie x a = true` 推出 `pivotRank a < pivotRank x`（`pivotRank_lt_of_prefer`）。
2. **链势能与上界**：定义 `chainPotential tie allPivots xs := (xs.map (fun x => n + pivotRank tie allPivots x)).sum`。因每次修补保持 `xs ⊆ allPivots` 与 `xs.IsChain (ValidPenPair r bars)`，而 `ValidPenPair` 强制 `a.first + 3 ≤ b.first`，故 `xs` 按 `first` 严格递增，进而为 `allPivots` 的无重复子列，长度至多 `n`，每项至多 `2n`，总势能不超过 `2n²`（`chainPotential_le_two_mul_sq`）。
3. **四类修补分支势能均严格递增**（`penRepair_potential_lt`）：
   - 前端扩展（`prepend`）：将 `a :: rest` 改为 `x :: y :: rest`，仅替换首端 `a` 为等值替身 `y` 并新增 `x`，`rest` 不动；旧端点 `a` 至多降秩 `n - 1`，新增 `x` 贡献至少 `n + 1`，净增量至少 `+2`。
   - 尾端扩展（`append`）：仅在 `rest.head?.isNone` 即 `rest = []` 时触发，将 `[a]` 改为 `[x, y]`，净增量至少 `+2`。
   - 择优替换：将 `a :: rest` 改为 `x :: rest` 且 `preferPivot tie x a = true`，秩严格递增，净增量至少 `+1`。
   - 内部细分：将 `a :: rest` 改为 `a :: x :: y :: rest`，新增两项，净增量至少 `2(n + 1)`。
   - 尾部递归保持头部 `a` 不变，由归纳假设严格递增。
4. **燃料充分性**：由强归纳 `saturatePivots_fixpoint_of_budget`，凡满足 `2 * n ^ 2 ≤ chainPotential xs + fuel` 的燃料均必在预算内到达不动点 `penRepair = none`。故 `2 * n ^ 2` 步已足够，`Pen.lean:152` 所用 `2 * n ^ 2 + 1` 至少富余 1 步。由此直接推出 `r5_penPivots_budget_sufficient`、`r5_saturatePivots_reaches_fixpoint` 与饱和推论 `penPivots_choicesSaturated`。
5. **对主干 `Pen.lean` 注释的影响**：第 1 项已证出，主干定义无需修改；后续入库 PR 可将 `Pen.lean:249-251` 注释指向该形式化证明，不触发 #2296 受锁定义改动。

### 2.2 步数增长实测读数表（Python 脚本与 Lean 内核双核）

测试脚本 `r5_step_growth.py`（完整输出见 `r5_step_growth.log`）覆盖四组规则（`oldPenRule`、`newPenRule`、`sixBarPenRule`、`disjointFractalPenRule newPenRule`）与两种破平策略（`.preferEarlier`、`.preferLater`），并包含 0 至 6 根三价档全穷举、7 至 13 根三价档相邻不等定宽全穷举、原始含包含 K 线经 `klineNormalize`（双开头策略）随机采样、定宽多价档随机采样及爬山搜索：

| 范围与输入分布 | 运行次数 | 观察最大 `n` | 观察最大步数 | 取到最大步数的代表输入与步型序列 |
|---|---:|---:|---:|---|
| 0 至 6 根三价档全区间单根穷举（复现 `Exhaustive.lean`） | 447,896 | 4 | 1 | `L=5, n=3`, `oldPenRule`, `.preferLater`: `[(0,0),(1,1),(0,0),(1,1),(0,0)]` (`replace`) |
| 7 根三价档相邻不等定宽穷举 | 1,536 | 5 | 2 | `n=5`, `oldPenRule`, `.preferLater`: `Z[0,1,0,1,0,1,0]` (`2 x replace`, 内核已证) |
| 8 根三价档相邻不等定宽穷举 | 3,072 | 6 | 2 | `n=6`, `disjointNew`, `.preferLater`: `Z[0,1,0,1,0,1,0,1]` (`2 x replace`) |
| 9 根三价档相邻不等定宽穷举 | 6,144 | 7 | 3 | `n=7`, `disjointNew`, `.preferLater`: `Z[0,1,0,1,0,1,0,1,0]` (`3 x replace`) |
| 10 根三价档相邻不等定宽穷举 | 12,288 | 8 | 3 | `n=8`, `disjointNew`, `.preferLater`: `Z[0,1,0,1,0,1,0,1,0,1]` (`3 x replace`) |
| 11 根三价档相邻不等定宽穷举 | 24,576 | 9 | 4 | `n=9`, `disjointNew`, `.preferLater`: `Z[0,1,0,1,0,1,0,1,0,1,0]` (`4 x replace`) |
| 12 根三价档相邻不等定宽穷举 | 49,152 | 10 | 4 | `n=10`, `oldPenRule`, `.preferLater`: `Z[0,1,0,1,0,1,0,1,0,1,0,1]` (`4 x replace`) |
| 13 根三价档相邻不等定宽穷举 | 98,304 | 11 | 5 | `n=11`, `disjointNew`, `.preferLater`: `Z[0,1,0,1,0,1,0,1,0,1,0,1,0]` (`5 x replace`, 内核已证) |
| 原始含包含 K 线经 `klineNormalize` 随机（`L=14, P=4`） | 64,000 | 11 | 5 | 合并后 13 根, `n=11`, `disjointNew`, `.preferLater`, `init=up` (`5 x replace`) |
| 原始含包含 K 线经 `klineNormalize` 随机（`L=20, P=5`） | 64,000 | 15 | 7 | 合并后 16 根, `n=12`, `oldPenRule`, `.preferLater`, `init=up` (`4 x replace, prepend_swap, 2 x replace`) |
| 原始含包含 K 线经 `klineNormalize` 随机（`L=30, P=6`） | 48,000 | 23 | 11 | 合并后 21 根, `n=19`, `oldPenRule`, `.preferLater`, `init=up` (`7 x replace, prepend_swap, 3 x replace`) |
| 原始含包含 K 线经 `klineNormalize` 随机（`L=40, P=8`） | 32,000 | 27 | 13 | 合并后 25 根, `n=20`, `sixBarPenRule`, `.preferLater`, `init=down` (`8 x replace, prepend_swap, 4 x replace`) |
| 原始含包含 K 线经 `klineNormalize` 随机（`L=60, P=10`） | 24,000 | 39 | 15 | 合并后 39 根, `n=32`, `oldPenRule`, `.preferLater`, `init=up` (`6 x replace, prepend_swap, 8 x replace`) |
| 定宽随机采样（`L=14, P=4` 至 `L=80, P=6`） | 148,000 | 67 | 25 | `L=80, n=60`, `oldPenRule`, `.preferLater` (`2 x replace, prepend_swap, 22 x replace`) |
| 定向爬山搜索（`L=14`） | 200 次重启 | 11 | 6 | `n=11`, `oldPenRule`, `.preferLater`: `Z[0,1,0,1,2,0,2,0,2,1,2,1,2,1]` (`prepend_swap, 5 x replace`, 内核已证) |
| 定向爬山搜索（`L=24`） | 200 次重启 | 21 | 14 | `n=21`, `sixBarPenRule`, `.preferLater`: `Z[2,3,4,0,4,0,4,0,4,0,4,0,4,0,4,0,4,1,4,2,4,2,4,2]` (`8 x replace, prepend_swap, 5 x replace`, 内核已证) |
| 定向爬山搜索（`L=36`） | 200 次重启 | 29 | 21 | `n=29`, `sixBarPenRule`, `.preferLater` (`9 x replace, prepend_swap, 11 x replace`) |
| 定向爬山搜索（`L=48`） | 200 次重启 | 40 | 28 | `n=40`, `oldPenRule`, `.preferLater` (`12 x replace, prepend_swap, 15 x replace`) |
| 定向爬山搜索（`L=64`） | 200 次重启 | 53 | 37 | `n=53`, `oldPenRule`, `.preferLater` (`37 x replace`) |

**增长规律与势能分支实测观察**（限于上述实测范围）：
- 在所测 `L ≤ 80`（`n ≤ 67`）范围内，观察到的最大步数随 `n` 呈线性增长（纯等值锯齿波约 `(n-1)/2` 步，爬山搜索达约 `0.7n` 步），远低于已证理论二次上界 `2n²`。
- 随机采样中实际触发的步型计数为：`replace` 395,957 次、`prepend_swap`（等值替身前扩并更换原链首端）48,921 次、`prepend` 24,322 次、`subdivide` 1,048 次。其中 `exClimb14` 与 `exClimb24` 已在 `R5_StepWitnesses.lean` 中经 Lean 内核 `decide` 独立证实，`prepend_swap` 确实会把旧链首端由较晚等值端点降秩到较早等值端点，随后再次触发多步 `replace`，而势能净增至少 `+2` 的不等式保证总步数受限于 `2n²`。

## 3. 第 2 至 7 项要点说明

- **第 2 项（`INV-1`）**：已按要求拆分为独立引理。`inv1_sublist`、`inv1_isChain_validPenPair`、`inv1_nonempty_of_scan_nonempty`、`inv1_chainUndominated`（由第 4 项 `INV-P3` 直接推出，不依赖第 1 项）、`inv1_parsePens_length_eq` 五项均**不依赖第 1 项**；`inv1_choicesSaturated`、`inv1_validPenDecomp`（`S⁺`）与 `inv1_validPenDecompOld`（旧 `S`，经一般蕴含定理 `validPenDecompOld_of_validPenDecomp` 得出）**依赖第 1 项**。
- **第 3 项（`INV-2`）**：对偶定义严格沿用主干 `Chan.Defs.Path.dualBar`，扩展为 `dualMergedBar`（交换 `lowAt` 与 `highAt`）、`dualLocalFractal`（翻转 `FractalKind`）、`dualRetainedFractal`、`dualPen`、`dualOnlineState`（方向翻转、阶段不变）。因为序对偶仅反转价格序、不反转时间下标 `first`，故 `PenTiePolicy` 保持不变，不会破坏对偶，无须追加额外前提。同时证出了 `klineNormalize` 翻转开头包含策略后的对偶 `klineNormalize_dual` 及端到端定理 `inv2_parsePens_klineNormalize_dual`。
- **第 4 项（`INV-P1` 至 `INV-P3`）**：通过 `StackPolInv` 证出 `INV-P1` 与 `INV-P2`；进一步通过栈链前缀匹配 `ClusterMatchesTail`、栈帧时间序 `StackTimeOrd` 与 `ValidPenPair` 包络拦截引理 `not_better_of_validPenPair_between`，证出任意非空扫描表经折栈与饱和修补后输出链均含首极性全历史最优极值（`inv_p3_penPivots_has_global_best` 及显式价格不等式形式 `inv_p3_penPivots_has_global_extreme`），且不要求 `IsInclusionFree`。
- **第 5 项（`T-U1-2`）与第 6 项（`R-10`）**：两者合并证为对任意 `r : PenRule`（无论 `r.requireDisjointFractal` 为 `false` 或 `true`）均成立的统一强定理 `tu12_r10_unique_decomp_any_rule`。关键发现是：当 `r.requireDisjointFractal = true` 时，对于内部跨度 `v_i → v_j` 选取最高顶 `v_p` 与其后最低底 `v_q`，三条细分边所需的全部六个 `range.strictUp` 不等式均可由相邻前提 `E(v_k, v_{k+1})`（特别是 `E(v_{q-1}, v_q)` 对 `v_q.range.hi` 的上界控制）与 `E(v_i, v_j)` 包络推出，无反例；随后利用 `INV-1` 提供的 `ValidPenDecomp r bars (penPivots r bars .preferEarlier)` 结合旧 `S` 唯一性，同时推出全表满足 `S⁺` 且为旧 `S` 与 `S⁺` 的唯一解。定理保留了 `IsInclusionFree bars` 前提（内部极值产生分型引理 `exists_top_between_of_hi_gt` 依赖无包含），并显式区分了 `ValidPenDecompOld`（旧 `S`）与 `ValidPenDecomp`（`S⁺`）。
- **第 7 项（状态判据）**：`item7_penOnlineState_none_equiv` 直接证出 `penOnlineState r bars tie = none`、`penPivots r bars tie = []`、`scanLocalFractals bars = []` 三者等价，且不依赖第 1 项。

## 4. 定理与内核见证清单

以下全部文件的编译退出码均为 `0`（完整命令与输出见 `verify_all.log`）。

### 4.1 文件 SHA-256 清单

| 文件名 | SHA-256 | 退出码 |
|---|---|---:|
| `PenCommon.lean` | `2030e92aeb200e254ebcc8225736aaf51cde7f81f8f2a9bfa19acd646d2e7e12` | `0` |
| `R5_Budget.lean` | `aad0fe707e1af8234d93fb12a46c38f009b690fcc7b348454d136354b4aff4db` | `0` |
| `INV_P123.lean` | `24da15173ec92bf9d7158d1a79eb475f1df40169b3c8cc0ead0dbf321edc5eeb` | `0` |
| `INV1_Decomp.lean` | `e33f58b2dad49c98f5f15309965d966abe3a2f293922f780d98ec2c8c9aaa37a` | `0` |
| `StateCriterion.lean` | `126bac79e9a10c1795ab957bb3c50d6d15b91e178391c5a5e70143af3c1bde3d` | `0` |
| `INV2_Dual.lean` | `0210d480f6e2fca448a36c51ab6ca3bf8d1cf7b77937411bd84d27820db35bc3` | `0` |
| `TU12_R10_Uniqueness.lean` | `d9221584212bdb78793df5c7aee2c194855e46d79fb0f0063c20e5d648393a1a` | `0` |
| `R5_StepWitnesses.lean` | `8c2a9921effadf6cc52d773fe922aad3d746a1c8684425c7a9942faa9ff5f699` | `0` |

### 4.2 定理与见证逐条核验表

| 对应项 | 全限定名 | 精确陈述摘要 | 所在文件 | `#print axioms` |
|---|---|---|---|---|
| 1 (`R-5`) | `Fm2560.r5_penPivots_budget_sufficient` | `penPivots.penRepair tie edge allPivots none (penPivots r bars tie) = none` | `R5_Budget.lean` | `[propext, Classical.choice, Quot.sound]` |
| 1 (`R-5`) | `Fm2560.r5_saturatePivots_reaches_fixpoint` | 显式从折栈锚链 `init` 出发，经 `2 * n^2 + 1` 步燃料 `saturatePivots` 输出满足 `penRepair = none` | `R5_Budget.lean` | `[propext, Classical.choice, Quot.sound]` |
| 1 / 2 | `Fm2560.penPivots_choicesSaturated` | `penChoicesSaturated r bars (scanLocalFractals bars) none (penPivots r bars tie) = true` | `R5_Budget.lean` | `[propext, Classical.choice, Quot.sound]` |
| 2 (`INV-1`) | `Fm2560.inv1_sublist` | `(penPivots r bars tie).Sublist (scanLocalFractals bars)`（不依赖第 1 项） | `INV1_Decomp.lean` | `[propext, Classical.choice, Quot.sound]` |
| 2 (`INV-1`) | `Fm2560.inv1_isChain_validPenPair` | `(penPivots r bars tie).IsChain (ValidPenPair r bars)`（不依赖第 1 项） | `INV1_Decomp.lean` | `[propext, Classical.choice, Quot.sound]` |
| 2 (`INV-1`) | `Fm2560.inv1_nonempty_of_scan_nonempty` | `(penPivots r bars tie).isEmpty = true → (scanLocalFractals bars).isEmpty = true`（不依赖第 1 项） | `INV1_Decomp.lean` | `[propext, Quot.sound]` |
| 2 (`INV-1`) | `Fm2560.inv1_chainUndominated` | `penChainUndominated r bars (scanLocalFractals bars) (penPivots r bars tie) = true`（不依赖第 1 项） | `INV1_Decomp.lean` | `[propext, Quot.sound]` |
| 2 (`INV-1`) | `Fm2560.inv1_choicesSaturated` | `penChoicesSaturated r bars (scanLocalFractals bars) none (penPivots r bars tie) = true`（依赖第 1 项） | `INV1_Decomp.lean` | `[propext, Classical.choice, Quot.sound]` |
| 2 (`INV-1`) | `Fm2560.inv1_validPenDecomp` | `ValidPenDecomp r bars (penPivots r bars tie)`（`S⁺`，依赖第 1 项） | `INV1_Decomp.lean` | `[propext, Classical.choice, Quot.sound]` |
| 2 (`INV-1`) | `Fm2560.inv1_validPenDecompOld` | `ValidPenDecompOld r bars (penPivots r bars tie)`（旧 `S`，依赖第 1 项） | `INV1_Decomp.lean` | `[propext, Classical.choice, Quot.sound]` |
| 2 (`INV-1`) | `Fm2560.inv1_parsePens_length_eq` | `(parsePens r bars tie).length = (penPivots r bars tie).length - 1`（不依赖第 1 项） | `INV1_Decomp.lean` | `[propext, Classical.choice, Quot.sound]` |
| 3 (`INV-2`) | `Fm2560.inv2_penPivots_dual` | `penPivots r (bars.map dualMergedBar) tie = (penPivots r bars tie).map dualLocalFractal` | `INV2_Dual.lean` | `[propext, Quot.sound]` |
| 3 (`INV-2`) | `Fm2560.inv2_parsePens_dual` | `parsePens r (bars.map dualMergedBar) tie = (parsePens r bars tie).map dualPen` | `INV2_Dual.lean` | `[propext, Quot.sound]` |
| 3 (`INV-2`) | `Fm2560.inv2_penOnlineState_dual` | `penOnlineState r (bars.map dualMergedBar) tie = (penOnlineState r bars tie).map dualOnlineState` | `INV2_Dual.lean` | `[propext, Quot.sound]` |
| 3 (`INV-2`) | `Fm2560.validPenDecompOld_dual` | `ValidPenDecompOld r (bars.map dualMergedBar) (xs.map dualLocalFractal) ↔ ValidPenDecompOld r bars xs` | `INV2_Dual.lean` | `[propext, Quot.sound]` |
| 3 (`INV-2`) | `Fm2560.inv2_validPenDecomp_dual` | `ValidPenDecomp r (bars.map dualMergedBar) (xs.map dualLocalFractal) ↔ ValidPenDecomp r bars xs` | `INV2_Dual.lean` | `[propext, Quot.sound]` |
| 3 (`INV-2`) | `Fm2560.klineNormalize_dual` | `klineNormalize ⟨policy.initial.flip⟩ (xs.map dualBar) = (klineNormalize policy xs).map dualMergedBar` | `INV2_Dual.lean` | `[propext, Quot.sound]` |
| 3 (`INV-2`) | `Fm2560.inv2_parsePens_klineNormalize_dual` | `parsePens r (klineNormalize ⟨policy.initial.flip⟩ (xs.map dualBar)) tie = (parsePens r (klineNormalize policy xs) tie).map dualPen` | `INV2_Dual.lean` | `[propext, Quot.sound]` |
| 4 (`INV-P1`) | `Fm2560.inv_p1_stack_bottom_kind` | `scanLocalFractals bars = f0 :: fs` 时折栈非空且栈底帧性质等于 `f0.kind` | `INV_P123.lean` | `[propext, Quot.sound]` |
| 4 (`INV-P2`) | `Fm2560.inv_p2_stack_bottom_monotone_replace` | 单步 `stepPivots` 保持栈极性不变式，栈底要么保持不变，要么被同性质严格更优的新分型替换 | `INV_P123.lean` | `[propext, Quot.sound]` |
| 4 (`INV-P3`) | `Fm2560.inv_p3_penPivots_has_global_best` | 输出链中存在与首分型同性质的分型 `c`，历史中无同性质分型严格优于 `c` | `INV_P123.lean` | `[propext, Quot.sound]` |
| 4 (`INV-P3`) | `Fm2560.inv_p3_penPivots_has_global_extreme` | 首极性为顶时链内有全历史最高顶，首极性为底时链内有全历史最低底（允许等值） | `INV_P123.lean` | `[propext, Quot.sound]` |
| 5 & 6 | `Fm2560.tu12_r10_unique_decomp_any_rule` | 对任意 `r : PenRule`、无包含且全表相邻成笔的 `bars`，旧 `S` 与 `S⁺` 唯一解均为全表且 `penPivots r bars tie = scanLocalFractals bars` | `TU12_R10_Uniqueness.lean` | `[propext, Classical.choice, Quot.sound]` |
| 5 (`T-U1-2`) | `Fm2560.item5_tu12_unique_decomp` | `r.requireDisjointFractal = false` 特化版本：旧 `S` 解恰为全表且全表满足 `S⁺` | `TU12_R10_Uniqueness.lean` | `[propext, Classical.choice, Quot.sound]` |
| 6 (`R-10`) | `Fm2560.item6_r10_unique_decomp_disjoint` | `r.requireDisjointFractal = true` 特化版本：旧 `S` 与 `S⁺` 解均恰为全表且全表满足 `S⁺` | `TU12_R10_Uniqueness.lean` | `[propext, Classical.choice, Quot.sound]` |
| 7 (状态判据) | `Fm2560.penPivots_eq_nil_iff_scanLocalFractals_eq_nil` | `penPivots r bars tie = [] ↔ scanLocalFractals bars = []` | `StateCriterion.lean` | `[propext, Classical.choice, Quot.sound]` |
| 7 (状态判据) | `Fm2560.penOnlineState_eq_none_iff_penPivots_eq_nil` | `penOnlineState r bars tie = none ↔ penPivots r bars tie = []` | `StateCriterion.lean` | `[propext, Quot.sound]` |
| 7 (状态判据) | `Fm2560.item7_penOnlineState_none_equiv` | `penOnlineState = none`、保留分型为空、局部分型为空三者等价 | `StateCriterion.lean` | `[propext, Classical.choice, Quot.sound]` |
| 1 步数见证 | `Fm2560Witness.witness_saw7_steps` | `exSaw7` (`L=7, n=5, oldPenRule, .preferLater`) 实测 2 步达不动点 | `R5_StepWitnesses.lean` | `[propext, Quot.sound]` |
| 1 步数见证 | `Fm2560Witness.witness_saw13_steps` | `exSaw13` (`L=13, n=11, disjointNew, .preferLater`) 实测 5 步达不动点 | `R5_StepWitnesses.lean` | `[propext, Quot.sound]` |
| 1 步数见证 | `Fm2560Witness.witness_climb14_steps` | `exClimb14` (`L=14, n=11, oldPenRule, .preferLater`) 含 `prepend_swap` 降秩，实测 6 步达不动点 | `R5_StepWitnesses.lean` | `[propext, Quot.sound]` |
| 1 步数见证 | `Fm2560Witness.witness_climb24_steps` | `exClimb24` (`L=24, n=21, sixBarPenRule, .preferLater`) 含第 9 步 `prepend_swap` 降秩，实测 14 步达不动点 | `R5_StepWitnesses.lean` | `[propext, Quot.sound]` |

## 5. 未做完或未核实事项

- **七项待证清单**：全部 7 项均已形式化证出并经 Lean 4.36.0 内核核验通过，无未完成项。
- **仓外范围说明**：按任务书要求，本次工作仅在仓外目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-2560-pen/` 完成，未写入 `formal_math/` 主干、未修改 `Pen.lean` 注释、未开 PR、未改地图、未评论票；入库及 `formal_math` 七步闸门由主控在非作者独立核验后另行安排。
- **未核实项**：未测试 `L > 80` 或更大价档空间的 `penRepair` 实际最坏步数渐近阶（只证明了 `2n²` 为普遍上界，并在 `L ≤ 80` 实测到约 `0.7n` 线性增长，未证明最坏下界是线性还是二次）。
