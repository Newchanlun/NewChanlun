# FM-50（#2669）M18 无限走势与可观测性陈述起草报告

* 仓库：`Newchanlun/NewChanlun`
* 票号：#2669（FM-50，M18 `Chan/Defs/Limits/Liveness`）
* 主干基线：`93e86d558563463f1765b880ae1eb91b454ee6b6`
* 工具链：`Lean (version 4.36.0, aarch64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`（OrbStack `ubuntu` arm64，通过 `scripts/fm_env.sh` 加载，只读挂载金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`）
* 声明性质：`Fm50Stmts.lean` 中的 25 条定理陈述均为待证目标（含 `sorry`），不是已证事实；`Fm50Witnesses.lean` 中的 12 条具体见证与前提实例均已在内核完成证明，无 `sorry`、无 `native_decide`、无 `set_option`、无自定义公理。

## 一、环境盘容快照（`df -h`）

### macOS 宿主

```text
Filesystem            Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s1s1       926Gi    15Gi    59Gi    21%    459k  614M    0%   /
/dev/disk3s5         926Gi   823Gi    59Gi    94%     16M  614M    3%   /System/Volumes/Data
/dev/disk7s1         931Gi   905Gi    26Gi    98%     13M  272M    5%   /Volumes/AgentStorage
OrbStack:/OrbStack   113Gi    58Gi    56Gi    51%       0     0     -   /Users/silencehan/OrbStack
```

### OrbStack Linux（`ubuntu`）

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       114G   58G   56G  51% /
tmpfs            13G     0   13G   0% /tmp
mac             927G  868G   59G  94% /mnt/mac
```

## 二、票面待证清单逐项对照表（基线 `93e86d558563463f1765b880ae1eb91b454ee6b6`）

| 项 | 票面拆分项 | 状态 | 主干已有声明（全限定名、文件与行号） | 覆盖评估与缺口 | 本次产出对应 |
|---|---|---|---|---|---|
| 1a | `prefixOf` 与柱集可观测 `PrefixObservable` 基本引理 | 缺 | 仅单点见证 `ChanTest.Closeout2322Regressions.w19`（`formal_math/ChanTest/Closeout2322Regressions.lean:632-639`，仅证 `∃ t, x t = 1` 为 `PrefixObservable`） | 无一般引理。缺 `prefixOf` 长度/逐点/前缀单调性、`PrefixObservable` 拓扑闭性（空、全、合取、析取、任意并）、与有限前缀谓词等价刻画、`Confirmed` 值可观测性；另缺补集与可数交不封闭的反例 | `Fm50Stmts.lean` 第 1 至 12 条；`Fm50Witnesses.lean` 第 1 至 3 条 |
| 1b | 最终稳定 `EventuallyStable` 基本引理及与 `History.lean` 桥接 | 缺 | `Chan.Proofs.HistoryBasics`（`formal_math/Chan/Proofs/HistoryBasics.lean:297-362`）仅覆盖 `LimitStableTo`，未导入 `Chan.Defs.Limits.Liveness` | 缺 `EventuallyStable` 的尾部常值刻画、与 `LimitStable` 等价、`Confirmed` 前缀和 `DelayedCausal` 推出最终稳定、复合与常值保稳；另缺「最终稳定既非 `PrefixObservable` 也不推出某有限前缀已 `Confirmed`」的分离见证 | `Fm50Stmts.lean` 第 13 至 18 条；`Fm50Witnesses.lean` 第 4 至 5 条 |
| 2 | 新式 `DecompExistsSpec` 对一切规则成立 | 缺（一般定理） | `Chan.Audit.Math.Fm84EmptyTower.legacyExistenceByEmptyTower`（`formal_math/Chan/Audit/Math/Fm84EmptyTower.lean:19-23`，旧无进展版）；`silentExistenceByEmptyTower`（`:26-31`，仅 `silentRule`）；`emptyTowerCannotSupplyFirstCut`（`:34-43`，证有候选时空塔不够）；`Chan.Audit.Separation.Fm84TiedCuts.existsWithoutCanonicalUnique`（`Fm84TiedCuts.lean:52-59`，仅 `tieRule`）；`ChanTest.Closeout2322Regressions.Ties.w20`（`:1907-1911`，仅 `Ties.r`） | 未对任意 `rule : BlockRule.{u}`、`dir`、`extractBase` 证出一般定理。经核查，新式仍对一切规则无条件平凡成立（无首块候选取 0 行空塔，有候选 `(j, sc)` 取 1 行单块 `[0, j]` 塔，详见第三节） | `Fm50Stmts.lean` 第 19 条；`Fm50Witnesses.lean` 第 6 条 |
| 3a | `weakSafety_imp_unbounded`（`WeakSafetySpec → UnboundedWeakSafetySpec`） | 已有（完全覆盖） | `Chan.Proofs.DivergenceCloseout.weakSafety_imp_unbounded`（`formal_math/Chan/Proofs/DivergenceCloseout.lean:187-192`） | 完全覆盖：宇宙多态 `{P : Type u} [LinearOrder P]`，任意 `BlockRule.{u}`、`StageReader` 与 `buyNow`。不重写 | 仅引用，不重写 |
| 3b | `weakSafety_exit_in_third_leg`（第三段几何卖点） | 已有（完全覆盖） | `Chan.Proofs.DivergenceCloseout.weakSafety_exit_in_third_leg`（`formal_math/Chan/Proofs/DivergenceCloseout.lean:200-210`）及伴随定理 `third_leg_of_observed`（`:217-233`，基于 `ℚ`） | 完全覆盖：宇宙多态 `{P : Type u} [LinearOrder P]`。不重写 | 仅引用，不重写 |
| 3c | `WeakSafetySpec` 与 `UnboundedWeakSafetySpec` 两读法反方向关系（全局分离与等价条件） | 缺 | `ChanTest.Closeout2322Regressions.Paper.w23_formation_deadline_separates`（`:1409-1413`）、`w23_unbounded_on_path`（`:1433`）、`w23_global_unbounded_fails`（`:1872-1884`） | W23 只做单路径分离，该读层器同时否定了全局 `UnboundedWeakSafetySpec`。缺全路径规格级分离见证 `UnboundedWeakSafetySpec ∧ ¬ WeakSafetySpec`，亦缺反方向等价条件定理 | `Fm50Stmts.lean` 第 20 条；`Fm50Witnesses.lean` 第 7 至 9 条 |
| 4a | 有界终结两读法确切形式与基本蕴含（共用界 T1 vs 按层界 T2） | 大部分已有（缺少量桥接） | `Chan.Defs.Limits.BoundedTerminationSpec`（`Liveness.lean:65-71`）；`Chan.Proofs.DivergenceLimitsBoundedTerm.{BoundedTerminationUniform, BoundedTerminationPerLayer, BoundedTerminationAtDepth, t1_eq_main, t1_implies_t2, t2_iff_forall_t3, t1_iff_forall_t3_const, t1_t2_t3_equiv_on_single_depth, t2_implies_t1_of_bounded_depth}`（`DivergenceLimitsBoundedTerm.lean:58-209`） | 已覆盖 T1/T2/T3 定义、`T1 → T2 (fun _ => bound)`、逐层 T3 等价、单层等价及有限活跃层深推 T1。缺：界单调性、`∃ B, T1 B ↔ ∃ f, (∃ B, ∀ d, f d ≤ B) ∧ T2 f`（一般充要刻画）、宇宙多态的 `bound = 0` 不可行定理（主干 `w22` 限于 `ℚ` 与恒真前提） | `Fm50Stmts.lean` 第 21 至 24 条；`Fm50Witnesses.lean` 第 10 至 11 条 |
| 4b | 共用界为假的反例与基于 `MinThree` 塔的深度下界否证 | 部分已有（缺主干规则实例与一般塔否证） | `ChanTest.Closeout2322Regressions.Paper.{per_layer, no_uniform}`（`:1551-1561`，用哑规则 `witnessRule`）；`ChanTest.Fm2556NestedAndLimitsWitnesses.wit_geometric_t2_true_t1_false`（`:289-315`，用哑规则 `ruleL`）及反向见证 `unboundedDepthUniform`（`:445-455`） | 已有反例均建立在哑规则与抽象时钟上，未绑定主干真实规则，也未把 FM-21 的 `valid_tower_threefold_and_base_width` + `threeFold_depth_bound` 接到 `BoundedTerminationSpec`。本次补齐 `MinThree` 塔支撑一般否证定理及 `carryNineRule CarryNineParams.default` 上的内核反例与非空前提见证 | `Fm50Stmts.lean` 第 25 条；`Fm50Witnesses.lean` 第 10、12 条 |
| 5a | B-37 字面窗口分类、9 次内不越界、剥离升级与活性的边界否证、第三类点与中点越界分离几何例 | 已有（完全覆盖） | `Chan.Audit.Math.Fm84B37.{seedCore, countBoundary, withinNineWindow, refuteNoUpgradeBoundary, endingGeometryDoesNotSupplyMonitor, midpointExitWithoutThird}`（`formal_math/Chan/Audit/Math/Fm84B37.lean:35-90`） | 已按 #2630 结论对账评论完整入库，不重写 | 仅引用，不重写 |
| 5b | B-37 实际终结层（同级震荡监控与终结时 `Zn` 必越界条件命题或否证） | 形状未定（缺主干接口） | 无（核查基线 `93e86d55` 的 `Chan/Defs/`，仅有 `Center.thirdAt`、`phaseAt`、`oscillationPoint`，未定义同级监控对象与终结次级震荡读取器） | 缺两项 `Chan/Defs/` 主干接口，与 #2630 结论对账登记一致，不越权造新 `Chan/Defs/` 定义 | 登记于第五节「形状未定」 |
| 6 | 稠密性（总计划第 5.2 节延伸目标，不阻塞关票） | 形状未定（缺主干定义与目标谓词） | 无（`Chan/Defs/Limits/Liveness.lean` 未导入拓扑或 `PiNat`，仅 `Chan/Smoke.lean:26` 检查过 `PiNat.cylinder`） | 缺 `InfPath P` 拓扑/稠密性定义及目标子集谓词，属延伸目标，不阻塞关票 | 登记于第五节「形状未定」 |
| 7 | 同级别规则下的规范唯一 | 不列（票面明确排除） | 主干 `Chan.Proofs.CanonicalTowerBase.{sameLevel_det, sameLevel_minThree, sameLevel_zero_det, sameLevel_zero_minThree, canonicalUniqueSpec_of_det_minThree}` 及 `CanonicalTowerExistence` 已有条件版 | #2669 明确不列，转见 FM-21 | 不列 |

## 三、三项特别注意点的核查结论

### 1. 第 2 项：`DecompExistsSpec` 平凡成立的确切原因

查阅 `Chan/Defs/Limits/Liveness.lean:41-46` 与 `Chan/Audit/Math/Fm84EmptyTower.lean:18-43` 后，结论比「仅由空塔成立」更细一层：

1. 旧式存在规格（删去首块进展条件）确实只靠 0 行空塔 `emptyTower` 就对一切规则成立（`Fm84EmptyTower.legacyExistenceByEmptyTower`）。
2. 现行新式 `DecompExistsSpec` 加入了首块进展子句：`rule.ends 0 (extractBase h).items [] 0 ≠ [] → ∃ j rest, t.cuts.head? = some (0 :: j :: rest) ∧ (rule.rank 0 (extractBase h).items [] 0 j).isSome = true`。当起点 0 有候选块尾时，0 行空塔不再满足该子句（`Fm84EmptyTower.emptyTowerCannotSupplyFirstCut`）；只有无候选时（例如 `silentRule`）才落回空塔（`Fm84EmptyTower.silentExistenceByEmptyTower`）。
3. 然而，现行新式 `DecompExistsSpec` 依然对**一切** `rule : BlockRule.{u}`、`dir : CoarseDirPolicy`、`extractBase : History P → AltSeq P` 无条件平凡成立（不需 `InterfaceLaws`、`DeterministicRule` 或 `MinThree`）。原因如下：
   * 若 `rule.ends 0 b.items [] 0 = []`，取 0 行空塔 `emptyTower rule dir b`，`ValidDecomp = true` 且进展前件为假。
   * 若 `rule.ends 0 b.items [] 0 ≠ []`，取其首元素 `(j, score)`。由 `BlockRule.ends` 的定义（在 `List.range (xs.length + 1)` 上过滤 `0 < j` 并映射 `rank`），自动有 `0 < j`、`j ≤ b.items.length` 且 `rule.rank 0 b.items [] 0 j = some score`。据此可无条件构造仅含单行 `[0, j]` 的 1 行单块塔：`CutChain` 不要求块长至少 3 也不要求覆盖末端，`BlockRule.coarsen` 仅需 `0 < j ∧ j ≤ b.items.length` 故 `realize` 必返回 `some`，且 `ValidDecomp` 只检查这一块 `(0, j)` 的 `rank.isSome`。
   * 因为 `DecompExistsSpec` 不要求局部规范性 `IsLocalCanonical`、不要求第 0 层尾部穷尽、也不要求向上递归粗化，0 行空塔与 1 行单块塔的二分支足以无条件证出 `decompExistsSpec_all_rules`。
4. 按任务书要求，不硬造更强的存在规格，照实写出 `decompExistsSpec_all_rules`，并在 `Fm50Witnesses.lean` 中用违反接口律的 `badNoLawsRule`（`wit_decompExistsSpec_badNoLawsRule`）给出 1 段基底 `[0, 1]` 单行塔的内核见证。

### 2. 第 4 项：`BoundedTerminationSpec` 量词次序、两读法及蕴含方向

1. `Chan.Defs.Limits.BoundedTerminationSpec`（`Liveness.lean:65-71`）的量词次序是把 `bound : Nat` 固定在最外层（`∀ x, live x → ∀ n depth id, ... → ∃ m, n < m ∧ m ≤ n + bound ∧ ...`），因此所有层深共用同一个步数界 `bound`（对应 `Chan.Proofs.DivergenceLimitsBoundedTerm.BoundedTerminationUniform`，`t1_eq_main` 证其逐定义相等）。
2. 步数界随层深变化的读法在主干已有现成定义 `Chan.Proofs.DivergenceLimitsBoundedTerm.BoundedTerminationPerLayer`（`DivergenceLimitsBoundedTerm.lean:68-75`），将常数 `bound` 替换为 `boundFn : Nat → Nat` 并在内层使用 `m ≤ n + boundFn depth`。因此不重复造辅助定义，直接引用主干声明。
3. 两读法之间的蕴含关系：
   * 正向（共用界推按层界）：主干已有 `DivergenceLimitsBoundedTerm.t1_implies_t2`（`BoundedTerminationUniform ... bound → BoundedTerminationPerLayer ... (fun _ => bound)`）。
   * 反向（按层界推共用界）：一般不成立；主干已有有限活跃层深充分条件 `t2_implies_t1_of_bounded_depth`。本次补写精确充要刻画 `exists_uniform_iff_exists_bounded_perLayer`（存在共用界当且仅当存在有统一上界的按层界函数 `boundFn`），以及两读法对界参数的单调性 `boundedTerminationSpec_mono_bound`、`boundedTerminationPerLayer_mono_bound` 和一般零界不可行 `not_boundedTerminationSpec_zero`。
   * 规则实例反例与结构性原因：主干已有 `no_uniform` 与 `wit_geometric_t2_true_t1_false` 均使用哑规则。本次在 `Fm50Witnesses.lean` 中给出绑定真实主干规则 `carryNineRule CarryNineParams.default` 的几何时钟内核反例 `wit_carryNine_perLayer_true_uniform_false`（按层界 `3 ^ k` 成立，任意常数界 `B` 均失败）；同时在 `Fm50Stmts.lean` 给出一般性塔支撑否证定理 `not_uniform_boundedTermination_of_minThree_tower`，直接把 FM-21 的三段下界 `MinThree` 与指数深度界（`valid_tower_threefold_and_base_width` + `threeFold_depth_bound`）连接到任意跨层共用界的不可行性，并在 `wit_minThree_tower_premises` 中以真实非空单行塔 `bPosCarryTower` 验证其全部六项前提可同时满足。

### 3. 第 5 项：B-37 对照 #2630 结论对账与主干 `93e86d55` 核查

对照 #2630 结论对账评论（`issuecomment-7513078608`）及 `formal_math/formalization.yaml` 第 2176 至 2212 行，并在基线 `93e86d55` 上全仓检索 `Chan/Defs/` 后确认：

1. 已入库部分全部位于 `Chan/Audit/Math/Fm84B37.lean`（PR #2637 合入），包含 6 条定理：`seedCore`、`countBoundary`、`withinNineWindow`、`refuteNoUpgradeBoundary`、`endingGeometryDoesNotSupplyMonitor`、`midpointExitWithoutThird`。
2. 仍缺部分是「实际终结层」对应的主干形式化，其阻塞原因与 #2630 登记完全一致，基线 `93e86d55` 上仍未补齐两项 `Chan/Defs/` 接口：
   * 同级监控对象接口：把中枢/分解/读层器绑定到同级次级震荡流、记录满 9 次窗口与超 9 次升级切换（现有 `B37MonitorPhase` 与 `b37_classifyOscillationCount` 仅位于 `Chan/Audit/Literal/DynamicsAndAudit.lean` 且未接入 `Center` 或 `Decomposition`）。
   * 实际终结次级震荡读取器接口：当正式第三类事件 `Center.thirdAt` 发生时，明确指定哪个区间（离开段、回试段或两者凸包）作为诱导终结 `Zn` 的次级震荡对象。正如 `Fm84B37.endingGeometryDoesNotSupplyMonitor` 及本次小模型复算所示，在 `[2, 8, 2, 8, 2, 12, 10]` 上，核为 `[2, 8]`，离开段 `[2, 12]` 与合并凸包 `[2, 12]` 虽与核相交但中点 `7 ∈ [2, 8]` 未越界，回试段 `[10, 12]` 虽中点 `11 > 8` 越界却已脱核而不满足 `b37_validSubOscillation`。
3. 依纪律不改动 `Chan/Defs/`，不凭空伪造主干监控接口，该部分照实登记为「形状未定」。

## 四、写陈述前的小模型实算与穷举结果

所有实算均在写 `Fm50Stmts.lean` 与 `Fm50Witnesses.lean` 之前运行，脚本与日志已留存任务目录：

1. Python 小模型穷举脚本 `small_model_check.py`（日志 `small_model_check.log`）：
   * 第 1 项：在长度 5 二进制前缀空间上检验 `PrefixObservable` 对合取与析取封闭；验证补集 `∀ t, x t = 0` 对任意前缀长度 `n < 10` 均存在同前缀反例；验证末项读数器在全零前缀上始终未被 `Confirmed` 且 `EventuallyStable` 非 `PrefixObservable`。
   * 第 2 项：遍历 5 类病态/特殊规则（静默、恒有分、`[1,2]` 并列、仅越界有分、`badNoLaws`）及 500 组随机 `rank` 表共 530 组规则与输入，232 组由 0 行空塔满足，298 组由 1 行单块 `[0, j]` 塔满足，0 反例。
   * 第 3 项：在 `{0, 1, 2}` 上穷举全部 `3^5 = 243` 条长度 5 路径，验证延迟登记模型上 `UnboundedWeakSafetySpec` 全通过，而 `WeakSafetySpec` 出现 108 组反例三元组，首例为路径 `(1, 0, 1, 0, 0)`、`buy = 0`、`t = 2`。
   * 第 4 项：验证 `B < 3 ^ B` 与 `B < 3 ^ (B + 1)` 对 `0 ≤ B < 50` 恒成立，验证几何时钟按层界 `3 ^ k` 全通过而常数界 `B` 在 `n = 0, depth = B + 1` 处全失败，验证 `bound = 0` 对任意 `n` 均无解。
   * 第 5 项：复算 B-37 序列 `[2, 8, 2, 8, 2, 12, 10]` 上离开段 `(2, 12)`、回试段 `(10, 12)` 与凸包 `(2, 12)` 的 `valid_sub_osc` 与 `midpoint_exits` 真值，确认凸包亦未越界。
2. Lean `#eval` 实算草稿 `scratch_eval.lean`（日志 `scratch_eval.log`，在基线 `93e86d55` 上运行）：
   * `badNoLawsRule.ends 0 oneSegBase.items [] 0 = [(1, 0)]`，`(badNoLawsRule.rank 0 oneSegBase.items [] 0 1).isSome = true`。
   * `(carryNineRule CarryNineParams.default).ends 0 fourSegBase.items [] 0 = []`（4 段纯震荡无破坏故无块尾），`(carryNineRule CarryNineParams.default).ends 0 bPos.items [] 0 = [(5, 0)]`（据此改用 `bPos` 构造真实非空单行塔见证）。
   * `wsCenter?.isSome = true`，`wsCenter?.map (fun z => (z.core.lo, z.core.hi, z.c.source.first, z.c.source.last)) = some (6, 8, 2, 3)`。

## 五、新陈述与见证清单

### A. `Fm50Stmts.lean`（命名空间 `Chan.Proofs.LivenessBasics`，共 25 条）

| # | 对应票面项 | 定理名 | 完整签名 | 前提实例（`Fm50Witnesses.lean`） |
|---|---|---|---|---|
| 1 | 1a | `prefixOf_length` | `{P : Type*} (x : InfPath P) (n : Nat) : (prefixOf x n).length = n` | 无前提 |
| 2 | 1a | `prefixOf_eq_iff` | `{P : Type*} (x y : InfPath P) (n : Nat) : prefixOf x n = prefixOf y n ↔ ∀ i, i < n → x i = y i` | 无前提 |
| 3 | 1a | `prefixOf_isPrefix_of_le` | `{P : Type*} (x : InfPath P) {m n : Nat} (h : m ≤ n) : IsPrefix (prefixOf x m) (prefixOf x n)` | `wit_prefixOf_basic` |
| 4 | 1a | `prefixOf_eq_of_le` | `{P : Type*} {x y : InfPath P} {m n : Nat} (hmn : m ≤ n) (h : prefixOf x n = prefixOf y n) : prefixOf x m = prefixOf y m` | `wit_prefixOf_basic` |
| 5 | 1a | `prefixObservable_true` | `{P : Type*} : PrefixObservable (fun _ : InfPath P => True)` | 无前提 |
| 6 | 1a | `prefixObservable_false` | `{P : Type*} : PrefixObservable (fun _ : InfPath P => False)` | 无前提 |
| 7 | 1a | `prefixObservable_and` | `{P : Type*} {Q₁ Q₂ : InfPath P → Prop} (h₁ : PrefixObservable Q₁) (h₂ : PrefixObservable Q₂) : PrefixObservable (fun x => Q₁ x ∧ Q₂ x)` | `wit_prefixObservable_open_and_complement_fails` |
| 8 | 1a | `prefixObservable_or` | `{P : Type*} {Q₁ Q₂ : InfPath P → Prop} (h₁ : PrefixObservable Q₁) (h₂ : PrefixObservable Q₂) : PrefixObservable (fun x => Q₁ x ∨ Q₂ x)` | `wit_prefixObservable_open_and_complement_fails` |
| 9 | 1a | `prefixObservable_iExists` | `{P : Type*} {ι : Type*} {Q : ι → InfPath P → Prop} (h : ∀ i, PrefixObservable (Q i)) : PrefixObservable (fun x => ∃ i, Q i x)` | `wit_prefixObservable_countable_inter_fails` |
| 10 | 1a | `prefixObservable_exists_prefixPred` | `{P : Type*} (pred : History P → Prop) : PrefixObservable (fun x => ∃ n, pred (prefixOf x n))` | 无前提 |
| 11 | 1a | `prefixObservable_iff_exists_prefixPred` | `{P : Type*} (Q : InfPath P → Prop) : PrefixObservable Q ↔ ∃ pred : History P → Prop, ∀ x, Q x ↔ ∃ n, pred (prefixOf x n)` | 无前提 |
| 12 | 1a | `prefixObservable_confirmed_value` | `{P V : Type*} (readout : History P → V) (v : V) : PrefixObservable (fun x => ∃ n, Confirmed readout (prefixOf x n) ∧ readout (prefixOf x n) = v)` | 无前提 |
| 13 | 1b | `eventuallyStable_iff_exists_tail` | `{P V : Type*} (readout : History P → V) (x : InfPath P) : EventuallyStable readout x ↔ ∃ n, ∀ m, n ≤ m → readout (prefixOf x m) = readout (prefixOf x n)` | 无前提 |
| 14 | 1b | `eventuallyStable_iff_limitStable` | `{P V : Type*} (readout : History P → V) (x : InfPath P) : EventuallyStable readout x ↔ LimitStable readout x` | 无前提 |
| 15 | 1b | `eventuallyStable_of_confirmed_prefix` | `{P V : Type*} {readout : History P → V} {x : InfPath P} {n : Nat} (hc : Confirmed readout (prefixOf x n)) : EventuallyStable readout x` | `wit_confirmed_and_delayedCausal_premises` |
| 16 | 1b | `eventuallyStable_of_delayedCausal` | `{P V : Type*} {f : History P → Nat → V} {k : Nat} (hd : DelayedCausal f k) (x : InfPath P) (i : Nat) : EventuallyStable (fun h => f h i) x` | `wit_confirmed_and_delayedCausal_premises` |
| 17 | 1b | `eventuallyStable_comp` | `{P V W : Type*} {readout : History P → V} (g : V → W) {x : InfPath P} (hs : EventuallyStable readout x) : EventuallyStable (fun h => g (readout h)) x` | `wit_eventuallyStable_not_prefixObservable_and_not_confirmed` |
| 18 | 1b | `eventuallyStable_const` | `{P V : Type*} (v : V) (x : InfPath P) : EventuallyStable (fun _ : History P => v) x` | 无前提 |
| 19 | 2 | `decompExistsSpec_all_rules` | `{P : Type u} [LinearOrder P] (rule : BlockRule.{u}) (dir : CoarseDirPolicy) (extractBase : History P → AltSeq P) : DecompExistsSpec rule dir extractBase` | 无前提（另附 `wit_decompExistsSpec_badNoLawsRule`） |
| 20 | 3c | `weakSafety_of_unbounded_of_immediate_registration` | `{P : Type u} [LinearOrder P] (rule : BlockRule.{u}) (readStage : StageReader P rule) (buyNow : Decomposition P → Prop) (hnoBot : ∀ p : P, ∃ q : P, q < p) (hreg : ∀ x depth t z, z ∈ (readStage depth (prefixOf x (t + 1))).val.ledger.centers → z.c.source.last ≤ t → z ∈ (readStage depth (prefixOf x (z.c.source.last + 1))).val.ledger.centers) : UnboundedWeakSafetySpec rule readStage buyNow → WeakSafetySpec rule readStage buyNow` | `wit_immediate_registration_premises` |
| 21 | 4a | `boundedTerminationSpec_mono_bound` | `{P : Type u} [LinearOrder P] {Id : Type*} {rule : BlockRule.{u}} {readStage : StageReader P rule} {live : InfPath P → Prop} {b₁ b₂ : Nat} {pending complete promoted : Id → Decomposition P → Prop} (hle : b₁ ≤ b₂) (h : BoundedTerminationSpec rule readStage live b₁ pending complete promoted) : BoundedTerminationSpec rule readStage live b₂ pending complete promoted` | `wit_carryNine_uniform_bound_one` |
| 22 | 4a | `boundedTerminationPerLayer_mono_bound` | `{P : Type u} [LinearOrder P] {Id : Type*} {rule : BlockRule.{u}} {readStage : StageReader P rule} {live : InfPath P → Prop} {f g : Nat → Nat} {pending complete promoted : Id → Decomposition P → Prop} (hle : ∀ d, f d ≤ g d) (h : BoundedTerminationPerLayer rule readStage live f pending complete promoted) : BoundedTerminationPerLayer rule readStage live g pending complete promoted` | `wit_carryNine_perLayer_true_uniform_false` |
| 23 | 4a | `exists_uniform_iff_exists_bounded_perLayer` | `{P : Type u} [LinearOrder P] {Id : Type*} (rule : BlockRule.{u}) (readStage : StageReader P rule) (live : InfPath P → Prop) (pending complete promoted : Id → Decomposition P → Prop) : (∃ bound : Nat, BoundedTerminationSpec rule readStage live bound pending complete promoted) ↔ (∃ boundFn : Nat → Nat, (∃ B : Nat, ∀ d, boundFn d ≤ B) ∧ BoundedTerminationPerLayer rule readStage live boundFn pending complete promoted)` | 无前提 |
| 24 | 4a | `not_boundedTerminationSpec_zero` | `{P : Type u} [LinearOrder P] {Id : Type*} (rule : BlockRule.{u}) (readStage : StageReader P rule) (live : InfPath P → Prop) (pending complete promoted : Id → Decomposition P → Prop) (hinh : ∃ x n depth id, live x ∧ pending id (readStage depth (prefixOf x n)).val) : ¬ BoundedTerminationSpec rule readStage live 0 pending complete promoted` | `wit_carryNine_perLayer_true_uniform_false` |
| 25 | 4b | `not_uniform_boundedTermination_of_minThree_tower` | `{P : Type u} [LinearOrder P] {Id : Type*} (rule : BlockRule.{u}) (dir : CoarseDirPolicy) (extractBase : History P → AltSeq P) (towerOf : (h : History P) → LevelTower rule dir (extractBase h)) (readStage : StageReader P rule) (live : InfPath P → Prop) (pending complete promoted : Id → Decomposition P → Prop) (hmin : MinThree rule) (hlen : ∀ h, (extractBase h).items.length ≤ h.length) (hvalid : ∀ h, ValidDecomp (towerOf h) = true) (hcomp : ∀ h depth id, 0 < depth → complete id (readStage depth h).val → ∃ row, (towerOf h).partition.rows[depth - 1]? = some row ∧ blocksOf row ≠ []) (hprom : ∀ h depth id, 0 < depth → promoted id (readStage depth h).val → ∃ row, (towerOf h).partition.rows[depth - 1]? = some row ∧ blocksOf row ≠ []) (hpend : ∃ x, live x ∧ ∀ k, ∃ depth id, k ≤ depth ∧ pending id (readStage depth (prefixOf x 0)).val) : ∀ B : Nat, ¬ BoundedTerminationSpec rule readStage live B pending complete promoted` | `wit_minThree_tower_premises` |

### B. `Fm50Witnesses.lean`（命名空间 `ChanTest.LivenessWitnesses`，共 12 条公开见证）

| # | 对应票面项 | 见证名 | 作用与结论摘要 |
|---|---|---|---|
| 1 | 1a | `wit_prefixOf_basic` | 在 `altBoolPath` 上内核核验 `prefixOf` 长度、具体表与 `IsPrefix`，并满足 `prefixOf_isPrefix_of_le`、`prefixOf_eq_of_le` 前提 |
| 2 | 1a | `wit_prefixObservable_open_and_complement_fails` | 证「存在时刻取 `true`」满足 `PrefixObservable`，其补集「全零」不满足 `PrefixObservable` |
| 3 | 1a | `wit_prefixObservable_countable_inter_fails` | 证逐点条件 `x k = false` 均满足 `PrefixObservable`，但其可数交不满足 `PrefixObservable` |
| 4 | 1b | `wit_eventuallyStable_not_prefixObservable_and_not_confirmed` | 用末项读数器 `lastBoolReadout` 分离 `EventuallyStable` 与 `PrefixObservable`、`Confirmed` |
| 5 | 1b | `wit_confirmed_and_delayedCausal_premises` | 给 `headBoolReadout` 的 `Confirmed` 与 `indexBoolReadout` 的 `DelayedCausal 0` 实例 |
| 6 | 2 | `wit_decompExistsSpec_badNoLawsRule` | 违反接口律的 `badNoLawsRule` 在 1 段基底上以单行塔 `[0, 1]` 满足 `ValidDecomp = true` 与首块进展条件 |
| 7 | 3c | `wit_wsCenter_props` | 内核校验 `wsCenter` 核心 `[6, 8]` 与第三段跨度 `[2, 3]` |
| 8 | 3c | `wit_unboundedWeakSafety_without_weakSafety` | 在 `carryDefault` 与延迟登记读层器上实现全路径规格级分离：`UnboundedWeakSafetySpec ∧ ¬ WeakSafetySpec` |
| 9 | 3c | `wit_immediate_registration_premises` | 在 `Int` 与 `immediateWsReader` 上同时满足 `weakSafety_of_unbounded_of_immediate_registration` 的全部前提与结论 |
| 10 | 4a/4b | `wit_carryNine_perLayer_true_uniform_false` | 在真实主干规则 `carryDefault` 与 `carryGeomClock` 上证按层界 `3 ^ k` 成立而任意共用界 `B` 均失败 |
| 11 | 4a | `wit_carryNine_uniform_bound_one` | 在 `carryDefault` 与 `carryClockOne` 上证共用界 `1` 成立（满足单调性前提） |
| 12 | 4b | `wit_minThree_tower_premises` | 在 `carryDefault` 与真实非空单行塔 `bPosCarryTower` 上同时满足 `not_uniform_boundedTermination_of_minThree_tower` 的全部六项前提 |

## 六、形状未定的项

1. **第 5 项（B-37 实际终结层）**：
   * 缺 `Chan/Defs/` 中的「同级监控对象」接口（把 `Center` / `Decomposition` / `StageReader` 绑定到同级次级震荡流、`count ≤ 9` 监控窗口与 `count > 9` 升级切换）。
   * 缺 `Chan/Defs/` 中的「实际终结次级震荡读取器」接口（把 `Center.thirdAt` 映射到诱导终结中点 `Zn` 的次级震荡区间）。
   * 仅字面层与边界模型层的 6 条定理已全部入库 `Chan.Audit.Math.Fm84B37`。
2. **第 6 项（稠密性，总计划第 5.2 节延伸目标，不阻塞关票）**：
   * 缺 `InfPath P` 上的拓扑结构或柱集稠密性定义（`Chan/Defs/Limits/Liveness.lean` 未导入 `Mathlib.Topology.*` 或 `PiNat`）。
   * 缺票面或正本所指的具体待证目标子集（例如是「最终稳定路径的集合」在某类读数器下稠密，还是「可数个稠密柱集可观测性质的交非空/稠密」一类 Baire 纲性质）。

## 七、观察

1. **按陈述内容逐项对照避免了两类误判**：第 3 项的 `weakSafety_imp_unbounded` 与 `weakSafety_exit_in_third_leg` 已在 `Chan.Proofs.DivergenceCloseout` 宇宙多态入库且完全覆盖，而第 4 项的 T1/T2/T3 规格与多数关系已在 `Chan.Proofs.DivergenceLimitsBoundedTerm` 入库，但两项各自仍有真实的细粒度缺口（第 3 项缺全路径级 `UnboundedWeakSafetySpec ∧ ¬ WeakSafetySpec` 分离与反方向等价条件；第 4 项缺真实主干规则上的反例与接通 FM-21 `ThreeFold` 指数深度界的一般否证）。
2. **第 2 项的「单行单块」平凡性**：下游反例先行或审阅时无需为 `decompExistsSpec_all_rules` 补 `InterfaceLaws` 或 `MinThree` 前件；只要按 `BlockRule.ends` 抽取首候选 `(j, sc)`，1 行 `[0, j]` 塔在无任何规则律的前提下即可通过 `realize` 与 `ValidDecomp`。若后续需要刻画「非退化完整分解存在」，应另立新规格而不修改受锁的 `DecompExistsSpec`。
3. **两份文件均已独立过基线类型检查与公理核查**：`Fm50Witnesses.lean` 不依赖 `Fm50Stmts.lean`，两份文件在 `93e86d55` 上以 `-D autoImplicit=false -D relaxedAutoImplicit=false -D linter.unusedVariables=true` 分别通过 `lake env lean`（`Fm50Stmts.lean` 仅报告预期的 25 条 `sorry` 警告；`Fm50Witnesses.lean` 零错误零警告；`#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`）。

## 八、交付文件校验摘要（SHA-256）

| 文件 | SHA-256 | 公开定理数 | 检查日志 |
|---|---|---|---|
| `Fm50Stmts.lean` | `471885c7748ec95c202bd2d360e9806054bd822a179f5a1ed51332ee855a13fd` | 25（全 `sorry` 目标） | `typecheck_stmts.log` |
| `Fm50Witnesses.lean` | `6184a763653a6260c2044726c84ab01d77afbb82e62a9035491dd50e4646fd67` | 12（零 `sorry`、零警告） | `typecheck_witnesses.log`、`witness_axioms.log` |
