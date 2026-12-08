# FM-32（#2670，M12 笔）陈述起草报告

- 仓库：`Newchanlun/NewChanlun`
- 票号：`#2670`（FM-32，M12 笔）
- 主干基线：`93e86d558563463f1765b880ae1eb91b454ee6b6`
- 任务书提交：`568cfe455f9fe200c828469bcff4989b3d5a9b6d`（`pack/w4-stmts/briefs/DRAFT-FM-32.md`，SHA-256 `14a3a778e162529d4e4f3bb7ff426cb34526d606bf1ff6b568aae183b7189a7c`，核对一致）
- 工具链：Lean 4.36.0（通过 OrbStack 中 `scripts/fm_env.sh` 解析，依赖金源 `golden-packages-v4.36.0` 只读挂载，未改动金源与主检出）

## 一、环境与磁盘记录（`df -h`）

### Mac 宿主 `df -h`（开工前实测）

```text
Filesystem            Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s1s1       926Gi    15Gi    59Gi    21%    459k  614M    0%   /
/dev/disk3s5         926Gi   823Gi    59Gi    94%     16M  614M    0%   /System/Volumes/Data
/dev/disk7s1         931Gi   905Gi    26Gi    98%     13M  272M    0%   /Volumes/AgentStorage
OrbStack:/OrbStack   113Gi    58Gi    56Gi    51%       0     0     -   /Users/silencehan/OrbStack
```

### OrbStack Linux `df -h`（开工前实测）

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       114G   58G   56G  51% /
mac             927G  868G   59G  94% /mnt/mac
```

## 二、逐项对照主干表

以下按票 `#2670`「待证清单」全部 8 项逐句拆分，直接核对基线 `93e86d558563463f1765b880ae1eb91b454ee6b6` 上 `formal_math/` 的定理陈述正文。

| 票面项与子句 | 状态 | 主干已有声明（全限定名、文件与行号） | 覆盖度与差距说明 | 本次处置 |
|---|---|---|---|---|
| **1. 解析输出满足 `ValidPenDecomp`** | 已有（完全覆盖） | `Chan.Proofs.PenInvariantsDecomp.inv1_validPenDecomp`（`Chan/Proofs/PenInvariantsDecomp.lean:121`）；`inv1_validPenDecompOld`（`:135`）；`Chan.Proofs.PenBridge.parsePens_length_eq`（`Chan/Proofs/PenBridge.lean:593`）、`parsePens_isChain_links`（`:143`）、`parsePens_advances`（`:581`） | `inv1_validPenDecomp` 对任意 `[LinearOrder P]`、`r`、`bars`、`tie` 无额外前提证出 `ValidPenDecomp r bars (penPivots r bars tie)`；`PenBridge` 证出 `connectPivots` 在 `penPivots` 上永不截断且首尾相接、顺向推进。完全覆盖。 | 不重写陈述，仅在此引用。 |
| **2. 已完成的笔不被延拓改写（前缀稳定性）** | 缺 | 仅测试回归 `ChanTest.Fm10dBaseRegressionsB.tieDropEarlierOscillates_prefix_stability`（`ChanTest/Fm10dBaseRegressionsB.lean:24`）等个别样本 | 无「已完成笔」的现行口径界定，无无条件反例定理，也无条件前缀稳定定理。经小模型实算：在一般无包含输入（含 `klineNormalize` 输出）上，即便取「去掉末一笔」（`parsePens.dropLast`）或限定在线状态处于 `.extending`/`.forming`，延拓仍可触发深层回溯将全部笔抹除归零；即便延拓价格不突破前缀最高最低价，仍可改写 `dropLast`。但在全相邻成笔子类（`fm32AllAdjValid`）上成立前缀稳定。 | 新增 5 条一般陈述（2 条无条件否定 + 3 条全相邻成笔正向定理）与 3 条具体见证。 |
| **3a. 在线四态与编码、可达性、空值判据** | 已有（完全覆盖） | `Chan.Proofs.PenStateMachine.state_cases`（`Chan/Proofs/PenStateMachine.lean:259`）、`code_injective`（`:236`）、`code_mem`（`:241`）、`code_surjective_on`（`:247`）、`state_reachable`（`:266`）、`state_persists`（`:279`）；`Chan.Proofs.PenInvariantsState.item7_penOnlineState_none_equiv`（`Chan/Proofs/PenInvariantsState.lean:78`）；`Chan.Audit.Math.MainlinePenRefutations.refute_b7_penOnlineStateAlwaysSomeLiteral`（`Chan/Audit/Math/MainlinePenRefutations.lean:254`） | 完整覆盖四态枚举、二元编码双射、四态可达、`none` 等价于无局部分型、有值后追加无包含 K 线持久有值。 | 不重写陈述，仅在此引用。 |
| **3b. 在线四态转移（含允许表、规范化排除与反例）** | 已有（完全覆盖） | `Chan.Proofs.PenStateMachine.transition_allowed091`（`:299`）、`transition_from_up_extending`（`:420`）、`transition_from_down_extending`（`:430`）、`transition_realized`（`:440`）、四条 `transition_from_*_normalized`（`:8287`, `:8306`, `:8325`, `:8344`）；`ChanTest.PenStateMachineWitnesses`（3 条见证）；`ChanTest.PenTransitionCounterexamples`（6 条反例，含非规范化 4 条与原始时钟 2 条） | 合并时钟下 16 种单步转移已全部定案：10 种允许表转移有实现与充分条件，2 种延伸直跳反向延伸有见证，4 种落入反向构造在规范化输入上已被排除并在非规范化输入上证伪，原始时钟下延伸直跳反向构造也已有反例。 | 不重写陈述，仅在此引用。 |
| **4. 分型边沿规则只是成笔的必要条件** | 缺 | 仅字面层 `Chan.Audit.Math.LiteralRefutations.refute_b36_standAboveEdgeEnsuresPenBeforeFailureLiteral`（`Chan/Audit/Math/LiteralRefutations.lean:295`） | 主干仅在独立字面结构 `KBar` 上否定了充分性，未触及主干 `Chan.Defs.Base.fractalEdge`、`ValidPenPair`、`parsePens`。逐项核查主干定义后发现关键口径差：`fractalEdge` 含左翼，当 `r.requireDisjointFractal = false`（老笔/新笔/六单位默认）时，左翼极值可高于对端极值，越过 `fractalEdge` 甚至**不是**必要条件（仅中心与右翼被约束）；仅在 `r.requireDisjointFractal = true` 时，越过 `fractalEdge` 才是必要条件，且在两种开关下均非充分条件。 | 新增 2 条一般陈述（分型不相交开关下的边沿必要性、无开关下的中心与右翼边界）与 2 条具体见证（无开关非必要 + 紧右翼 + 开关正例；全规则非充分）。 |
| **5a. 三条笔规则两两分离的见证** | 部分已有 | `Chan.Audit.Separation.PenRuleSeparation.mainline_old_new_pen`（`Chan/Audit/Separation/PenRuleSeparation.lean:28`）与 `plan_p1_2_merged_six_new_not_old`（`:68`） | 主干仅在 `Chan.Audit.Separation` 给出「新笔 1 笔、老笔 0 笔、六单位 0 笔」的单方向见证，缺少 `oldPenRule` 与 `sixBarPenRule` 之间的双向分离见证，也缺少三规则间单向蕴含关系与总笔数非单调见证（`old > new`、`six > new`）。 | 新增 2 条单向包含一般陈述（`sixBar → new` 无条件、`old → new` 归并输入）与 3 条见证（三规则两两全分离、非归并 `old` 不推 `new`、归并上 `old > new` 与 `six > new`）。 |
| **5b. 同一序列在老笔与新笔下划分不同的最小例** | 部分已有 | `PenRuleSeparation.mainline_old_new_pen` 的 7 根原始（6 根合并）序列 | 主干仅有该 7 根正例，但未证明「原始长度 ≤ 6 根或合并长度 ≤ 5 根不可能区分老笔与新笔」的最小性下界（亦无六单位原始长度 ≤ 7 根恒空下界）。 | 新增 3 条最小长度下界一般陈述（合并 ≤ 5 全空、原始 ≤ 6 老新恒空、原始 ≤ 7 六单位恒空）与 1 条边界紧性见证。 |
| **6. 不存在只看当前 K 线就能判定笔端点的函数** | 缺 | 主干无同类定理 | 无只读单根 `MergedBar`/`Bar` 不可判定笔端点的定理，也未区分 `penPivots`（仅需 `[Nontrivial P]`）与 `parsePens` 真实成笔端点（当 `requireDisjointFractal = true` 时在 `Fin 2` 上笔表恒空，需 4 价 `fm32HasFourOrdered P`）。 | 新增 3 条一般陈述（合并列 `penPivots`、原始列 `penPivots`、合并列 `parsePens` 终点）与 1 条双历史同根见证。 |
| **7. 最小确认延迟读数（三类读数 × 合并/原始两类历史）** | 缺 | 主干仅有 FM-30 归并延迟（`KlineBasicsDelay.lean`、`KlineBasicsSettled.lean`）与 FM-31 分型延迟（`FractalBasics.lean`），无 M12 笔延迟定理 | 参照 FM-31 教训逐一排除三类定义假象（起初不存在、计数只增不减、下标错轴）后实算发现：笔解析具有全局非局部回溯，即便去掉末一笔并按终点合并中心或原始末端对齐，全部三类读数在合并与原始两类历史上**无条件延迟均真正无界**（前缀已存在且非零，延拓后被抹除归 `none`/`0`）；但在全相邻成笔子类（`fm32AllAdjValid` / `fm32RawAllAdjValid` / `fm32RawSettledAllAdjValid`）上具有**精确最小确认延迟 `k = 1`**（`k = 0` 有反例）。 | 新增 21 条一般陈述（13 条无条件延迟无界 + 6 条全相邻成笔延迟 1 定理 + 2 条端窗确认定理）与 3 条见证（无界全读数、延迟 0 反例与端窗核验、原始列右翼改写对比）。 |
| **8a. 无条件声明式唯一性的反例** | 已有（完全覆盖） | `Chan.Audit.Math.MainlinePenRefutations.w7c_two_valid_pen_decomps`（`:107`）、`f6_sameStart_two_valid_pen_decomps`（`:134`）、`refute_b7_penDecompUniqueLiteral`（`:170`）、`refute_b7_penDecompUniqueLiteral_by_f6`（`:181`）；`ChanTest.Closeout2321Regressions.w7c_parsePens_nonunique_saturated`（`:186`） | 主干已分别在首端不同（W7c）与同首端（F6）上给出无条件声明式唯一性的内核否定证明。 | 不重复立无条件否证定理，在此引用。 |
| **8b. 带前提的声明式唯一性（限两轮封闸）** | 已有核心 + 两轮弱化均否证 | `Chan.Proofs.PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule`（`Chan/Proofs/PenInvariantsUniqueness.lean:1011`），以及 `item5_tu12_unique_decomp`（`:1116`）、`item6_r10_unique_decomp_disjoint`（`:1132`） | 主干已证明强前提「无包含 + 全相邻局部分型两两满足 `ValidPenPair`」下的声明式唯一性。两轮穷举检验更弱前提候选（详见第四节）均遭具体反例击穿，包括「无包含 + 无等值平局 + 同首端 + 同尾端 + 同长度 + 至多一处相邻不成笔」这一极强弱化候选。照总计划两轮封闸规则，不再新增更弱条件唯一性陈述，保留主干 `tu12_r10_unique_decomp_any_rule` 与算法确定性。 | 新增 1 条尖锐反例见证 `fm32_witness_uniqueness_same_head_last_no_tie`。 |

## 三、新增一般陈述清单（`Fm32Stmts.lean`，命名空间 `Chan.Proofs.PenBasics`）

共 **36 条一般陈述**（另含 22 个辅助定义/缩写，总计 58 个公开声明，与主干零重名）。全部已通过基线 `lake env lean Chan/Proofs/PenBasics.lean` 与 `lake build Chan.Proofs.PenBasics` 类型检查，零报错、零未使用变量警告、零禁用构造。

### 辅助定义概览

- 价格序链：`fm32HasFourOrdered`、`fm32HasSixOrdered`
- 全相邻成笔子类：`fm32AllAdjValid`、`fm32RawAllAdjValid`、`fm32RawSettledAllAdjValid`
- 第 `j` 笔读数：`fm32MergedPenAt`、`fm32MergedSettledPenAt`、`fm32RawPenAt`、`fm32RawSettledPenAt`
- 笔数读数：`fm32MergedPenCount`、`fm32MergedPenCountUpTo`、`fm32MergedSettledPenCountUpTo`、`fm32RawPenCount`、`fm32RawPenCountUpToEnd`、`fm32RawSettledPenCountUpToEnd`
- 端点笔读数：`fm32MergedPenEndingAt`、`fm32MergedSettledPenEndingAt`、`fm32MergedSettledPenStartingAt`、`fm32MergedHasPivotAt`、`fm32RawSettledPenEndingAtEnd`、`fm32RawSettledPenAtRightEnd`、`fm32RawHasPivotAtEnd`

### 36 条一般陈述逐条列表

| 序号 | 对应票面项 | 定理名与完整签名 | 写前实算/穷举结果 | 前提可满足见证（`Fm32Witnesses.lean`） |
|---|---|---|---|---|
| 1 | 第 2 项 | `fm32_merged_dropLast_not_prefix_stable (h6 : fm32HasSixOrdered P) (r : PenRule) (tie : PenTiePolicy) : ∃ h tail : History (MergedBar P), IsInclusionFree (h ++ tail) ∧ (parsePens r h tie).dropLast ≠ [] ∧ parsePens r (h ++ tail) tie = [] ∧ ¬ ((parsePens r h tie).dropLast <+: parsePens r (h ++ tail) tie)` | `exp_general_erasure.py` 实测 8 种规则（含 `requireDisjointFractal=true` 与 `⟨0,0,true⟩`、`⟨10,12,true⟩`）× 双破平均全归零 | `fm32_witness_nat_ordered_chains`、`fm32_witness_dropLast_erased_all_rules` |
| 2 | 第 2 项 | `fm32_raw_dropLast_not_prefix_stable (h6 : fm32HasSixOrdered P) (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) : ∃ h tail : History (Bar P), (parsePens r (klineNormalize policy h) tie).dropLast ≠ [] ∧ parsePens r (klineNormalize policy (h ++ tail)) tie = [] ∧ ¬ ((parsePens r (klineNormalize policy h) tie).dropLast <+: parsePens r (klineNormalize policy (h ++ tail)) tie)` | 同上，双初始包含方向均归零 | `fm32_witness_nat_ordered_chains`、`fm32_witness_dropLast_erased_all_rules` |
| 3 | 第 2 项 | `fm32_merged_allAdj_append_prefix (r : PenRule) (tie : PenTiePolicy) (xs ys : History (MergedBar P)) (hvalid : fm32AllAdjValid r (xs ++ ys)) : penPivots r xs tie <+: penPivots r (xs ++ ys) tie ∧ parsePens r xs tie <+: parsePens r (xs ++ ys) tie` | `exp_item7_and_2_verify.py` 868 组归并例 + 42 组松散字段 `MergedBar` 全通过 | `fm32_witness_allAdj_prefix_satisfiable` |
| 4 | 第 2 项 | `fm32_raw_allAdj_dropLast_append_prefix (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (xs ys : History (Bar P)) (hvalid : fm32RawAllAdjValid policy r (xs ++ ys)) : (parsePens r (klineNormalize policy xs) tie).dropLast <+: parsePens r (klineNormalize policy (xs ++ ys)) tie` | `exp_item7_and_2_verify.py` 868 组全通过；同时 `W3b` 证实不去 `dropLast` 时末笔右翼可被包含改写 | `fm32_witness_allAdj_prefix_satisfiable`、`fm32_witness_raw_full_pen_rewrites_at_right_wing` |
| 5 | 第 2 项 | `fm32_raw_settled_allAdj_append_prefix (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (xs ys : History (Bar P)) (hvalid : fm32RawSettledAllAdjValid policy r (xs ++ ys)) : parsePens r (klineNormalize policy xs).dropLast tie <+: parsePens r (klineNormalize policy (xs ++ ys)).dropLast tie` | `exp_item7_and_2_verify.py` 2466 组全通过 | `fm32_witness_allAdj_prefix_satisfiable` |
| 6 | 第 4 项 | `fm32_disjoint_validPenPair_crosses_fractalEdge (r : PenRule) (bars : List (MergedBar P)) (a b : LocalFractal P) (hdisj : r.requireDisjointFractal = true) (hvp : ValidPenPair r bars a b) : (a.kind = .bottom → fractalEdge a < b.extreme ∧ a.extreme < fractalEdge b) ∧ (a.kind = .top → b.extreme < fractalEdge a ∧ fractalEdge b < a.extreme)` | `exp_item7_and_2_verify.py` 1839 对全通过（0 违例） | `fm32_witness_fractalEdge_not_necessary_without_disjoint` |
| 7 | 第 4 项 | `fm32_validPenPair_crosses_right_wing (r : PenRule) (bars : List (MergedBar P)) (a b : LocalFractal P) (ha : a ∈ scanLocalFractals bars) (hvp : ValidPenPair r bars a b) : (a.kind = .bottom → a.middle.range.hi < b.extreme ∧ a.right.range.hi ≤ b.extreme) ∧ (a.kind = .top → b.extreme < a.middle.range.lo ∧ b.extreme ≤ a.right.range.lo)` | 实测 `rightWingTightRaw` 取到等号 `a.right.range.hi = b.extreme`，故 `≤` 为紧界 | `fm32_witness_fractalEdge_not_necessary_without_disjoint` |
| 8 | 第 5 项 | `fm32_validPenPair_sixBar_imp_new (bars : List (MergedBar P)) (a b : LocalFractal P) (h : ValidPenPair sixBarPenRule bars a b) : ValidPenPair newPenRule bars a b` | `exp_item7_and_2_verify.py` 实测全通过（直接来自 `3 ≤ 4`） | `fm32_witness_three_rules_pairwise_separation`、`fm32_witness_allAdj_prefix_satisfiable` |
| 9 | 第 5 项 | `fm32_validPenPair_old_imp_new_normalized (policy : InitIncludePolicy) (raw : List (Bar P)) (a b : LocalFractal P) (ha : a ∈ scanLocalFractals (klineNormalize policy raw)) (hb : b ∈ scanLocalFractals (klineNormalize policy raw)) (h : ValidPenPair oldPenRule (klineNormalize policy raw) a b) : ValidPenPair newPenRule (klineNormalize policy raw) a b` | `exp_item7_and_2_verify.py` 5508 对全通过；非归并列有反例 | `fm32_witness_three_rules_pairwise_separation`、`fm32_witness_allAdj_prefix_satisfiable` |
| 10 | 第 5 项 | `fm32_parsePens_eq_nil_of_merged_len_le_five (r : PenRule) (tie : PenTiePolicy) (bars : List (MergedBar P)) (hlen : bars.length ≤ 5) : parsePens r bars tie = []` | 由 `a.first + 3 ≤ b.first` 与 `b.first + 2 < bars.length` 必导出 `bars.length ≥ 6` | `fm32_witness_min_len_bounds_satisfiable` |
| 11 | 第 5 项 | `fm32_old_new_eq_of_raw_len_le_six (policy : InitIncludePolicy) (tie : PenTiePolicy) (raw : List (Bar P)) (hlen : raw.length ≤ 6) : parsePens oldPenRule (klineNormalize policy raw) tie = [] ∧ parsePens newPenRule (klineNormalize policy raw) tie = []` | `a.extremeAt ≥ 1` 且 `b.extremeAt ≤ raw.length - 2`，新老笔均需 `raw.length ≥ 7` | `fm32_witness_min_len_bounds_satisfiable` |
| 12 | 第 5 项 | `fm32_sixBar_eq_nil_of_raw_len_le_seven (policy : InitIncludePolicy) (tie : PenTiePolicy) (raw : List (Bar P)) (hlen : raw.length ≤ 7) : parsePens sixBarPenRule (klineNormalize policy raw) tie = []` | `minRawSpan = 4` 要求 `b.extremeAt - a.extremeAt ≥ 5`，需 `raw.length ≥ 8` | `fm32_witness_min_len_bounds_satisfiable` |
| 13 | 第 6 项 | `fm32_no_single_merged_bar_pivot_decider [Nontrivial P] (r : PenRule) (tie : PenTiePolicy) : ¬ ∃ g : MergedBar P → Bool, ∀ (h : History (MergedBar P)) (i : Nat) (hi : i < h.length), IsInclusionFree h → g h[i] = fm32MergedHasPivotAt r tie h i` | `[1, 0]` 与 `[1, 0, 1]` 在下标 1 同根而结果相反 | `fm32_witness_single_bar_not_sufficient` |
| 14 | 第 6 项 | `fm32_no_single_raw_bar_pivot_decider [Nontrivial P] (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) : ¬ ∃ g : Bar P → Bool, ∀ (h : History (Bar P)) (i : Nat) (hi : i < h.length), g h[i] = fm32RawHasPivotAtEnd policy r tie h i` | 同上（无包含原根列） | `fm32_witness_single_bar_not_sufficient` |
| 15 | 第 6 项 | `fm32_no_single_merged_bar_pen_endpoint_decider (h4 : fm32HasFourOrdered P) (r : PenRule) (tie : PenTiePolicy) : ¬ ∃ g : MergedBar P → Bool, ∀ (h : History (MergedBar P)) (i : Nat) (hi : i < h.length), IsInclusionFree h → g h[i] = (fm32MergedPenEndingAt r tie h i).isSome` | 4 价满足 `requireDisjointFractal=true` 成笔，`take 7` 与 `take 8` 在下标 6 同根而结果相反 | `fm32_witness_nat_ordered_chains`、`fm32_witness_single_bar_not_sufficient` |
| 16 | 第 7 项（第 `j` 笔，合并） | `fm32_merged_penAt_unbounded (h6 : fm32HasSixOrdered P) (r : PenRule) (tie : PenTiePolicy) (k : Nat) : ¬ DelayedCausal (fm32MergedPenAt (P := P) r tie) k` | `exp_exact_dc_cex.py` 8 种规则 × 4 个 `k` × 双破平全通过 | `fm32_witness_nat_ordered_chains`、`fm32_witness_delay_unbounded_all_readouts` |
| 17 | 第 7 项（去末笔第 `j` 笔，合并） | `fm32_merged_settledPenAt_unbounded (h6 : fm32HasSixOrdered P) (r : PenRule) (tie : PenTiePolicy) (k : Nat) : ¬ DelayedCausal (fm32MergedSettledPenAt (P := P) r tie) k` | 同上，前缀已非空且延拓归 `none` | 同上 |
| 18 | 第 7 项（第 `j` 笔，原始） | `fm32_raw_penAt_unbounded (h6 : fm32HasSixOrdered P) (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (k : Nat) : ¬ DelayedCausal (fm32RawPenAt (P := P) policy r tie) k` | 同上，双初始包含策略全通过 | 同上 |
| 19 | 第 7 项（去末笔第 `j` 笔，原始） | `fm32_raw_settledPenAt_unbounded (h6 : fm32HasSixOrdered P) (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (k : Nat) : ¬ DelayedCausal (fm32RawSettledPenAt (P := P) policy r tie) k` | 同上 | 同上 |
| 20 | 第 7 项（笔数，合并） | `fm32_merged_penCount_unbounded (h6 : fm32HasSixOrdered P) (r : PenRule) (tie : PenTiePolicy) (k : Nat) : ¬ DelayedCausal (fm32MergedPenCount (P := P) r tie) k` | 同上 | 同上 |
| 21 | 第 7 项（去末笔截断笔数，合并） | `fm32_merged_settledPenCountUpTo_unbounded (h6 : fm32HasSixOrdered P) (r : PenRule) (tie : PenTiePolicy) (k : Nat) : ¬ DelayedCausal (fm32MergedSettledPenCountUpTo (P := P) r tie) k` | 同上，计数由 `≥ 1` 跌回 `0`，排除只增不减假象 | 同上 |
| 22 | 第 7 项（笔数，原始） | `fm32_raw_penCount_unbounded (h6 : fm32HasSixOrdered P) (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (k : Nat) : ¬ DelayedCausal (fm32RawPenCount (P := P) policy r tie) k` | 同上 | 同上 |
| 23 | 第 7 项（去末笔截断笔数，原始） | `fm32_raw_settledPenCountUpToEnd_unbounded (h6 : fm32HasSixOrdered P) (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (k : Nat) : ¬ DelayedCausal (fm32RawSettledPenCountUpToEnd (P := P) policy r tie) k` | 同上 | 同上 |
| 24 | 第 7 项（端点笔终点，合并） | `fm32_merged_settledPenEndingAt_unbounded (h6 : fm32HasSixOrdered P) (r : PenRule) (tie : PenTiePolicy) (k : Nat) : ¬ DelayedCausal (fm32MergedSettledPenEndingAt (P := P) r tie) k` | 同上，按合并下标 `i` 对齐仍由 `some` 归 `none` | 同上 |
| 25 | 第 7 项（端点笔起点，合并） | `fm32_merged_settledPenStartingAt_unbounded (h6 : fm32HasSixOrdered P) (r : PenRule) (tie : PenTiePolicy) (k : Nat) : ¬ DelayedCausal (fm32MergedSettledPenStartingAt (P := P) r tie) k` | 同上 | 同上 |
| 26 | 第 7 项（端点存在，合并） | `fm32_merged_hasPivotAt_unbounded (h6 : fm32HasSixOrdered P) (r : PenRule) (tie : PenTiePolicy) (k : Nat) : ¬ DelayedCausal (fm32MergedHasPivotAt (P := P) r tie) k` | 同上 | 同上 |
| 27 | 第 7 项（端点笔终点，原始） | `fm32_raw_settledPenEndingAtEnd_unbounded (h6 : fm32HasSixOrdered P) (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (k : Nat) : ¬ DelayedCausal (fm32RawSettledPenEndingAtEnd (P := P) policy r tie) k` | 同上，按原始末端 `i` 对齐仍由 `some` 归 `none` | 同上 |
| 28 | 第 7 项（端点存在，原始） | `fm32_raw_hasPivotAtEnd_unbounded (h6 : fm32HasSixOrdered P) (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (k : Nat) : ¬ DelayedCausal (fm32RawHasPivotAtEnd (P := P) policy r tie) k` | 同上 | 同上 |
| 29 | 第 7 项（全相邻有限延迟，合并端点笔） | `fm32_merged_allAdj_penEndingAt_causal_one (r : PenRule) (tie : PenTiePolicy) (h : History (MergedBar P)) (i : Nat) (hvalid : fm32AllAdjValid r h) (hi : i + 1 < h.length) : fm32MergedPenEndingAt r tie (h.take (i + 1 + 1)) i = fm32MergedPenEndingAt r tie h i` | `exp_item7_and_2_verify.py` 868 + 42 组全通过 | `fm32_witness_allAdj_prefix_satisfiable`、`fm32_witness_allAdj_delay_zero_counterexample` |
| 30 | 第 7 项（全相邻有限延迟，合并笔数） | `fm32_merged_allAdj_penCountUpTo_causal_one (r : PenRule) (tie : PenTiePolicy) (h : History (MergedBar P)) (i : Nat) (hvalid : fm32AllAdjValid r h) (hi : i + 1 < h.length) : fm32MergedPenCountUpTo r tie (h.take (i + 1 + 1)) i = fm32MergedPenCountUpTo r tie h i` | 同上 | 同上 |
| 31 | 第 7 项（全相邻有限延迟，合并端点） | `fm32_merged_allAdj_hasPivotAt_causal_one (r : PenRule) (tie : PenTiePolicy) (h : History (MergedBar P)) (i : Nat) (hvalid : fm32AllAdjValid r h) (hi : i + 1 < h.length) : fm32MergedHasPivotAt r tie (h.take (i + 1 + 1)) i = fm32MergedHasPivotAt r tie h i` | 同上 | 同上 |
| 32 | 第 7 项（全相邻有限延迟，原始右翼端点笔） | `fm32_raw_allAdj_settledPenAtRightEnd_causal_one (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (h : History (Bar P)) (i : Nat) (hvalid : fm32RawSettledAllAdjValid policy r h) (hi : i + 1 < h.length) : fm32RawSettledPenAtRightEnd policy r tie (h.take (i + 1 + 1)) i = fm32RawSettledPenAtRightEnd policy r tie h i` | `exp_item7_and_2_verify.py` 2466 组全通过 | 同上 |
| 33 | 第 7 项（全相邻有限延迟，原始笔数） | `fm32_raw_allAdj_penCountUpToEnd_causal_one (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (h : History (Bar P)) (i : Nat) (hvalid : fm32RawAllAdjValid policy r h) (hi : i + 1 < h.length) : fm32RawPenCountUpToEnd policy r tie (h.take (i + 1 + 1)) i = fm32RawPenCountUpToEnd policy r tie h i` | `exp_item7_and_2_verify.py` 868 组全通过（含 `requireDisjointFractal=true`） | 同上 |
| 34 | 第 7 项（全相邻有限延迟，原始端点） | `fm32_raw_allAdj_hasPivotAtEnd_causal_one (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (h : History (Bar P)) (i : Nat) (hvalid : fm32RawAllAdjValid policy r h) (hi : i + 1 < h.length) : fm32RawHasPivotAtEnd policy r tie (h.take (i + 1 + 1)) i = fm32RawHasPivotAtEnd policy r tie h i` | 同上 | 同上 |
| 35 | 第 7 项（全相邻第 `j` 笔端窗，合并） | `fm32_merged_allAdj_penAt_end_window (r : PenRule) (tie : PenTiePolicy) (h : History (MergedBar P)) (j : Nat) (q : Pen P) (hvalid : fm32AllAdjValid r h) (hq : fm32MergedPenAt r tie h j = some q) : q.stop.pivot.center + 1 < h.length ∧ fm32MergedPenAt r tie (h.take (q.stop.pivot.center + 1)) j = none ∧ fm32MergedPenAt r tie (h.take (q.stop.pivot.center + 2)) j = some q` | `exp_end_windows.py` 100 支随机笔全通过 | `fm32_witness_allAdj_delay_zero_counterexample` |
| 36 | 第 7 项（全相邻第 `j` 笔端窗，原始） | `fm32_raw_settled_allAdj_penAt_end_window (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (h : History (Bar P)) (j : Nat) (q : Pen P) (hvalid : fm32RawSettledAllAdjValid policy r h) (hq : (parsePens r (klineNormalize policy h).dropLast tie)[j]? = some q) : q.stop.pivot.right.source.last + 1 < h.length ∧ (parsePens r (klineNormalize policy (h.take (q.stop.pivot.right.source.last + 1))).dropLast tie)[j]? = none ∧ (parsePens r (klineNormalize policy (h.take (q.stop.pivot.right.source.last + 2))).dropLast tie)[j]? = some q` | `exp_end_windows.py` 116 支随机笔全通过 | `fm32_witness_allAdj_delay_zero_counterexample` |

## 四、第 8 项两轮带前提唯一性候选与反例记录

主干 `Chan.Proofs.PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule` 已证：在「无包含 + 全相邻局部分型两两满足 `ValidPenPair`」下，`ValidPenDecomp` 与 `ValidPenDecompOld` 均有唯一解 `scanLocalFractals bars`。以下记录两轮弱化候选的实算结果（限两轮封闸）：

### 第一轮（`exp_item8_round1.log`，15000 组随机 + 15000 组跨度定向）

1. **候选 U1a**：`IsInclusionFree` + 无同性等值平局 + 固定首端（`xs.head? = ys.head?`）。
   - 结果：**击穿**。`newPenRule` 下 17 根无平局序列存在两条同首端合法分解 `[2, 8, 11]` 与 `[2, 12]`。
2. **候选 U1c**：`IsInclusionFree` + 无同性等值平局 + 固定首端极性（`xs.head?.map kind = ys.head?.map kind`）。
   - 结果：**击穿**。`oldPenRule` 下 14 根序列存在 `[6]` 与 `[8, 12]`（均底起点）。
3. **候选 U1d / U1e**：`IsInclusionFree`（+ 无等值平局）+ 所有相邻局部分型满足间距约束（但不检查 `requireDisjointFractal`）。
   - 结果：开启 `requireDisjointFractal = true` 时**击穿**（13 根序列存在 `[1, 6]` 与 `[11]`）；关闭 `requireDisjointFractal` 时，由于无包含序列上相邻局部分型之间必严格单调，间距约束直接等价于全相邻 `ValidPenPair`，不构成比 `tu12_r10_unique_decomp_any_rule` 更弱的新前提。
4. **候选 U1b**：`IsInclusionFree` + 无同性等值平局 + 同首端 + 同尾端。
   - 结果：第一轮 15000 次随机未见反例，进入第二轮对抗构造。

### 第二轮（`exp_item8_round2.log`，对抗构造）

5. **候选 U1b（加强版：再加同长度、且全列相邻分型中至多一处不满足 `ValidPenPair`）**：
   - 结果：**击穿**。20 根无包含点价序列 `[2, 0, 3, 5, 8, 10, 9, 8, 7, 5, 12, 11, 9, 8, 6, 9, 13, 17, 20, 18]` 扫出 6 个分型，极值 `(0, 10, 5, 12, 6, 20)` 两两严格相异（无平局），5 对相邻分型中仅第 3 对 `(9, 10)` 不成笔；在 `oldPenRule` 与 `newPenRule` 下，`[1, 5, 9, 18]` 与 `[1, 10, 14, 18]` 同时满足 `ValidPenDecomp`，且同首端、同尾端、同长度（3 笔）。已固化为内核见证 `ChanTest.PenBasicsWitnesses.fm32_witness_uniqueness_same_head_last_no_tie`。

**两轮封闸结论**：即便仅放宽一处相邻成笔、同时锁死无平局与首尾端点和总笔数，声明式唯一性仍不成立；除主干已证的 `tu12_r10_unique_decomp_any_rule` 外，不再新增更弱条件唯一性陈述，算法层保留 `parsePens` 确定性。

## 五、新增具体见证清单（`Fm32Witnesses.lean`，命名空间 `ChanTest.PenBasicsWitnesses`）

共 **15 条具体见证定理**（总计 42 个公开声明，与主干零重名）。全部用 `decide` / `decide +kernel` / `rfl` 证完，零 `sorry`，零禁用构造，`#print axioms` 核验全部仅依赖 `[propext]` 或 `[propext, Quot.sound]`：

1. `fm32_witness_nat_ordered_chains`：核验 `Nat` 满足 `fm32HasFourOrdered` 与 `fm32HasSixOrdered`。
2. `fm32_witness_dropLast_erased_all_rules`：第 2 项，6 价序列在 6 种规则 × 2 破平 × 2 初始策略下，前缀（含 `.extending` 与 `.forming` 两态）去掉末一笔非空，追加 3 根后整列归零。
3. `fm32_witness_dropLast_rewritten_within_bounds`：第 2 项，延拓价格严格留在前缀极值区间 `[0, 5]` 内仍改写 `parsePens.dropLast`。
4. `fm32_witness_allAdj_prefix_satisfiable`：第 2/7 项，18 根三笔全相邻成笔序列在 6 规则 × 2 破平 × 2 初始策略下满足全部全相邻前提与前缀稳定。
5. `fm32_witness_fractalEdge_not_necessary_without_disjoint`：第 4 项，无不相交开关时老笔/新笔/六单位成笔却未触及 `fractalEdge`，开启开关后拒绝；并给右翼等号紧例与开关正例。
6. `fm32_witness_fractalEdge_not_sufficient`：第 4 项，严格站住 `fractalEdge` 之上（单调续涨与随后破底两例）在全部 6 规则下均得 0 笔。
7. `fm32_witness_three_rules_pairwise_separation`：第 5 项，三条最小归并序列（7/7/8 根）在双初始策略 × 双破平下实现 `oldPenRule`/`newPenRule`/`sixBarPenRule` 两两全分离，同时给老新最小例。
8. `fm32_witness_min_len_bounds_satisfiable`：第 5 项，合并长 5、原始长 6、原始长 7 边界直接验证各下界前提与紧性。
9. `fm32_witness_old_not_imp_new_unnormalized`：第 5 项，脱离归并来源约束时 `ValidPenPair oldPenRule` 不推 `ValidPenPair newPenRule`。
10. `fm32_witness_old_and_six_more_pens_than_new`：第 5 项，同一归并序列上 `oldPenRule`（14 根）与 `sixBarPenRule`（15 根）各自比 `newPenRule` 多产出一笔。
11. `fm32_witness_single_bar_not_sufficient`：第 6 项，同根单 K 线在两条无包含历史中分型端点与成笔终点判定均相反。
12. `fm32_witness_delay_unbounded_all_readouts`：第 7 项，6 规则 × 2 破平 × 2 初始策略下，三类读数（含去末一笔与坐标对齐）在合并与原始历史上均由非空/非零退回 `none`/`0`/`false`。
13. `fm32_witness_allAdj_delay_zero_counterexample`：第 7 项，全相邻成笔序列上延迟 0 在合并与原始三类读数均失败、延迟 1 相等，并核验端窗定理边界。
14. `fm32_witness_raw_full_pen_rewrites_at_right_wing`：第 7/2 项，全相邻成笔原始列末根右翼发生包含时，完整末笔对象改变而 `dropLast` 与末端读数不变。
15. `fm32_witness_uniqueness_same_head_last_no_tie`：第 8 项，20 根无平局、仅 1 处相邻失败序列在老笔与新笔下存在同首尾、同长度的两条合法 `ValidPenDecomp`。

## 六、形状未定的项

**无。** 票面全部 8 项均已定案：
- 第 1、3 项（及第 8 项主体）：主干已有完整定理覆盖，不重写陈述；
- 第 2、4、5、6、7 项：均已完成实算探索并给出经类型检查的 Lean 陈述与完整内核见证；
- 第 8 项带前提弱化探索：两轮实算均被反例击穿，按两轮封闸规则收口，增补最尖锐反例见证入库。

## 七、观察

1. **`Fin 2` 退化陷阱（反例先行提前规避）**：在仅有两个价格的 `Fin 2`（满足 `[Nontrivial (Fin 2)]`）上，所有顶极值恒为 `1`、所有底极值恒为 `0`，因此：① `betterExtreme` 恒假，在 `.preferEarlier` 下不会触发回溯抹除；② 当 `r.requireDisjointFractal = true` 时，任意底与顶的 `LocalFractal.range` 均为 `[0, 1]`，导致 `parsePens` 恒空。因此第 6 项关于 `parsePens` 真实端点的定理须给 `fm32HasFourOrdered P`，第 2/7 项关于跨任意规则抹除与无界延迟的定理须给 `fm32HasSixOrdered P`，避免仅写 `[Nontrivial P]` 时被 `Fin 2` 证伪。
2. **`fractalEdge` 的真实语义边界**：主干 `fractalEdge` 读的是三根分型整体包络的对侧端点（含左翼 `a.left`），而未开启 `requireDisjointFractal` 时 `ValidPenPair` 仅约束中心 `strictUp` 与 `[a.center, b.center]` 包络（不含 `a.left`），故左翼高企时可成笔而不越过 `fractalEdge`。将第 4 项拆成「开关开启时边沿为必要条件」与「开关关闭时仅中心与右翼受约束、左翼边沿可被绕过」两条陈述，如实反映现行受锁定义。
3. **M12 与 M10/M11 在确认延迟上的本质分野**：FM-30 与 FM-31 在排除三类定义假象并改用已落定位置后都获得了无条件的有限延迟 `k = 1`；但 M12 笔解析因 `rewindPivots` 存在全局回溯，在排除全部三类定义假象后无条件延迟依然真正无界，有限延迟 `k = 1` 仅在全相邻成笔子类上恢复。
4. **单边包含不推出总笔数单调**：尽管在 `klineNormalize` 输出上 `ValidPenPair oldPenRule → ValidPenPair newPenRule` 与 `ValidPenPair sixBarPenRule → ValidPenPair newPenRule` 恒成立，但 `parsePens` 的总笔数不随边集扩张单调，14 根与 15 根归并序列即可出现老笔或六单位比新笔多出一笔。
5. **模块导入方式**：`Fm32Stmts.lean` 对应主干位置 `Chan/Proofs/PenBasics.lean`，仅依赖 `Chan.Defs.Base.Pen` 与 `Chan.Defs.Path.History`；`Fm32Witnesses.lean` 对应 `ChanTest/PenBasicsWitnesses.lean`，通过 `public import Chan.Proofs.PenBasics` 直接引用全部 `fm32*` 读数与前提缩写。

## 八、产物与校验摘要

- `Fm32Stmts.lean` SHA-256：`188ab3f9afe31142ee614f9403f7a44bfa6fe9e55dd63935c01ecbe64253375f`
- `Fm32Witnesses.lean` SHA-256：`8946a2752a8210c38f0f33dbd5413e91ef3a4f3d6b2bf63e0fb53dbc2f3f9e11`
- 实算与审计脚本（`scripts/`）：`pen_sim.py`、`exp_items_2_4_5_7.py`、`exp_item8_and_extra.py`、`exp_item8_round2.py`、`exp_item7_and_2_verify.py`、`exp_general_erasure.py`、`exp_exact_dc_cex.py`、`exp_end_windows.py`、`exp_witnesses_prep.py`、`audit_deliverables.py`
- 实算与类型检查日志（`logs/`）：`exp_items_2_4_5_7.log`、`exp_item8_round1.log`、`exp_item8_round2.log`、`exp_item7_and_2_verify.log`、`exp_general_erasure.log`、`exp_exact_dc_cex.log`、`exp_end_windows.log`、`exp_witnesses_prep.log`、`lean_typecheck.log`、`audit_deliverables.log`、`witness_axioms.log`
