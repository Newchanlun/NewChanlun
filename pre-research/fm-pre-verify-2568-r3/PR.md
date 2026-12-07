Refs #2565

## 概述

本 PR（角色 `proof`）完成票 #2565 的第一部分：将票 #2556（背驰与极限五处未定）的研究稿五份 Lean 文件（提交 `7e30ca1fd4a182f57b778157364703ea67fe83be` 下的 `Part1ExtremeRef.lean`、`Part2InternalBranch.lean`、`Part3NestedRightEnd.lean`、`Part4BoundedTerm.lean`、`Part5SmallToBig.lean`，共 80 条公开定理与见证、36 条私有引理）与独审补证三份 Lean 文件（提交 `6d15779549b6ef87ac6d887521af8c8628f7c9dc` 下的 `AuditWindows.lean`、`Replay2479.lean`、`AuditContracts.lean`，共 11 条公开见证）整理入库至 `formal_math/`，合计 10 个新增模块、91 条公开定理与见证、36 条私有引理，不改动任何受锁定义或 `statement-lock.json`。文档串口径严格对齐 #2556 结论（`FINAL.md`，提交 `c7a69bfe5ed15f92f4246961842cec367e8bb835`）与独审报告第九节收窄清单。

## 候选定义的放置方案与依据

- **路径与导入道依据**：`formal_math/verification/precheck/precheck.py` 规定 `proof` 角色允许写入 `Chan/Proofs/` 与 `ChanTest/`（不改 `Chan/Defs/`）；`formal_math/verification/runner/run.py` 的 `allowed_edge` 规定证明道（`Chan.Proofs.*`）只能导入基础道与证明道，禁止导入 `ChanTest.*`，而测试道（`ChanTest.*`）可导入 `Chan.Proofs.*`。
- **放置规则**：
  1. 被一般性定理陈述直接引用的带参数候选读法与桥接前提定义，置入对应主题的 `Chan.Proofs.DivergenceLimits*` 专属命名空间内，不入 `Chan/Defs/`：
     - `Chan.Proofs.DivergenceLimitsExtremeRef`：`ExtremeRefKind`、`makesNewExtremeWith`、`passesWith`、`windowExtremeExitsCore`（主干现行为 `Chan.Defs.Dynamics.MakesNewExtreme`、`Chan.Defs.Dynamics.DivGeometry.passes` 与 `Chan.Defs.Signal.firstExit`，相等或桥接见 `makesNewExtremeWith_earlierOnly_eq`、`passesWith_earlierOnly_eq`、`window_exit_implies_firstExit_of_extreme_at_end`）。
     - `Chan.Proofs.DivergenceLimitsInternalBranch`：`InternalScopeMode`、`confirmedCaseWith`（主干现行为 `Chan.Defs.Dynamics.DivGeometry.confirmedCase?`，相等见 `confirmedCaseWith_zStart_eq`）。
     - `Chan.Proofs.DivergenceLimitsNestedRightEnd`：`RightEndPolicy`、`rightEndCheck`、`nestedDivChainWith`、`strictNestedDivChainWith`、`PinnedNestedDivChain`、`StrictPinnedNestedDivChain`（主干现行为 `Chan.Defs.Dynamics.NestedDivChain` 与 `Chan.Defs.Dynamics.StrictNestedDivChain`，相等见 `nestedDivChainWith_unconstrained_eq`、`strictNestedDivChainWith_unconstrained_eq`）。
     - `Chan.Proofs.DivergenceLimitsBoundedTerm`：`BoundedTerminationUniform`、`BoundedTerminationPerLayer`、`BoundedTerminationAtDepth`、`maxUpTo`、`StepsMonotone`、`HasDisjointStepsFrom`、`CarryCapBridge`（主干现行为 `Chan.Defs.Limits.BoundedTerminationSpec`，相等见 `t1_eq_main`）。
     - `Chan.Proofs.DivergenceLimitsSmallToBig`：`SmallToBigWire`、`firstPointWith`（主干现行为 `Chan.Defs.Signal.firstPoint`，相等见 `firstPointWith_unwired_eq`）。
  2. 仅在独审分歧见证中使用的实验定义（`AuditWindows.lean` 的 `confirmedWholeEntry`，用于演示三段连接取整段与取末段的差异）无一般性定理依赖，置入 `ChanTest.Fm2556InternalBranchWitnesses`；所有具体见证、数字化判例与规格模型读数器均置入 `ChanTest/Fm2556*Witnesses.lean`。
  3. 每个候选定义的文档串均已写明为 #2556 研究的未落地候选读法，标明主干现行声明并指向对应相等定理；现头文档串反引号内共有 57 个不同的全限定声明名，均经第二轮独立核验的 Lean 驱动逐条检查通过。

## 入库文件汇总与构建性能读数

| 主干路径 | 命名空间 | 行数 | 公开定理数 | 私有引理数 |
|---|---|---:|---:|---:|
| `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef` | 766 | 21 | 15 |
| `formal_math/Chan/Proofs/DivergenceLimitsInternalBranch.lean` | `Chan.Proofs.DivergenceLimitsInternalBranch` | 616 | 13 | 6 |
| `formal_math/Chan/Proofs/DivergenceLimitsNestedRightEnd.lean` | `Chan.Proofs.DivergenceLimitsNestedRightEnd` | 590 | 10 | 11 |
| `formal_math/Chan/Proofs/DivergenceLimitsBoundedTerm.lean` | `Chan.Proofs.DivergenceLimitsBoundedTerm` | 343 | 10 | 2 |
| `formal_math/Chan/Proofs/DivergenceLimitsSmallToBig.lean` | `Chan.Proofs.DivergenceLimitsSmallToBig` | 159 | 7 | 0 |
| `formal_math/ChanTest/Fm2556ExtremeRefWitnesses.lean` | `ChanTest.Fm2556ExtremeRefWitnesses` | 273 | 10 | 0 |
| `formal_math/ChanTest/Fm2556InternalBranchWitnesses.lean` | `ChanTest.Fm2556InternalBranchWitnesses` | 910 | 7 | 0 |
| `formal_math/ChanTest/Fm2556Replay2479Witnesses.lean` | `ChanTest.Fm2556Replay2479Witnesses` | 507 | 4 | 0 |
| `formal_math/ChanTest/Fm2556NestedAndLimitsWitnesses.lean` | `ChanTest.Fm2556NestedAndLimitsWitnesses` | 521 | 7 | 2 |
| `formal_math/ChanTest/Fm2556SmallToBigWitnesses.lean` | `ChanTest.Fm2556SmallToBigWitnesses` | 462 | 2 | 0 |
| **合计** | | **5147** | **91** | **36** |

单模块构建耗时与内存峰值（均远低于 2 分钟与 8 GiB 上限）：

| 模块 | 沙箱 `lake build` 耗时（运行头 `2101ad06`，返修前） | 独立 `lean` 耗时 | 独立 `lean` MaxRSS |
|---|---:|---:|---:|
| `Chan.Proofs.DivergenceLimitsExtremeRef` | 815ms | 0.75s | 1092.3 MiB |
| `Chan.Proofs.DivergenceLimitsInternalBranch` | 989ms | 0.92s | 1061.4 MiB |
| `Chan.Proofs.DivergenceLimitsNestedRightEnd` | 760ms | 0.71s | 1012.1 MiB |
| `Chan.Proofs.DivergenceLimitsBoundedTerm` | 757ms | 0.67s | 1054.2 MiB |
| `Chan.Proofs.DivergenceLimitsSmallToBig` | 589ms | 0.55s | 966.6 MiB |
| `ChanTest.Fm2556ExtremeRefWitnesses` | 702ms | 0.61s | 964.7 MiB |
| `ChanTest.Fm2556InternalBranchWitnesses` | 2.2s | 1.98s | 1070.8 MiB |
| `ChanTest.Fm2556Replay2479Witnesses` | 1.6s | 1.49s | 1006.0 MiB |
| `ChanTest.Fm2556NestedAndLimitsWitnesses` | 1.4s | 1.27s | 1097.8 MiB |
| `ChanTest.Fm2556SmallToBigWitnesses` | 1.5s | 1.24s | 1030.6 MiB |

## 与 PR #2563（已合入主干 `ffa1f20a528b31c8e71a733b2d13e6b1436b5ecb`）内容重复的定理清单

本 PR 的新增模块均以 `DivergenceLimits` 或 `Fm2556` 标识。`Chan.Proofs.DivergenceLimitsInternalBranch` 直接导入 #2563 的 `Chan.Proofs.DivergenceCloseout`，用其中两条定理证明下表前两项。其余四组见证分别保留，差别见表。

| 本 PR 声明名 | PR #2563 声明名 | 重叠内容说明 |
|---|---|---|
| `Chan.Proofs.DivergenceLimitsInternalBranch.sameScope_zStart_is_singleton` | `Chan.Proofs.DivergenceCloseout.last_scope_is_singleton` | 外层作用域末项为 `z` 时从 `z.start` 重筛恰为 `[z]` |
| `Chan.Proofs.DivergenceLimitsInternalBranch.consolWindowPair_zStart_entry_none` | `Chan.Proofs.DivergenceCloseout.second_branch_entry_always_none` | 以 `z.start` 调用 `consolWindowPair` 时入枢窗恒为空 |
| `ChanTest.Fm2556ExtremeRefWitnesses.wit_sep_c1_vs_c2_c3_c4` | `ChanTest.Closeout2322Witnesses.wit_k3_reference_set_gap` | 输入 `[15, 20, 15, 25, 18, 23]` 的参照集分离（本 PR 覆盖 C1 至 C4 四档） |
| `ChanTest.Fm2556InternalBranchWitnesses.wit_repeat_b145_internal_b23_none` | `ChanTest.Closeout2322Witnesses.internal_reversal_reachable` | 再离窗触发内部反转正例（本 PR 同步对照 B1 至 B5 五档） |
| `ChanTest.Fm2556NestedAndLimitsWitnesses.wit_n1_true_n23_false_early_end` | `ChanTest.Closeout2322Witnesses.wit_checkedChain_early_right_end` | 下层右端早于当下的嵌套链见证（本 PR 同步对照 N1 与 N2/N3a/N3b） |
| `ChanTest.Fm2556NestedAndLimitsWitnesses.wit_geometric_t2_true_t1_false` | `ChanTest.Closeout2322Regressions.Paper.per_layer` 与 `no_uniform` | 按层给界成立而任何跨层常数界不成立的读数器分离（PR #2563 用线性界 `k + 1`，本 PR 用几何界 `3 ^ k` 并附反向见证 `unboundedDepthUniform`） |

注：PR #2563 的 `Chan.Proofs.DivergenceCloseout.nestedDivChain_of_strict` 在本 PR 中作为 `strict_nested_n2_n3a_n3b_equiv` 证明体内的局部步骤出现，未另立同名公开定理。

补充（第一轮核验备注）：

- 上表前两组是同一命题。返修后 `sameScope_zStart_is_singleton` 与 `consolWindowPair_zStart_entry_none` 保留声明名与陈述，证明体改为直接引用主干的 `Chan.Proofs.DivergenceCloseout.last_scope_is_singleton` 与 `Chan.Proofs.DivergenceCloseout.second_branch_entry_always_none`，`DivergenceLimitsInternalBranch` 因此导入 `Chan.Proofs.DivergenceCloseout`。其余四组覆盖的读法、输入或读数器不同，各自保留。
- 辅助层另有重叠：`DivergenceLimitsInternalBranch` 与 `DivergenceCloseout` 各有一条私有的 `center_start_lt_stop`，同题同证；`Fm2556NestedAndLimitsWitnesses` 的几何时钟阈值 `3^k` 对应 `Closeout2322Regressions` 的线性阈值 `k+1`，不是同一命题；`DivergenceLimitsNestedRightEnd` 与 `DivergenceCloseout` 各有一条子链性质，前提与谓词不同，不能互换。

## 八份源文件逐条去向表（含私有引理）

脚本 `check_disposition.py` 自核结果：八份源文件合计 91 条公开定理与见证 + 36 条私有引理 = 127 条，去向表行数 = 127 行，源声明数与去向表行数及入库声明数严格一一对应，无遗漏、无不入库条目、无匿名 `example`。

<details>
<summary>展开完整 127 条源声明去向表（91 条公开 + 36 条私有）</summary>

| 源文件 | 行号 | 可见性 | 源声明名 | 入库主干路径 | 入库声明名 |
|---|---:|---|---|---|---|
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 48 | 公开 | `Research2556.Part1.makesNewExtremeWith_earlierOnly_eq` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.makesNewExtremeWith_earlierOnly_eq` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 53 | 公开 | `Research2556.Part1.passesWith_earlierOnly_eq` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.passesWith_earlierOnly_eq` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 60 | 私有 | `Research2556.Part1.samples_nonempty_of_lt` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.samples_nonempty_of_lt` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 68 | 私有 | `Research2556.Part1.mem_samples_iff` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.mem_samples_iff` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 89 | 私有 | `Research2556.Part1.list_min?_eq_some_of_ne_nil` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.list_min?_eq_some_of_ne_nil` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 96 | 私有 | `Research2556.Part1.list_max?_eq_some_of_ne_nil` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.list_max?_eq_some_of_ne_nil` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 103 | 私有 | `Research2556.Part1.foldl_min_le_and_mem` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.foldl_min_le_and_mem` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 123 | 私有 | `Research2556.Part1.foldl_max_ge_and_mem` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.foldl_max_ge_and_mem` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 143 | 私有 | `Research2556.Part1.list_min?_props` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.list_min?_props` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 160 | 私有 | `Research2556.Part1.list_max?_props` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.list_max?_props` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 177 | 私有 | `Research2556.Part1.bounds?_eq_some_iff` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.bounds?_eq_some_iff` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 193 | 私有 | `Research2556.Part1.bounds?_some_of_lt` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.bounds?_some_of_lt` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 200 | 私有 | `Research2556.Part1.makesNewExtreme_iff_forall` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.makesNewExtreme_iff_forall` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 245 | 公开 | `Research2556.Part1.makesNewExtreme_mono_ref` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.makesNewExtreme_mono_ref` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 261 | 公开 | `Research2556.Part1.c3_imp_c1` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.c3_imp_c1` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 269 | 公开 | `Research2556.Part1.c2_imp_c1` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.c2_imp_c1` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 278 | 公开 | `Research2556.Part1.c4_imp_c2` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.c4_imp_c2` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 289 | 公开 | `Research2556.Part1.c2_imp_c3_of_cover_within` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.c2_imp_c3_of_cover_within` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 306 | 公开 | `Research2556.Part1.c4_imp_c3_of_cover_within` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.c4_imp_c3_of_cover_within` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 327 | 公开 | `Research2556.Part1.c1_eq_c3_of_no_anchor` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.c1_eq_c3_of_no_anchor` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 334 | 公开 | `Research2556.Part1.c2_eq_c4_of_trendStart_ge` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.c2_eq_c4_of_trendStart_ge` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 349 | 公开 | `Research2556.Part1.c2_boundary_irrelevant_of_progresses` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.c2_boundary_irrelevant_of_progresses` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 412 | 公开 | `Research2556.Part1.c2_eq_c3_of_cover_fills` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.c2_eq_c3_of_cover_fills` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 457 | 公开 | `Research2556.Part1.all_four_agree_of_earlier_dominates` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.all_four_agree_of_earlier_dominates` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 505 | 私有 | `Research2556.Part1.samples_map_neg` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.samples_map_neg` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 509 | 私有 | `Research2556.Part1.makesNewExtreme_mirror` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.makesNewExtreme_mirror` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 526 | 公开 | `Research2556.Part1.makesNewExtremeWith_mirror` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.makesNewExtremeWith_mirror` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 541 | 私有 | `Research2556.Part1.samples_take_eq` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.samples_take_eq` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 548 | 私有 | `Research2556.Part1.makesNewExtreme_prefix_eq` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.makesNewExtreme_prefix_eq` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 574 | 公开 | `Research2556.Part1.makesNewExtremeWith_causal` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.makesNewExtremeWith_causal` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 599 | 公开 | `Research2556.Part1.makesNewExtremeWith_append_stable` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.makesNewExtremeWith_append_stable` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 612 | 公开 | `Research2556.Part1.wit_c3_noncausal_future_cover` | `formal_math/ChanTest/Fm2556ExtremeRefWitnesses.lean` | `ChanTest.Fm2556ExtremeRefWitnesses.wit_c3_noncausal_future_cover` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 628 | 公开 | `Research2556.Part1.wit_sep_c1_vs_c2_c3_c4` | `formal_math/ChanTest/Fm2556ExtremeRefWitnesses.lean` | `ChanTest.Fm2556ExtremeRefWitnesses.wit_sep_c1_vs_c2_c3_c4` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 642 | 公开 | `Research2556.Part1.wit_sep_c2_true_c3_false` | `formal_math/ChanTest/Fm2556ExtremeRefWitnesses.lean` | `ChanTest.Fm2556ExtremeRefWitnesses.wit_sep_c2_true_c3_false` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 656 | 公开 | `Research2556.Part1.wit_sep_c3_true_c2_false` | `formal_math/ChanTest/Fm2556ExtremeRefWitnesses.lean` | `ChanTest.Fm2556ExtremeRefWitnesses.wit_sep_c3_true_c2_false` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 670 | 公开 | `Research2556.Part1.wit_sep_c123_true_c4_false` | `formal_math/ChanTest/Fm2556ExtremeRefWitnesses.lean` | `ChanTest.Fm2556ExtremeRefWitnesses.wit_sep_c123_true_c4_false` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 684 | 公开 | `Research2556.Part1.case_027_32_vanke_all_true` | `formal_math/ChanTest/Fm2556ExtremeRefWitnesses.lean` | `ChanTest.Fm2556ExtremeRefWitnesses.case_027_32_vanke_all_true` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 698 | 公开 | `Research2556.Part1.case_061_28_at69_all_false_at70_all_true` | `formal_math/ChanTest/Fm2556ExtremeRefWitnesses.lean` | `ChanTest.Fm2556ExtremeRefWitnesses.case_061_28_at69_all_false_at70_all_true` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 719 | 公开 | `Research2556.Part1.makesNewExtreme_implies_window_exit_of_seed_within` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.makesNewExtreme_implies_window_exit_of_seed_within` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 749 | 公开 | `Research2556.Part1.c3_implies_window_exit` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.c3_implies_window_exit` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 760 | 公开 | `Research2556.Part1.c2_implies_window_exit` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.c2_implies_window_exit` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 769 | 公开 | `Research2556.Part1.c1_implies_window_exit_of_earlier_reaches_edge` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.c1_implies_window_exit_of_earlier_reaches_edge` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 793 | 公开 | `Research2556.Part1.window_exit_implies_firstExit_of_extreme_at_end` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean` | `Chan.Proofs.DivergenceLimitsExtremeRef.window_exit_implies_firstExit_of_extreme_at_end` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 826 | 公开 | `Research2556.Part1.wit_c1_not_implies_window_exit_even_polyline` | `formal_math/ChanTest/Fm2556ExtremeRefWitnesses.lean` | `ChanTest.Fm2556ExtremeRefWitnesses.wit_c1_not_implies_window_exit_even_polyline` |
| `fm-pre-2556-div/Part1ExtremeRef.lean` | 848 | 公开 | `Research2556.Part1.wit_all_four_not_implies_firstExit_endpoint` | `formal_math/ChanTest/Fm2556ExtremeRefWitnesses.lean` | `ChanTest.Fm2556ExtremeRefWitnesses.wit_all_four_not_implies_firstExit_endpoint` |
| `fm-pre-2556-div/Part2InternalBranch.lean` | 65 | 公开 | `Research2556.Part2.confirmedCaseWith_zStart_eq` | `formal_math/Chan/Proofs/DivergenceLimitsInternalBranch.lean` | `Chan.Proofs.DivergenceLimitsInternalBranch.confirmedCaseWith_zStart_eq` |
| `fm-pre-2556-div/Part2InternalBranch.lean` | 74 | 私有 | `Research2556.Part2.center_start_lt_stop` | `formal_math/Chan/Proofs/DivergenceLimitsInternalBranch.lean` | `Chan.Proofs.DivergenceLimitsInternalBranch.center_start_lt_stop` |
| `fm-pre-2556-div/Part2InternalBranch.lean` | 77 | 私有 | `Research2556.Part2.sameScope_no_marks_of_nonempty` | `formal_math/Chan/Proofs/DivergenceLimitsInternalBranch.lean` | `Chan.Proofs.DivergenceLimitsInternalBranch.sameScope_no_marks_of_nonempty` |
| `fm-pre-2556-div/Part2InternalBranch.lean` | 85 | 私有 | `Research2556.Part2.sameScope_no_marks_mono` | `formal_math/Chan/Proofs/DivergenceLimitsInternalBranch.lean` | `Chan.Proofs.DivergenceLimitsInternalBranch.sameScope_no_marks_mono` |
| `fm-pre-2556-div/Part2InternalBranch.lean` | 98 | 私有 | `Research2556.Part2.sameScope_eq_filter_of_ge` | `formal_math/Chan/Proofs/DivergenceLimitsInternalBranch.lean` | `Chan.Proofs.DivergenceLimitsInternalBranch.sameScope_eq_filter_of_ge` |
| `fm-pre-2556-div/Part2InternalBranch.lean` | 114 | 公开 | `Research2556.Part2.sameScope_zStart_is_singleton` | `formal_math/Chan/Proofs/DivergenceLimitsInternalBranch.lean` | `Chan.Proofs.DivergenceLimitsInternalBranch.sameScope_zStart_is_singleton` |
| `fm-pre-2556-div/Part2InternalBranch.lean` | 143 | 公开 | `Research2556.Part2.sameScope_prevStop_is_singleton` | `formal_math/Chan/Proofs/DivergenceLimitsInternalBranch.lean` | `Chan.Proofs.DivergenceLimitsInternalBranch.sameScope_prevStop_is_singleton` |
| `fm-pre-2556-div/Part2InternalBranch.lean` | 181 | 公开 | `Research2556.Part2.sameScope_prevStart_length_ge_two` | `formal_math/Chan/Proofs/DivergenceLimitsInternalBranch.lean` | `Chan.Proofs.DivergenceLimitsInternalBranch.sameScope_prevStart_length_ge_two` |
| `fm-pre-2556-div/Part2InternalBranch.lean` | 210 | 公开 | `Research2556.Part2.consolWindowPair_of_length_ge_two` | `formal_math/Chan/Proofs/DivergenceLimitsInternalBranch.lean` | `Chan.Proofs.DivergenceLimitsInternalBranch.consolWindowPair_of_length_ge_two` |
| `fm-pre-2556-div/Part2InternalBranch.lean` | 222 | 公开 | `Research2556.Part2.consolWindowPair_departure_eq_of_same_singleton` | `formal_math/Chan/Proofs/DivergenceLimitsInternalBranch.lean` | `Chan.Proofs.DivergenceLimitsInternalBranch.consolWindowPair_departure_eq_of_same_singleton` |
| `fm-pre-2556-div/Part2InternalBranch.lean` | 245 | 公开 | `Research2556.Part2.consolWindowPair_zStart_entry_none` | `formal_math/Chan/Proofs/DivergenceLimitsInternalBranch.lean` | `Chan.Proofs.DivergenceLimitsInternalBranch.consolWindowPair_zStart_entry_none` |
| `fm-pre-2556-div/Part2InternalBranch.lean` | 294 | 私有 | `Research2556.Part2.confirmedCaseSuffix_false_ne_internal` | `formal_math/Chan/Proofs/DivergenceLimitsInternalBranch.lean` | `Chan.Proofs.DivergenceLimitsInternalBranch.confirmedCaseSuffix_false_ne_internal` |
| `fm-pre-2556-div/Part2InternalBranch.lean` | 329 | 私有 | `Research2556.Part2.confirmedCaseSuffix_mono_internal` | `formal_math/Chan/Proofs/DivergenceLimitsInternalBranch.lean` | `Chan.Proofs.DivergenceLimitsInternalBranch.confirmedCaseSuffix_mono_internal` |
| `fm-pre-2556-div/Part2InternalBranch.lean` | 344 | 公开 | `Research2556.Part2.confirmedCaseWith_zStart_eq_repeatOnly` | `formal_math/Chan/Proofs/DivergenceLimitsInternalBranch.lean` | `Chan.Proofs.DivergenceLimitsInternalBranch.confirmedCaseWith_zStart_eq_repeatOnly` |
| `fm-pre-2556-div/Part2InternalBranch.lean` | 381 | 公开 | `Research2556.Part2.confirmedCaseWith_trendSince_never_internal` | `formal_math/Chan/Proofs/DivergenceLimitsInternalBranch.lean` | `Chan.Proofs.DivergenceLimitsInternalBranch.confirmedCaseWith_trendSince_never_internal` |
| `fm-pre-2556-div/Part2InternalBranch.lean` | 418 | 公开 | `Research2556.Part2.confirmedCaseWith_prevStart_never_internal` | `formal_math/Chan/Proofs/DivergenceLimitsInternalBranch.lean` | `Chan.Proofs.DivergenceLimitsInternalBranch.confirmedCaseWith_prevStart_never_internal` |
| `fm-pre-2556-div/Part2InternalBranch.lean` | 460 | 公开 | `Research2556.Part2.b1_internal_implies_b4_internal` | `formal_math/Chan/Proofs/DivergenceLimitsInternalBranch.lean` | `Chan.Proofs.DivergenceLimitsInternalBranch.b1_internal_implies_b4_internal` |
| `fm-pre-2556-div/Part2InternalBranch.lean` | 509 | 公开 | `Research2556.Part2.b1_eq_b4_when_adjacent_centers` | `formal_math/Chan/Proofs/DivergenceLimitsInternalBranch.lean` | `Chan.Proofs.DivergenceLimitsInternalBranch.b1_eq_b4_when_adjacent_centers` |
| `fm-pre-2556-div/Part2InternalBranch.lean` | 549 | 公开 | `Research2556.Part2.b1_eq_b4_when_entry_window_fails` | `formal_math/Chan/Proofs/DivergenceLimitsInternalBranch.lean` | `Chan.Proofs.DivergenceLimitsInternalBranch.b1_eq_b4_when_entry_window_fails` |
| `fm-pre-2556-div/Part2InternalBranch.lean` | 822 | 公开 | `Research2556.Part2.wit_b4_entry_internal_b1235_none` | `formal_math/ChanTest/Fm2556InternalBranchWitnesses.lean` | `ChanTest.Fm2556InternalBranchWitnesses.wit_b4_entry_internal_b1235_none` |
| `fm-pre-2556-div/Part2InternalBranch.lean` | 837 | 公开 | `Research2556.Part2.wit_b4_internal_vs_b1235_reverseThird` | `formal_math/ChanTest/Fm2556InternalBranchWitnesses.lean` | `ChanTest.Fm2556InternalBranchWitnesses.wit_b4_internal_vs_b1235_reverseThird` |
| `fm-pre-2556-div/Part2InternalBranch.lean` | 984 | 公开 | `Research2556.Part2.wit_repeat_b145_internal_b23_none` | `formal_math/ChanTest/Fm2556InternalBranchWitnesses.lean` | `ChanTest.Fm2556InternalBranchWitnesses.wit_repeat_b145_internal_b23_none` |
| `fm-pre-2556-div/Part3NestedRightEnd.lean` | 55 | 公开 | `Research2556.Part3.nestedDivChainWith_unconstrained_eq` | `formal_math/Chan/Proofs/DivergenceLimitsNestedRightEnd.lean` | `Chan.Proofs.DivergenceLimitsNestedRightEnd.nestedDivChainWith_unconstrained_eq` |
| `fm-pre-2556-div/Part3NestedRightEnd.lean` | 64 | 公开 | `Research2556.Part3.strictNestedDivChainWith_unconstrained_eq` | `formal_math/Chan/Proofs/DivergenceLimitsNestedRightEnd.lean` | `Chan.Proofs.DivergenceLimitsNestedRightEnd.strictNestedDivChainWith_unconstrained_eq` |
| `fm-pre-2556-div/Part3NestedRightEnd.lean` | 74 | 私有 | `Research2556.Part3.span?_eq_some_last` | `formal_math/Chan/Proofs/DivergenceLimitsNestedRightEnd.lean` | `Chan.Proofs.DivergenceLimitsNestedRightEnd.span?_eq_some_last` |
| `fm-pre-2556-div/Part3NestedRightEnd.lean` | 81 | 私有 | `Research2556.Part3.window?_eq_some_later` | `formal_math/Chan/Proofs/DivergenceLimitsNestedRightEnd.lean` | `Chan.Proofs.DivergenceLimitsNestedRightEnd.window?_eq_some_later` |
| `fm-pre-2556-div/Part3NestedRightEnd.lean` | 88 | 私有 | `Research2556.Part3.trendWindowOfDecomp?_later` | `formal_math/Chan/Proofs/DivergenceLimitsNestedRightEnd.lean` | `Chan.Proofs.DivergenceLimitsNestedRightEnd.trendWindowOfDecomp?_later` |
| `fm-pre-2556-div/Part3NestedRightEnd.lean` | 109 | 私有 | `Research2556.Part3.trendWindow?_last_eq_now` | `formal_math/Chan/Proofs/DivergenceLimitsNestedRightEnd.lean` | `Chan.Proofs.DivergenceLimitsNestedRightEnd.trendWindow?_last_eq_now` |
| `fm-pre-2556-div/Part3NestedRightEnd.lean` | 154 | 私有 | `Research2556.Part3.consolWindows_last_eq_now` | `formal_math/Chan/Proofs/DivergenceLimitsNestedRightEnd.lean` | `Chan.Proofs.DivergenceLimitsNestedRightEnd.consolWindows_last_eq_now` |
| `fm-pre-2556-div/Part3NestedRightEnd.lean` | 222 | 公开 | `Research2556.Part3.divSegment_last_eq_now` | `formal_math/Chan/Proofs/DivergenceLimitsNestedRightEnd.lean` | `Chan.Proofs.DivergenceLimitsNestedRightEnd.divSegment_last_eq_now` |
| `fm-pre-2556-div/Part3NestedRightEnd.lean` | 254 | 私有 | `Research2556.Part3.chain_last_mono` | `formal_math/Chan/Proofs/DivergenceLimitsNestedRightEnd.lean` | `Chan.Proofs.DivergenceLimitsNestedRightEnd.chain_last_mono` |
| `fm-pre-2556-div/Part3NestedRightEnd.lean` | 273 | 私有 | `Research2556.Part3.chain_last_ge_getLast` | `formal_math/Chan/Proofs/DivergenceLimitsNestedRightEnd.lean` | `Chan.Proofs.DivergenceLimitsNestedRightEnd.chain_last_ge_getLast` |
| `fm-pre-2556-div/Part3NestedRightEnd.lean` | 296 | 私有 | `Research2556.Part3.chain_all_last_eq_of_head_and_pairwise` | `formal_math/Chan/Proofs/DivergenceLimitsNestedRightEnd.lean` | `Chan.Proofs.DivergenceLimitsNestedRightEnd.chain_all_last_eq_of_head_and_pairwise` |
| `fm-pre-2556-div/Part3NestedRightEnd.lean` | 315 | 私有 | `Research2556.Part3.chain_pairwise_of_all_eq` | `formal_math/Chan/Proofs/DivergenceLimitsNestedRightEnd.lean` | `Chan.Proofs.DivergenceLimitsNestedRightEnd.chain_pairwise_of_all_eq` |
| `fm-pre-2556-div/Part3NestedRightEnd.lean` | 328 | 私有 | `Research2556.Part3.chain_rightEnd_equiv_core` | `formal_math/Chan/Proofs/DivergenceLimitsNestedRightEnd.lean` | `Chan.Proofs.DivergenceLimitsNestedRightEnd.chain_rightEnd_equiv_core` |
| `fm-pre-2556-div/Part3NestedRightEnd.lean` | 373 | 私有 | `Research2556.Part3.nested_extract_head_and_mono` | `formal_math/Chan/Proofs/DivergenceLimitsNestedRightEnd.lean` | `Chan.Proofs.DivergenceLimitsNestedRightEnd.nested_extract_head_and_mono` |
| `fm-pre-2556-div/Part3NestedRightEnd.lean` | 399 | 公开 | `Research2556.Part3.nested_n2_n3a_n3b_equiv` | `formal_math/Chan/Proofs/DivergenceLimitsNestedRightEnd.lean` | `Chan.Proofs.DivergenceLimitsNestedRightEnd.nested_n2_n3a_n3b_equiv` |
| `fm-pre-2556-div/Part3NestedRightEnd.lean` | 417 | 公开 | `Research2556.Part3.strict_nested_n2_n3a_n3b_equiv` | `formal_math/Chan/Proofs/DivergenceLimitsNestedRightEnd.lean` | `Chan.Proofs.DivergenceLimitsNestedRightEnd.strict_nested_n2_n3a_n3b_equiv` |
| `fm-pre-2556-div/Part3NestedRightEnd.lean` | 445 | 公开 | `Research2556.Part3.pinned_implies_unconstrained` | `formal_math/Chan/Proofs/DivergenceLimitsNestedRightEnd.lean` | `Chan.Proofs.DivergenceLimitsNestedRightEnd.pinned_implies_unconstrained` |
| `fm-pre-2556-div/Part3NestedRightEnd.lean` | 455 | 公开 | `Research2556.Part3.n1_eq_pinned_of_singleton` | `formal_math/Chan/Proofs/DivergenceLimitsNestedRightEnd.lean` | `Chan.Proofs.DivergenceLimitsNestedRightEnd.n1_eq_pinned_of_singleton` |
| `fm-pre-2556-div/Part3NestedRightEnd.lean` | 470 | 公开 | `Research2556.Part3.pinned_contains_now` | `formal_math/Chan/Proofs/DivergenceLimitsNestedRightEnd.lean` | `Chan.Proofs.DivergenceLimitsNestedRightEnd.pinned_contains_now` |
| `fm-pre-2556-div/Part3NestedRightEnd.lean` | 493 | 公开 | `Research2556.Part3.strictPinned_left_strictly_increases` | `formal_math/Chan/Proofs/DivergenceLimitsNestedRightEnd.lean` | `Chan.Proofs.DivergenceLimitsNestedRightEnd.strictPinned_left_strictly_increases` |
| `fm-pre-2556-div/Part3NestedRightEnd.lean` | 521 | 公开 | `Research2556.Part3.pinned_subchain_of_all_mem` | `formal_math/Chan/Proofs/DivergenceLimitsNestedRightEnd.lean` | `Chan.Proofs.DivergenceLimitsNestedRightEnd.pinned_subchain_of_all_mem` |
| `fm-pre-2556-div/Part3NestedRightEnd.lean` | 659 | 公开 | `Research2556.Part3.wit_n1_true_n23_false_early_end` | `formal_math/ChanTest/Fm2556NestedAndLimitsWitnesses.lean` | `ChanTest.Fm2556NestedAndLimitsWitnesses.wit_n1_true_n23_false_early_end` |
| `fm-pre-2556-div/Part3NestedRightEnd.lean` | 671 | 公开 | `Research2556.Part3.case_061_32_pinned_chain_all_true` | `formal_math/ChanTest/Fm2556NestedAndLimitsWitnesses.lean` | `ChanTest.Fm2556NestedAndLimitsWitnesses.case_061_32_pinned_chain_all_true` |
| `fm-pre-2556-div/Part4BoundedTerm.lean` | 44 | 公开 | `Research2556.Part4.t1_eq_main` | `formal_math/Chan/Proofs/DivergenceLimitsBoundedTerm.lean` | `Chan.Proofs.DivergenceLimitsBoundedTerm.t1_eq_main` |
| `fm-pre-2556-div/Part4BoundedTerm.lean` | 55 | 公开 | `Research2556.Part4.t1_implies_t2` | `formal_math/Chan/Proofs/DivergenceLimitsBoundedTerm.lean` | `Chan.Proofs.DivergenceLimitsBoundedTerm.t1_implies_t2` |
| `fm-pre-2556-div/Part4BoundedTerm.lean` | 64 | 公开 | `Research2556.Part4.t2_iff_forall_t3` | `formal_math/Chan/Proofs/DivergenceLimitsBoundedTerm.lean` | `Chan.Proofs.DivergenceLimitsBoundedTerm.t2_iff_forall_t3` |
| `fm-pre-2556-div/Part4BoundedTerm.lean` | 78 | 公开 | `Research2556.Part4.t1_iff_forall_t3_const` | `formal_math/Chan/Proofs/DivergenceLimitsBoundedTerm.lean` | `Chan.Proofs.DivergenceLimitsBoundedTerm.t1_iff_forall_t3_const` |
| `fm-pre-2556-div/Part4BoundedTerm.lean` | 93 | 公开 | `Research2556.Part4.t1_t2_t3_equiv_on_single_depth` | `formal_math/Chan/Proofs/DivergenceLimitsBoundedTerm.lean` | `Chan.Proofs.DivergenceLimitsBoundedTerm.t1_t2_t3_equiv_on_single_depth` |
| `fm-pre-2556-div/Part4BoundedTerm.lean` | 132 | 私有 | `Research2556.Part4.le_maxUpTo` | `formal_math/Chan/Proofs/DivergenceLimitsBoundedTerm.lean` | `Chan.Proofs.DivergenceLimitsBoundedTerm.le_maxUpTo` |
| `fm-pre-2556-div/Part4BoundedTerm.lean` | 145 | 公开 | `Research2556.Part4.t2_implies_t1_of_bounded_depth` | `formal_math/Chan/Proofs/DivergenceLimitsBoundedTerm.lean` | `Chan.Proofs.DivergenceLimitsBoundedTerm.t2_implies_t1_of_bounded_depth` |
| `fm-pre-2556-div/Part4BoundedTerm.lean` | 223 | 私有 | `Research2556.Part4.geometricClock_complete_iff` | `formal_math/ChanTest/Fm2556NestedAndLimitsWitnesses.lean` | `ChanTest.Fm2556NestedAndLimitsWitnesses.geometricClock_complete_iff` |
| `fm-pre-2556-div/Part4BoundedTerm.lean` | 232 | 私有 | `Research2556.Part4.lt_pow_three` | `formal_math/ChanTest/Fm2556NestedAndLimitsWitnesses.lean` | `ChanTest.Fm2556NestedAndLimitsWitnesses.lt_pow_three` |
| `fm-pre-2556-div/Part4BoundedTerm.lean` | 240 | 公开 | `Research2556.Part4.wit_geometric_t2_true_t1_false` | `formal_math/ChanTest/Fm2556NestedAndLimitsWitnesses.lean` | `ChanTest.Fm2556NestedAndLimitsWitnesses.wit_geometric_t2_true_t1_false` |
| `fm-pre-2556-div/Part4BoundedTerm.lean` | 312 | 公开 | `Research2556.Part4.altPath_live_at_layer0` | `formal_math/ChanTest/Fm2556NestedAndLimitsWitnesses.lean` | `ChanTest.Fm2556NestedAndLimitsWitnesses.altPath_live_at_layer0` |
| `fm-pre-2556-div/Part4BoundedTerm.lean` | 366 | 公开 | `Research2556.Part4.wit_single_layer_liveness_t3_true_t2_false` | `formal_math/ChanTest/Fm2556NestedAndLimitsWitnesses.lean` | `ChanTest.Fm2556NestedAndLimitsWitnesses.wit_single_layer_liveness_t3_true_t2_false` |
| `fm-pre-2556-div/Part4BoundedTerm.lean` | 396 | 私有 | `Research2556.Part4.hasDisjointStepsFrom_mono_xs` | `formal_math/Chan/Proofs/DivergenceLimitsBoundedTerm.lean` | `Chan.Proofs.DivergenceLimitsBoundedTerm.hasDisjointStepsFrom_mono_xs` |
| `fm-pre-2556-div/Part4BoundedTerm.lean` | 407 | 公开 | `Research2556.Part4.liveness_accumulates_K_disjoint_steps` | `formal_math/Chan/Proofs/DivergenceLimitsBoundedTerm.lean` | `Chan.Proofs.DivergenceLimitsBoundedTerm.liveness_accumulates_K_disjoint_steps` |
| `fm-pre-2556-div/Part4BoundedTerm.lean` | 452 | 公开 | `Research2556.Part4.t3_of_liveness_and_cap_bridge` | `formal_math/Chan/Proofs/DivergenceLimitsBoundedTerm.lean` | `Chan.Proofs.DivergenceLimitsBoundedTerm.t3_of_liveness_and_cap_bridge` |
| `fm-pre-2556-div/Part4BoundedTerm.lean` | 473 | 公开 | `Research2556.Part4.t2_of_all_layer_liveness_and_cap_bridge` | `formal_math/Chan/Proofs/DivergenceLimitsBoundedTerm.lean` | `Chan.Proofs.DivergenceLimitsBoundedTerm.t2_of_all_layer_liveness_and_cap_bridge` |
| `fm-pre-2556-div/Part4BoundedTerm.lean` | 501 | 公开 | `Research2556.Part4.wit_gap_ladder_never_seeds` | `formal_math/ChanTest/Fm2556NestedAndLimitsWitnesses.lean` | `ChanTest.Fm2556NestedAndLimitsWitnesses.wit_gap_ladder_never_seeds` |
| `fm-pre-2556-div/Part4BoundedTerm.lean` | 554 | 公开 | `Research2556.Part4.joined_alt_four_must_seed` | `formal_math/Chan/Proofs/DivergenceLimitsBoundedTerm.lean` | `Chan.Proofs.DivergenceLimitsBoundedTerm.joined_alt_four_must_seed` |
| `fm-pre-2556-div/Part5SmallToBig.lean` | 38 | 公开 | `Research2556.Part5.firstPointWith_unwired_eq` | `formal_math/Chan/Proofs/DivergenceLimitsSmallToBig.lean` | `Chan.Proofs.DivergenceLimitsSmallToBig.firstPointWith_unwired_eq` |
| `fm-pre-2556-div/Part5SmallToBig.lean` | 49 | 公开 | `Research2556.Part5.s1_implies_s2a` | `formal_math/Chan/Proofs/DivergenceLimitsSmallToBig.lean` | `Chan.Proofs.DivergenceLimitsSmallToBig.s1_implies_s2a` |
| `fm-pre-2556-div/Part5SmallToBig.lean` | 60 | 公开 | `Research2556.Part5.s1_implies_s2b` | `formal_math/Chan/Proofs/DivergenceLimitsSmallToBig.lean` | `Chan.Proofs.DivergenceLimitsSmallToBig.s1_implies_s2b` |
| `fm-pre-2556-div/Part5SmallToBig.lean` | 72 | 公开 | `Research2556.Part5.smallDivTriggersBigTurn_empty_tail_false` | `formal_math/Chan/Proofs/DivergenceLimitsSmallToBig.lean` | `Chan.Proofs.DivergenceLimitsSmallToBig.smallDivTriggersBigTurn_empty_tail_false` |
| `fm-pre-2556-div/Part5SmallToBig.lean` | 81 | 公开 | `Research2556.Part5.s1_eq_s2a_on_empty_tail` | `formal_math/Chan/Proofs/DivergenceLimitsSmallToBig.lean` | `Chan.Proofs.DivergenceLimitsSmallToBig.s1_eq_s2a_on_empty_tail` |
| `fm-pre-2556-div/Part5SmallToBig.lean` | 90 | 公开 | `Research2556.Part5.s1_eq_s2_when_no_smallToBig` | `formal_math/Chan/Proofs/DivergenceLimitsSmallToBig.lean` | `Chan.Proofs.DivergenceLimitsSmallToBig.s1_eq_s2_when_no_smallToBig` |
| `fm-pre-2556-div/Part5SmallToBig.lean` | 104 | 公开 | `Research2556.Part5.s1_with_divJudge_causal` | `formal_math/Chan/Proofs/DivergenceLimitsSmallToBig.lean` | `Chan.Proofs.DivergenceLimitsSmallToBig.s1_with_divJudge_causal` |
| `fm-pre-2556-div/Part5SmallToBig.lean` | 465 | 公开 | `Research2556.Part5.wit_s1_vs_s2_and_noncausal` | `formal_math/ChanTest/Fm2556SmallToBigWitnesses.lean` | `ChanTest.Fm2556SmallToBigWitnesses.wit_s1_vs_s2_and_noncausal` |
| `fm-pre-2556-audit/AuditWindows.lean` | 179 | 公开 | `Audit2556.P25.realTrendSeparation` | `formal_math/ChanTest/Fm2556InternalBranchWitnesses.lean` | `ChanTest.Fm2556InternalBranchWitnesses.P25.realTrendSeparation` |
| `fm-pre-2556-audit/AuditWindows.lean` | 184 | 公开 | `Audit2556.P25.multiConnection` | `formal_math/ChanTest/Fm2556InternalBranchWitnesses.lean` | `ChanTest.Fm2556InternalBranchWitnesses.P25.multiConnection` |
| `fm-pre-2556-audit/AuditWindows.lean` | 191 | 公开 | `Audit2556.P25.wholeEntryInternal` | `formal_math/ChanTest/Fm2556InternalBranchWitnesses.lean` | `ChanTest.Fm2556InternalBranchWitnesses.P25.wholeEntryInternal` |
| `fm-pre-2556-audit/AuditWindows.lean` | 328 | 公开 | `Audit2556.P21.entryRefChanges` | `formal_math/ChanTest/Fm2556InternalBranchWitnesses.lean` | `ChanTest.Fm2556InternalBranchWitnesses.P21.entryRefChanges` |
| `fm-pre-2556-audit/AuditWindows.lean` | 349 | 公开 | `Audit2556.Poly.alternatingJoined` | `formal_math/ChanTest/Fm2556ExtremeRefWitnesses.lean` | `ChanTest.Fm2556ExtremeRefWitnesses.Poly.alternatingJoined` |
| `fm-pre-2556-audit/Replay2479.lean` | 250 | 公开 | `Audit2556.Replay2479.wit_C3_smallDiv_not_implies_reverseThird` | `formal_math/ChanTest/Fm2556Replay2479Witnesses.lean` | `ChanTest.Fm2556Replay2479Witnesses.wit_C3_smallDiv_not_implies_reverseThird` |
| `fm-pre-2556-audit/Replay2479.lean` | 401 | 公开 | `Audit2556.Replay2479.wit_C3_smallDiv_and_reverseThird_both_true` | `formal_math/ChanTest/Fm2556Replay2479Witnesses.lean` | `ChanTest.Fm2556Replay2479Witnesses.wit_C3_smallDiv_and_reverseThird_both_true` |
| `fm-pre-2556-audit/Replay2479.lean` | 424 | 公开 | `Audit2556.Replay2479.wit_C3_reverseThird_not_implies_smallDiv` | `formal_math/ChanTest/Fm2556Replay2479Witnesses.lean` | `ChanTest.Fm2556Replay2479Witnesses.wit_C3_reverseThird_not_implies_smallDiv` |
| `fm-pre-2556-audit/Replay2479.lean` | 441 | 公开 | `Audit2556.Replay2479.replayB4` | `formal_math/ChanTest/Fm2556Replay2479Witnesses.lean` | `ChanTest.Fm2556Replay2479Witnesses.replayB4` |
| `fm-pre-2556-audit/AuditContracts.lean` | 11 | 公开 | `Audit2556.unboundedDepthUniform` | `formal_math/ChanTest/Fm2556NestedAndLimitsWitnesses.lean` | `ChanTest.Fm2556NestedAndLimitsWitnesses.unboundedDepthUniform` |
| `fm-pre-2556-audit/AuditContracts.lean` | 38 | 公开 | `Audit2556.sameFrameRetrospective` | `formal_math/ChanTest/Fm2556SmallToBigWitnesses.lean` | `ChanTest.Fm2556SmallToBigWitnesses.sameFrameRetrospective` |

</details>

## 七步闸门实测结果（独立检出）

- 基线主干提交：`7839cd90b09f9342f091d49d69c942c249323b8e`
- 作者归档七步运行头：`92bbdf8b5579e765a2d8ed9babf10deb2ab2ecba`；作者推送的分支头（追平合并的第一父）：`8a767cdcbd1f34c9c83773a715fabed129618679`。两者基线、差分与 `git patch-id --stable` 相同，提交时间戳不同；是否同树未另行核实。
- `git patch-id --stable`：`b5031a0abf0ba03a30c6efa6042579ac32c87bbe`
- 退出码：`0`（`FM RESULT GREEN 七步全绿`）
- 第 1 步 `precheck`：`GREEN`（`0.6s`，`role=proof`）
- 第 2 步 `fetch`：`GREEN`（`4.9s`，受信 840 个文件，内容 93 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树）
- 第 3 步 `auditor`：`GREEN`（`4.7s`，`sha256=f77bbec2275b612ee38f98d91f4c0e1a9cfc9f928c9cad94a716202badb11369`）
- 第 4 步 `headers`：`GREEN`（`0.1s`，93 个文件头）
- 第 5 步 `shape`：`GREEN`（`128.2s`，93 个文件分 27 组库导入，3373 条命令，119 个派生目标类节点；传递闭包 3423 个模块；1759 个外部模块通过 Lake 只读缓存核验）
- 第 6 步 `build`：`GREEN`（`49.1s`，`lake build --wfail`，93 个模块均有产物，`.lake` 全部目录项合乎形状表）
- 第 7 步 `env`：`GREEN`（`6.5s`，93 个模块，3562 条锁行，与基线 `statement-lock.json` 零差分）

## 公理汇总与文档串引用核验

- 仓外驱动 `check_axioms.lean` 对全部 91 条新增公开定理与见证逐条执行 `#print axioms`，退出码 0；零 `sorry`、零 `native_decide`、零自定义公理，所有依赖公理均落在 Lean 标准三公理（`propext`、`Classical.choice`、`Quot.sound`）子集内：

Total checked theorems: 91
Disallowed axioms: 0
- `Chan.Proofs.DivergenceLimitsExtremeRef`（共 21 条公开定理）：21 条（Classical.choice, Quot.sound, propext）
- `Chan.Proofs.DivergenceLimitsInternalBranch`（共 13 条公开定理）：13 条（Classical.choice, Quot.sound, propext）
- `Chan.Proofs.DivergenceLimitsNestedRightEnd`（共 10 条公开定理）：10 条（Classical.choice, Quot.sound, propext）
- `Chan.Proofs.DivergenceLimitsBoundedTerm`（共 10 条公开定理）：6 条（Quot.sound, propext）；4 条（Classical.choice, Quot.sound, propext）
- `Chan.Proofs.DivergenceLimitsSmallToBig`（共 7 条公开定理）：7 条（Classical.choice, Quot.sound, propext）
- `ChanTest.Fm2556ExtremeRefWitnesses`（共 10 条公开定理）：10 条（Classical.choice, Quot.sound, propext）
- `ChanTest.Fm2556InternalBranchWitnesses`（共 7 条公开定理）：7 条（Classical.choice, Quot.sound, propext）
- `ChanTest.Fm2556Replay2479Witnesses`（共 4 条公开定理）：4 条（Classical.choice, Quot.sound, propext）
- `ChanTest.Fm2556NestedAndLimitsWitnesses`（共 7 条公开定理）：7 条（Classical.choice, Quot.sound, propext）
- `ChanTest.Fm2556SmallToBigWitnesses`（共 2 条公开定理）：2 条（Classical.choice, Quot.sound, propext）

- 作者的 `check_doc_refs.lean` 检查了返修前的 53 个全限定声明名。第二轮的 `现头引用.lean` 在现头对全部 57 个名字逐条执行 `#check`，退出码 0。

## 未做事项

- 票 #2565 第二部分（角色 `decl`：更新 `Chan/Defs/Dynamics/Divergence.lean` 中 `confirmedCase?`、`NestedDivChain`、`StrictNestedDivChain` 的文档串，以及更新 `formalization.yaml` 与 `HISTORY.md` 台账）不在本 PR 范围内，另行安排。
- 未改动 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Audit/`、`statement-lock.json`、`formalization.yaml`、`HISTORY.md`、`formal_math/verification/`、`lakefile.toml`、`formal/` 与 `rust/`。

## 追平主干与第一轮返修（主控 Claude Fable 5.2 补记）

- 追平：PR #2563 于 2026-12-07 合入主干后，主控把主干 `ffa1f20a528b31c8e71a733b2d13e6b1436b5ecb` 合并进本分支（提交 `fdd0948895bb9553ca115791d0e28dbb05bb3919`，无冲突）。上文「七步闸门实测结果」的 93 模块读数取自作者归档的追平前运行。
- 第一轮非作者核验（`gpt-6.2-astra`）在 `fdd0948895bb9553ca115791d0e28dbb05bb3919` 上给出 `BLOCK`：七步闸门全绿（104 个模块，3562 条锁行，声明锁零差分），127 条定理与见证陈述保真，零 `sorry`、零 `native_decide`、零自定义公理；阻塞项是五处文档与正文的事实订正和一处候选定义放置与票面条款不符。记录在分支 `wip/fm-pre-research-mirror` 提交 `a28888da3d795526c3193db1e9fdd38c2e68c3ab` 的 `pre-research/fm-pre-verify-2568-r1/核验.md`。
- 返修（主控，提交 `99d131772b3d81f861954268bcaf5eaebfb780bd`）：
  1. `DivergenceLimitsBoundedTerm` 模块说明：单层等价补上「该层的层界等于统一界」的前提，有限层深一句写明统一界取 `maxUpTo boundFn K`。
  2. `DivergenceLimitsInternalBranch` 模块说明：B4 在有连接段时只是让起点满足 `prev.stop < z.start`，其余取窗守卫也通过时才得到入枢窗。
  3. `Fm2556SmallToBigWitnesses`：`bigZ3` 的核由 `[9, 10]` 订正为 `[8, 10]`。
  4. `Fm2556ExtremeRefWitnesses` 与 `DivergenceLimitsExtremeRef`：两个见证改写为能解析的全限定名 `ChanTest.Fm2556ExtremeRefWitnesses.Poly.alternatingJoined`、`ChanTest.Fm2556InternalBranchWitnesses.P25.realTrendSeparation`；出核反例是三个，检验两条蕴含。
  5. 两条与主干同题的定理改为引用主干证明（见上文重叠清单的补充）。
  6. 候选定义的放置：票 #2565 的条款已由主控修订为「仅供见证使用的候选放在 `ChanTest/`；一般性定理的陈述直接依赖的候选允许放在 `Chan.Proofs.DivergenceLimits*` 专属命名空间，均不进 `Chan/Defs/`」，本 PR 的放置与修订后的条款一致。
- 补充作者列出的五处适配，核验另查出几处同样不改陈述的差异：删除未用的 `hmin`、一处 `ring` 改为 `linarith`、`unboundedDepthUniform` 两支 `simp` 的展开项调整、`Poly` 七段换用经 `rfl` 验证相等的本地构造器。
- 「入库文件汇总」表的行数与合计已按返修后的文件更新（`DivergenceLimitsInternalBranch` 616 行，`DivergenceLimitsBoundedTerm` 343 行，合计 5147 行）。性能表里独立 `lean` 耗时与 MaxRSS 两列与作者日志一致；沙箱 `lake build` 耗时一列与作者归档的七步日志不是同一次运行，归档日志里的对应读数依表中顺序为 804ms、982ms、738ms、671ms、548ms、628ms、2.1s、1.5s、1.3s、1.3s（运行头 `92bbdf8b5579e765a2d8ed9babf10deb2ab2ecba`）。
- 现头 `99d131772b3d81f861954268bcaf5eaebfb780bd`，基线 `ffa1f20a528b31c8e71a733b2d13e6b1436b5ecb`，`git patch-id --stable` 为 `fcf550bbcfec619424ec53126f819d4f3f9789d8`。返修后主控在 SafeCode VPS 的沙箱里做过一次 `lake build --wfail`（3752 个任务，退出码 0）；现头的完整七步闸门由第二轮非作者核验重跑。
- 第二轮非作者核验（`gpt-6.2-astra`）在 `99d131772b3d81f861954268bcaf5eaebfb780bd` 上确认第一轮六个阻塞项均已解除：七步闸门全绿（104 个模块，3752 项构建任务，3562 条锁行，声明锁零差分），127 条陈述与去向表不变，两条同题定理的名称和陈述不变、证明体引用主干定理。该轮裁定仍为 `BLOCK`，原因是本正文两处与现头不符（重叠清单一节仍写不导入 #2563 的模块；文档串声明名的计数仍是返修前的 53 个，现头是 57 个）。两处已按核验给的文字订正，代码未动，头、基与 `patch_id` 不变。记录在分支 `wip/fm-pre-research-mirror` 提交 `01e5d349963f6d82bcddfa9b4f0427b15c483e87` 的 `pre-research/fm-pre-verify-2568-r2/核验.md`。

作者模型：gemini-4-neon（返修提交与本节由主控 Claude Fable 5.2 所作）。

