Refs #2557

## 概述

本 PR（角色 `proof`）将票 #2320、#2321、#2322 三个声明包的分离路径回归断言、收口独审证出的一般性定理、具体见证、研究库模型否证、Mac 本机历史回归原件 `Fm10dRegression.lean`（全部 92 条断言）以及有界预算穷举整理入库至 `formal_math/`，不搬入旧盲写稿或历史 `Fm10cSeparation.lean`、`Fm10dSeparation.lean`、`Fm10eSeparation.lean`，不触碰旧目录 `formal/` 与 `rust/`，不改动 `statement-lock.json` 与任何受锁定义。

### 放置约定与技术说明

- **研究库模型否证放置**：沿用主干既有分层（`ChanDyn/` 存放模型与定义，`ChanTest/` 存放见证、回归与反模型，如 `ChanTest/DynamicsCrossingWitnesses.lean`），将 `ChanDyn.ThrustModel`、`ChanDyn.WellModel` 与 `ChanDyn.AsyncAgentSystem` 的否证与回归统一置入 `ChanTest/Closeout2322Regressions.lean` 与 `ChanTest/Closeout2322Witnesses.lean`。
- **`Fm10dRegression.lean` 拆分原因**：作者记录单文件包含 92 条定理核检在 `--as=64GiB --nproc=1024` 下创建线程失败（`failed to create thread: Resource temporarily unavailable`，Lean 退出码 134）；拆分为 `ChanTest/Fm10dBaseRegressions.lean`（前 46 条）与 `ChanTest/Fm10dBaseRegressionsB.lean`（后 46 条）后，沙箱实测分别耗时 11 秒与 6.8 秒通过。
- **价格类型推广情况**：
  - 真正推广 5 条：`Chan.Proofs.TowerCloseout.ofTowerStage_closingDir_eq`、`carryNine_ordinary_unconfirmed`、`carryNine_beforeCap_unconfirmed`；`Chan.Proofs.DivergenceCloseout.weakSafety_imp_unbounded`、`weakSafety_exit_in_third_leg`。两条 `PenSublist`（`Chan.Proofs.PenSublist.penPivots_subset_scanLocalFractals`、`penPivots_sublist`）在独审原件已对 `{P : Type u} [LinearOrder P]` 成立，本次保持多态。
  - 因主干定义接口固定在 `ℚ` 上而保持 `ℚ` 的一般定理：`maAvgForce_eq_abs_signed_of_sameSide`、`maSignedArea_eq_endpointDiff`（依赖 `Chan.Proxy.Ema`/`MaArea` 的 `ℕ → ℚ` 接口）；`divTouchedCore_imp_crossedCore`、`nestedDivChain_of_strict`、`nestedDivChain_erase`、`last_scope_is_singleton`、`second_branch_entry_always_none`（依赖 `DivAnalysis`/`sameScope`/`DivFrame` 的 `ℚ` 接口）；`third_leg_of_observed`（依赖 `Chan.Proofs.RealEndpoints.bounds_eq_some_iff` 的 `ℚ` 接口）。
- **`Exhaustive.lean` 范围与读数**：入库至 `ChanExplore/PenBudgetExhaustive.lean`。保留通用纯函数 `summarizeAllForLen` 与 `summarizeInclusionFreeForLen`，历史程序在长度 0 至 6 的全部 55,987 串上共运行 447,896 次；本模块在构建预算内以两个内核定理覆盖（模块沙箱构建约 27 至 28 秒）：
  1. 三价档（`0, 1, 2` 共 6 种闭区间）、长度 0 至 3 的全部串（259 串、2,072 次运行，覆盖 4 条笔规则与 2 种破平共 8 组合），全部收敛至 `penRepair` 不动点（失败数 0）；
  2. 三价档、长度 0 至 6 的全部相邻无包含串（763 串、6,104 次运行），全部收敛至不动点（失败数 0），实测最大修补步数为 1，长度 5 与长度 6 分别有 480 次与 1,496 次（合计 1,976 次）发生 1 步修补。
  两域重叠 392 次（长度 0 至 3 的 49 条相邻无包含串）；余下长度 4 至 6 且至少一对相邻区间有包含的 440,112 次不在内核定理内（可在包外以 `lake env lean --run` 调用 `summarizeAllForLen` 复跑）。上述有限域读数均不构成任意长度或任意合并跨度的一般预算定理。

## 新增文件汇总（11 个文件，228 条公开定理，26 条私有定理）

| 主干路径 | 命名空间 | 行数 | 公开定理数 | 私有定理数 |
|---|---|---:|---:|---:|
| `formal_math/Chan/Proofs/TowerCloseout.lean` | `Chan.Proofs.TowerCloseout` | 74 | 3 | 0 |
| `formal_math/Chan/Proofs/PenSublist.lean` | `Chan.Proofs.PenSublist` | 286 | 2 | 8 |
| `formal_math/Chan/Proofs/DivergenceCloseout.lean` | `Chan.Proofs.DivergenceCloseout` | 317 | 10 | 3 |
| `formal_math/ChanTest/Closeout2320Regressions.lean` | `ChanTest.Closeout2320Regressions` | 759 | 44 | 0 |
| `formal_math/ChanTest/Closeout2320Witnesses.lean` | `ChanTest.Closeout2320Witnesses` | 212 | 4 | 0 |
| `formal_math/ChanTest/Closeout2321Regressions.lean` | `ChanTest.Closeout2321Regressions` | 271 | 17 | 0 |
| `formal_math/ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions` | 395 | 46 | 0 |
| `formal_math/ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB` | 333 | 46 | 0 |
| `formal_math/ChanTest/Closeout2322Regressions.lean` | `ChanTest.Closeout2322Regressions` | 1946 | 48 | 15 |
| `formal_math/ChanTest/Closeout2322Witnesses.lean` | `ChanTest.Closeout2322Witnesses` | 551 | 6 | 0 |
| `formal_math/ChanExplore/PenBudgetExhaustive.lean` | `ChanExplore.PenBudgetExhaustive` | 127 | 2 | 0 |
| **合计** | | **5271** | **228** | **26** |

## 材料逐文件逐条去向表与新旧名对照

### 一、来源票 #2320（`5884d56ca20b911b724ae43faac7fbcdc3a7b903`）

#### 1. `Reachability.lean`（5 条）与 `ReachableTrend.lean`（3 条）

| 源文件 | 原声明名 | 去向（主干路径与新声明名） | 说明 |
|---|---|---|---|
| `Reachability.lean` | `Audit2320.fromTowerClosing` | `Chan/Proofs/TowerCloseout.lean`：`Chan.Proofs.TowerCloseout.ofTowerStage_closingDir_eq` | 推广至 `{P : Type u} [LinearOrder P]`，与 `ReachableTrend.lean` 同名定理去重 |
| `Reachability.lean` | `Audit2320.ordinaryUnconfirmed` | `Chan/Proofs/TowerCloseout.lean`：`Chan.Proofs.TowerCloseout.carryNine_ordinary_unconfirmed` | 推广至 `{P : Type u} [LinearOrder P]` |
| `Reachability.lean` | `Audit2320.beforeCapUnconfirmed` | `Chan/Proofs/TowerCloseout.lean`：`Chan.Proofs.TowerCloseout.carryNine_beforeCap_unconfirmed` | 推广至 `{P : Type u} [LinearOrder P]` |
| `Reachability.lean` | 第 30 行匿名 `example` | `ChanTest/Closeout2320Witnesses.lean`：`ChanTest.Closeout2320Witnesses.oscillationTower_canonical_valid` | 转为具名定理 |
| `Reachability.lean` | `Audit2320.reachableOscillation` | `ChanTest/Closeout2320Witnesses.lean`：`ChanTest.Closeout2320Witnesses.oscillationBuy_flip_reachable` | 深度 1 的存在例；该处读法待 #2555 裁定 |
| `ReachableTrend.lean` | `Audit2320Trend.fromTowerClosing` | 已去重，合并入 `Chan/Proofs/TowerCloseout.lean`：`Chan.Proofs.TowerCloseout.ofTowerStage_closingDir_eq` | 与 `Reachability.lean` 中同名定理逐字一致 |
| `ReachableTrend.lean` | `Audit2320Trend.canon` | `ChanTest/Closeout2320Witnesses.lean`：`ChanTest.Closeout2320Witnesses.trendTower_canonical_valid` | 独审对 F3 的规范塔补证（86 段规范塔合法性与规范性） |
| `ReachableTrend.lean` | `Audit2320Trend.flipReachable` | `ChanTest/Closeout2320Witnesses.lean`：`ChanTest.Closeout2320Witnesses.trendFirstBuy_flip_reachable` | 独审对 F3 的规范塔补证（深度 1 的存在例）；该处读法待 #2555 裁定 |

#### 2. `Regressions.lean`（sha256 `ef029ec9…`，共 44 条，全部入库至 `formal_math/ChanTest/Closeout2320Regressions.lean`）

| 原声明名（`AuditRegression.*`） | 历史见证/定理 | 新声明名（`ChanTest.Closeout2320Regressions.*`） | 备注 |
|---|---|---|---|
| `w1` | W1 / `w1_revision_count` | `w1_revision_count` | 现行取值 |
| `w4mirror` | W4 / `w4_empty_direction` | `w4_empty_direction` | 现行取值 |
| `w4unique` | W4 / `w4_astra_empty_unique` | `w4_empty_unique` | 结构消去 |
| `w5a` | W5a / `w5a_non_extremal_joint` | `w5a_non_extremal_joint` | 现行取值 |
| `w5b` | W5b / `w5b_astra_unique_lift` | `w5b_unique_lift` | 主干已有 `Zigzag.toAltSeq_injective`，此为单段回归 |
| `w5bData` | W5b / `w5b_opus_two_lifts` | `w5b_opus_two_lifts_reverse_contrast` | 反向对照（旧稿私有遗忘映射在主干不存在） |
| `w7` | W7 / `w7_empty_and_reversed_blocks` | `w7_empty_and_reversed_blocks` | 现行取值 |
| `w8a` | W8a / `w8a_continuous_buy` | `w8a_continuous_buy` | 现行取值 |
| `w8b` | W8b / `w8b_continuous_sell` | `w8b_continuous_sell` | 现行取值 |
| `w8seedOnly` | W8 种子覆盖对照 | `w8_seed_only_not_destroyed` | 三段覆盖 `destroyed = false` |
| `w9b` | W9b / `w9b_seeded_prefix_stability` | `w9b_seeded_prefix_stability` | 现行取值 |
| `w9c` | W9c / `w9c_extension_count_not_block_length` | `w9c_extension_count_not_block_length` | 现行取值 |
| `w9d` | W9d / `w9d_later_seed_breaks_tail_monotonicity` | `w9d_deterministic_blocks` | 现行取值 |
| `w9dTail` | W9d / `w9d_refutes_opus_tail_exhaust` | `w9d_tail_nonmonotonic` | 现行取值 |
| `w10a` | W10a / `w10a_even_block_before_another` | `w10a_even_block_before_another` | 几何升层方向 |
| `w10aRule` | W10a 规则合法性对照 | `w10a_nocap_rule_ranks` | `noCapRule` 两块分别 `some 0` 与 `none` |
| `w10b` | W10b / `w10b_legal_nonpreferred_seed_split` | `w10b_legal_nonpreferred_seed_split` | 现行取值 |
| `w11a` | W11a / `w11a_nine_with_disjoint_hulls` | `w11a_nine_with_disjoint_hulls` | 现行取值 |
| `w11b` | W11b / `w11b_non_seed_lead` | `w11b_non_seed_lead` | 现行取值 |
| `w11c` | W11c / `w11c_core_break_without_retest` | `w11c_core_break_without_retest` | 现行取值 |
| `w11d` | W11d / `w11d_gap_pullback_upgrades` | `w11d_gap_pullback_upgrades` | 现行取值 |
| `w14a` | W14a / `w14a_continuous_leave` | `w14a_continuous_leave` | 现行取值 |
| `w14b` | W14b / `w14b_gap_leave_requires_progress` | `w14b_gap_leave_requires_progress` | 现行取值 |
| `w17aPoint` | W17a / `w17a_core_vs_hull_buy` | `w17a_core_vs_hull_buy` | 恒真 `StrengthJudge` |
| `w17sellPoint` | W17a / `w17a_core_vs_hull_sell` | `w17a_core_vs_hull_sell` | 由买例作 `x ↦ 60 - x` 得到的卖侧：切点 8 一卖为真，切点 10 二卖为真。 |
| `w18Point` | W18 / `w18_touch_zg_is_not_merged` | `w18_touch_zg_is_not_merged` | 强度 `some .intermediate` |
| `w17bFake` | W17b / `w17b_fabricated_prev_and_underflow` | `w17b_fabricated_prev_and_underflow` | 单枢账本盘整 |
| `w17bPriorGate` | W17b / `w17b_prior_before_first_center` | `w17b_prior_before_first_center` | 仅连接段有效 |
| `w19a` | W19a / `w19a_third_segment_is_leave` | `w19a_third_segment_is_leave_current` | 原四段放宽已被 B-11 改回五段，断言现行取值 |
| `w19b` | W19b / `w19b_third_segment_leaves_up` | `w19b_third_segment_leaves_up_current` | 原四段放宽已被 B-11 改回五段，断言现行取值 |
| `w19c` | W19c / `w19c_depth_zero_routes_to_pseudo` | `w19c_depth_zero_routes_to_pseudo` | 区分覆盖 `[0,3)` 与 `[0,4)` |
| `w20a` | W20a / `w20a_oscillation_waits_for_reversal` | `w20a_oscillation_waits_for_reversal` | 现行取值 |
| `w20b` | W20b（对撞报告 428 行） | `w20b_gap_reversal_confirmed` | 跳空反转确认 |
| `w20c` | W20c（对撞报告 429 行） | `w20c_sell_touch_unconfirmed` | 卖侧触边未确认 |
| `w2` | W2（对撞报告 271 至 276 行） | `w2_sample_candidates` | 有限样本去重 |
| `w2exact` | W2 精确像 | `w2_exact_image_contains_two` | 经 `exactImage` 证明 |
| `w3` | W3（对撞报告 278 至 283 行） | `w3_small_model_compress` | 小模型压缩 |
| `w6` | W6（对撞报告 298 至 303 行） | `w6_non_zero_anchored_nested` | 非零锚切点链 |
| `w6empty` | W6 非空性 | `w6_cutchain_nonempty` | 切点链非空 |
| `w9a` | W9a（对撞报告 324 行） | `w9a_coarsen_out_of_bounds` | 越界 `coarsen = none` |
| `w12` | W12（对撞报告 362 至 366 行） | `w12_same_level_depth_dispatch` | 三个独立 `rank` 查询 |
| `w13` | W13（对撞报告 368 至 373 行） | `w13_nocap_continuous_vs_unretested` | `noCapRule` 连续破坏与无回试 |
| `w15` | W15（对撞报告 382 至 387 行） | `w15_phase_at_boundaries` | `phaseAt` 边界取值 |
| `w16` | W16（对撞报告 389 至 393 行） | `w16_breakout_retest_switches` | `BreakoutRetest` 开关组合 |

### 二、来源票 #2321（`a04d281f7fdb58560ea898604c252f7964b91477` 及 Mac 本机原件）

#### 1. `Sublist.lean`（sha256 `4f6b3e27…`，2 条公开与 8 条私有）、`R9Tracking.lean`（1 条）、`Exhaustive.lean`

| 源文件 | 原声明名 | 去向（主干路径与新声明名） | 说明 |
|---|---|---|---|
| `Sublist.lean` | `AuditSublist.members` | `Chan/Proofs/PenSublist.lean`：`Chan.Proofs.PenSublist.penPivots_subset_scanLocalFractals` | 一般定理，原件已对 `{P : Type u} [LinearOrder P]` 成立，本次保持多态 |
| `Sublist.lean` | `AuditSublist.penPivots_sublist` | `Chan/Proofs/PenSublist.lean`：`Chan.Proofs.PenSublist.penPivots_sublist` | 一般定理，原件已对 `{P : Type u} [LinearOrder P]` 成立，本次保持多态 |
| `Sublist.lean` | `AuditSublist.link`（私有） | `Chan/Proofs/PenSublist.lean`：`Chan.Proofs.PenSublist.linkPivot_mem`（私有） | 私有引理映射 |
| `Sublist.lean` | `AuditSublist.rew`（私有） | `Chan/Proofs/PenSublist.lean`：`Chan.Proofs.PenSublist.rewindPivots_mem`（私有） | 私有引理映射 |
| `Sublist.lean` | `AuditSublist.step`（私有） | `Chan/Proofs/PenSublist.lean`：`Chan.Proofs.PenSublist.stepPivots_mem`（私有） | 私有引理映射 |
| `Sublist.lean` | `AuditSublist.folded`（私有） | `Chan/Proofs/PenSublist.lean`：`Chan.Proofs.PenSublist.foldl_stepPivots_mem`（私有） | 私有引理映射 |
| `Sublist.lean` | `AuditSublist.repair`（私有） | `Chan/Proofs/PenSublist.lean`：`Chan.Proofs.PenSublist.penRepair_subset`（私有） | 私有引理映射 |
| `Sublist.lean` | `AuditSublist.saturated`（私有） | `Chan/Proofs/PenSublist.lean`：`Chan.Proofs.PenSublist.saturatePivots_subset`（私有） | 私有引理映射 |
| `Sublist.lean` | `AuditSublist.scanOrder`（私有） | `Chan/Proofs/PenSublist.lean`：`Chan.Proofs.PenSublist.scanFractalsFrom_pairwise_first`（私有） | 私有引理映射 |
| `Sublist.lean` | `AuditSublist.orderedSub`（私有） | `Chan/Proofs/PenSublist.lean`：`Chan.Proofs.PenSublist.sublist_of_pairwise_subset`（私有） | 私有引理映射 |
| `R9Tracking.lean` | `R9Tracking.rejected` | `ChanTest/Closeout2321Regressions.lean`：`ChanTest.Closeout2321Regressions.r9_internal_stack_tracking` | R-9 内部栈核验 |
| `Exhaustive.lean` | `Exhaustive.report` / `main` | `ChanExplore/PenBudgetExhaustive.lean`：`budget_all_words_len_0_to_3`、`budget_inclusionFree_len_0_to_6` 及纯函数 `summarizeAllForLen`、`summarizeInclusionFreeForLen` | 历史程序在长度 0 至 6 的全部 55,987 串上共运行 447,896 次；两内核定理覆盖长度 0 至 3 全部串（2,072 次）和长度 0 至 6 相邻无包含串（6,104 次），两域重叠 392 次；余下长度 4 至 6 且至少一对相邻区间有包含的 440,112 次不在内核定理内，可包外复跑 |

#### 2. `Regression.lean`（sha256 `21babe24…`，共 16 条，全部入库至 `formal_math/ChanTest/Closeout2321Regressions.lean`）

| 原声明名（`Regression.*`） | 历史见证/定理 | 新声明名（`ChanTest.Closeout2321Regressions.*`） | 备注 |
|---|---|---|---|
| `w1_ok` | W1 / `sep_klineNormalize_pending` | `w1_klineNormalize_lengths` | 现行取值 |
| `w2_ok` | W2 / `sep_classifyTriple_domain_and_dual` | `w2_classifyTriple_domain_and_dual` | 现行取值 |
| `w3_ok` | W3 / `sep_retainedFractal_shared_bar` | `w3_shared_bar_not_separated` | 现行取值 |
| `w3_empty` | W3 空类型证伪 | `w3_retainedFractal_empty` | 现行取值 |
| `w4_ok` | W4 / `sep_disjointFractalPenRule_default` | `w4_disjointFractalPenRule_default` | 现行取值 |
| `w5_ok` | W5a、W5b / `sep_validPenPair_envelope_and_dual` | `w5_validPenPair_envelope_and_dual` | W5b 旧真值融合时已变，断言现行取值 |
| `w6_ok` | W6a、W6b / `sep_validPenDecomp_empty_and_skip` | `w6_validPenDecomp_empty_and_skip` | 现行取值 |
| `w7a_ok` | W7a / `sep_parsePens_tie_break` | `w7a_parsePens_tie_break` | 现行取值 |
| `w7b_ok` | W7b / `sep_parsePens_contradiction_backtrack` | `w7b_parsePens_contradiction_backtrack` | 现行取值 |
| `w7c_ok` | W7c / `sep_parsePens_nonunique_saturated` | `w7c_parsePens_nonunique_saturated` | 现行取值 |
| `w8_ok` | W8a、W8b / `sep_penOnlineState_empty_and_sticky` | `w8_penOnlineState_empty_and_sticky` | 现行取值 |
| `w10_ok` | W10 / `sep_stdFeatureSeq_cascade_inclusion` | `w10_stdFeatureSeq_cascade_inclusion` | 现行取值 |
| `w9_11_12_ok` | W9、W11、W12a/b/c / `sep_segment_forward_and_parse` | `w9_11_12_segment_forward_and_parse` | 现行五元组投影 |
| `w13_ok` | W13 / `sep_segmentBase_end_to_end` | `w13_segmentBase_end_to_end` | 现行取值 |
| `w14_15_ok` | W14、W15 / `sep_fractalDirect_and_klineOverlap` | `w14_15_fractalDirect_and_klineOverlap` | 现行取值 |
| `w16_ok` | W16a、W16b / `sep_tickBase_flat_span` | `w16_tickBase_flat_span` | 现行取值 |

#### 3. Mac 本机历史回归原件 `Fm10dRegression.lean`（599 行，sha256 `a29a2ad8b66dfc8c09cb2ced0c0282bf17cdbec009be705ffa30d4a618393a31`，保留原有 9 个定理名并将 83 个匿名 `example` 命名，合计 92 条完整入库）

<details>
<summary>展开全部 92 条断言逐行去向表（46 条入 <code>Fm10dBaseRegressions.lean</code>，46 条入 <code>Fm10dBaseRegressionsB.lean</code>）</summary>

| 原文件行号与原名 | 主干文件 | 新声明名 |
|---|---|---|
| 第 39 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w1_klineNormalize_barKeys` |
| 第 41 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w1_klineNormalize_inclusionFree` |
| 第 42 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w1_klineNormalize_equal_cascade` |
| 第 44 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w1_klineNormalize_mirror_ok` |
| 第 48 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w2_classifyTriple_none_cases` |
| 第 51 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w2_classifyTriple_rising_falling_dual` |
| 第 59 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w3_scanLocalFractals_and_mirror` |
| 第 62 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w3_parsePens_zero_rule_empty` |
| 第 63 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w3_retainedFractal_shared_bar_false` |
| 第 69 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w4_disjointFractalPenRule_counts` |
| 第 80 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w5a_rejects_midway_break` |
| 第 91 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w5b_empty_envelope_rejects_both_sides` |
| 第 96 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w6a_rejects_empty_decomp` |
| 第 97 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w6b_rejects_skipped_interior` |
| 第 112 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w7a_parsePens_tie_break` |
| 第 113 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w7b_parsePens_backtrack` |
| 第 114 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w7c_parsePens_default_output` |
| 第 115 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w7c_alternate_chain_valid` |
| 第 147 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w3_to_w7c_dualPenOK` |
| 第 153 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w8a_w8b_w8Pending_onlineState` |
| 第 159 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w8_onlineState_code_values` |
| 第 178 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w9_parseSegments_strict_vs_relaxed` |
| 第 182 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w9Pivot_parseSegments_configs` |
| 第 192 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w10_stdFeatureSeq_dual_and_boundary` |
| 第 197 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w11_segmentOfPens_rejects_three_pens` |
| 第 202 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w12_parseSegments_main_cases` |
| 第 206 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w12a_standardizeSegment` |
| 第 212 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w9_to_w12c_segDualOK` |
| 第 229 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.multiRewind_pen_backtrack` |
| 第 241 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w7c_w5a_time_reversal_edges` |
| 第 248 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w13_segmentBase_w9_end_to_end` |
| 第 254 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w13_segmentBase_w12a_end_to_end` |
| 第 258 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.baseLevel_atMost_segments` |
| 第 266 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w14_fractalDirectBase_policies_and_dual` |
| 第 269 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w15_klineOverlapBase_empty_and_w14_dual` |
| 第 280 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.w16_tickBase_spans_and_dual` |
| 第 300 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.badRewind_pens_all_runs` |
| 第 303 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.badRewindWithB0_pens_all_runs` |
| 第 313 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.badRewind_segmentBase_all_rules` |
| 第 317 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.badRewind_take15_dualPenOK` |
| 第 318 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.badRewind_full_dualPenOK` |
| 第 319 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.badRewindWithB0_take20_dualPenOK` |
| 第 320 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.badRewindWithB0_full_dualPenOK` |
| 第 326 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.tieDrop_earlier_and_later_pens` |
| 第 329 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.tieDropEarlier_dualPenOK` |
| 第 330 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressions.lean` | `ChanTest.Fm10dBaseRegressions.tieDropLater_dualPenOK` |
| 第 335 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.tieDropEarlierOscillates_prefix_stability` |
| 第 339 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.tieDropEarlierOscillates_dualPenOK` |
| 第 343 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.interiorTie_valid_edges` |
| 第 345 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.interiorTie_oldPen_tie_break` |
| 第 347 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.interiorTie_dualPenOK` |
| 第 351 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.loneAnchor_pens_and_dual` |
| 第 365 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.saturatePivots_repairs_tieDropEarlier` |
| 第 368 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.saturatePivots_repairs_tieDropLater` |
| 第 372 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.badRewind_segmentBase_eq_take15` |
| 第 380 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.badRewind_onlineMirrored` |
| 第 381 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.tieDrop_family_onlineMirrored` |
| 第 385 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.w4_to_w8Pending_all_runs_dualPenOK` |
| 第 388 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.w7b_multiRewind_all_runs_dualPenOK` |
| 第 390 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.w8a_mirror_onlineState_none` |
| 第 391 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.interiorTie_newPen_tie_break` |
| 第 424 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.equalRewindDestroy_pens_all_runs` |
| 第 428 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.badRewindEq_pens_and_segments` |
| 第 433 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.badRewindEqWithB0_pens_and_segments` |
| 第 443 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.equalPassThroughWithB4_pens_segments_and_trace` |
| 第 451 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.equalPassThroughWithB4_take27_onlineMirrored` |
| 第 454 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.equalPassThroughWithB4_take29_full_onlineMirrored` |
| 第 469 行（`Fm10dRegression.fable_tieDropEarlier`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.fable_tieDropEarlier` |
| 第 473 行（`Fm10dRegression.fable_tieDropLater`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.fable_tieDropLater` |
| 第 477 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.fable_tieDrop_all_runs_and_dual` |
| 第 490 行（`Fm10dRegression.fable_F2`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.fable_F2` |
| 第 493 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.fable_F2_saturated_but_dominated_and_history` |
| 第 508 行（`Fm10dRegression.fable_W8c`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.fable_W8c` |
| 第 509 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.w8d_take11_online` |
| 第 510 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.w8d_take12_online` |
| 第 511 行（`Fm10dRegression.fable_W8d_13`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.fable_W8d_13` |
| 第 512 行（`Fm10dRegression.fable_W8d_14`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.fable_W8d_14` |
| 第 513 行（`Fm10dRegression.fable_W8d_15`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.fable_W8d_15` |
| 第 516 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.w8Equal_online` |
| 第 518 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.w8_extended_family_onlineMirrored` |
| 第 526 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.f4_tie_changes_pen_count` |
| 第 532 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.f7_take7_tie_agrees` |
| 第 534 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.f7_full_tie_diverges` |
| 第 536 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.f7_dualPenOK` |
| 第 543 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.explicitDecomps_valid_and_invalid_with_dual` |
| 第 549 行（`Fm10dRegression.fable_rangeStep`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.fable_rangeStep` |
| 第 550 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.rangeStep_all_orientations` |
| 第 557 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.w15_w15x_klineOverlapBase_empty_all` |
| 第 570 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.f1_f3_f5_f9_f10_boundary_locks` |
| 第 581 行（`Fm10dRegression.fable_rewindStrictDominance`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.fable_rewindStrictDominance` |
| 第 588 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.allowedRewinds_equal_endpoints_valid` |
| 第 596 行（匿名 `example`） | `ChanTest/Fm10dBaseRegressionsB.lean` | `ChanTest.Fm10dBaseRegressionsB.w8Touch_equal_touch_not_flip` |

</details>

### 三、来源票 #2322（`236b9fb291b0edce99c365d021e1742fc8db86e0`）

#### 1. `Lemmas.lean`（sha256 `4298b733…`，9 条公开与 2 条私有）、`Scope.lean`（1 条公开与 1 条私有）、`Internal.lean`（1 条）、`inventory/CloseoutWitnesses.lean`（6 条）

| 源文件 | 原声明名 | 去向（主干路径与新声明名） | 说明 |
|---|---|---|---|
| `Lemmas.lean` | `Audit2322.Lemmas.maAvgForce_eq_abs_signed_of_sameSide` | `Chan/Proofs/DivergenceCloseout.lean`：`Chan.Proofs.DivergenceCloseout.maAvgForce_eq_abs_signed_of_sameSide` | 同名入库，价格类型 `ℚ` |
| `Lemmas.lean` | `Audit2322.Lemmas.maSignedArea_eq_endpointDiff` | `Chan/Proofs/DivergenceCloseout.lean`：`Chan.Proofs.DivergenceCloseout.maSignedArea_eq_endpointDiff` | 同名入库，显式带 `1 ≤ s` 与 `s ≤ e` |
| `Lemmas.lean` | `Audit2322.Lemmas.divTouchedCore_imp_crossedCore` | `Chan/Proofs/DivergenceCloseout.lean`：`Chan.Proofs.DivergenceCloseout.divTouchedCore_imp_crossedCore` | 同名入库，价格类型 `ℚ` |
| `Lemmas.lean` | `Audit2322.Lemmas.nestedDivChain_of_strict` | `Chan/Proofs/DivergenceCloseout.lean`：`Chan.Proofs.DivergenceCloseout.nestedDivChain_of_strict` | 同名入库，价格类型 `ℚ` |
| `Lemmas.lean` | `Audit2322.Lemmas.transR`（私有） | `Chan/Proofs/DivergenceCloseout.lean`：`Chan.Proofs.DivergenceCloseout.chainStep_trans`（私有） | 私有引理映射 |
| `Lemmas.lean` | `Audit2322.Lemmas.adjacent`（私有） | `Chan/Proofs/DivergenceCloseout.lean`：`Chan.Proofs.DivergenceCloseout.adjacent_iff_pairwise`（私有） | 私有引理映射 |
| `Lemmas.lean` | `Audit2322.Lemmas.nestedDivChain_erase` | `Chan/Proofs/DivergenceCloseout.lean`：`Chan.Proofs.DivergenceCloseout.nestedDivChain_erase` | 同名入库，价格类型 `ℚ` |
| `Lemmas.lean` | `Audit2322.Lemmas.weakSafety_imp_unbounded` | `Chan/Proofs/DivergenceCloseout.lean`：`Chan.Proofs.DivergenceCloseout.weakSafety_imp_unbounded` | 同名入库，推广至 `{P : Type u} [LinearOrder P]` |
| `Lemmas.lean` | `Audit2322.Lemmas.weakSafety_exit_in_third_leg` | `Chan/Proofs/DivergenceCloseout.lean`：`Chan.Proofs.DivergenceCloseout.weakSafety_exit_in_third_leg` | 同名入库，推广至 `{P : Type u} [LinearOrder P]`；文档串明示前提与未证范围 |
| `Lemmas.lean` | `Audit2322.Lemmas.third_leg_of_observed` | `Chan/Proofs/DivergenceCloseout.lean`：`Chan.Proofs.DivergenceCloseout.third_leg_of_observed` | 同名入库，`ℚ`（依赖 `bounds_eq_some_iff`） |
| `Lemmas.lean` | `Audit2322.Lemmas.reversed_interval_endpoint_counterexample` | `ChanTest/Closeout2322Regressions.lean`：`ChanTest.Closeout2322Regressions.reversed_interval_endpoint_counterexample` | 倒窗反例入 `ChanTest/` |
| `Scope.lean` | `Audit2322.start_lt_stop`（私有） | `Chan/Proofs/DivergenceCloseout.lean`：`Chan.Proofs.DivergenceCloseout.center_start_lt_stop`（私有） | 私有引理映射 |
| `Scope.lean` | `Audit2322.last_scope_is_singleton` | `Chan/Proofs/DivergenceCloseout.lean`：`Chan.Proofs.DivergenceCloseout.last_scope_is_singleton` | L2，同名入库；#2556 已裁定：内部反转支登记未决，保持现行，现行写法仅经再离窗返回 |
| `Internal.lean` | `Audit2322.internal_reachable` | `ChanTest/Closeout2322Witnesses.lean`：`ChanTest.Closeout2322Witnesses.internal_reversal_reachable` | L2，再离窗触发内部反转正例；#2556 已裁定：内部反转支登记未决，保持现行，现行写法仅经再离窗返回 |
| `CloseoutWitnesses.lean` | `Closeout2322.wit_k3_reference_set_gap` | `ChanTest/Closeout2322Witnesses.lean`：`ChanTest.Closeout2322Witnesses.wit_k3_reference_set_gap` | L1/K-3 参照集；#2556 已裁定：四种参照集读法并列登记，主干保持现行 |
| `CloseoutWitnesses.lean` | `Closeout2322.thm_second_branch_entry_always_none` | `Chan/Proofs/DivergenceCloseout.lean`：`Chan.Proofs.DivergenceCloseout.second_branch_entry_always_none` | L2，一般性定理入 `Chan/Proofs/`；#2556 已裁定：内部反转支登记未决，保持现行，现行写法仅经再离窗返回 |
| `CloseoutWitnesses.lean` | `Closeout2322.wit_checkedChain_early_right_end` | `ChanTest/Closeout2322Witnesses.lean`：`ChanTest.Closeout2322Witnesses.wit_checkedChain_early_right_end` | L3 区间套右端点；#2556 已裁定：保留现行，建议另加右端点钉在当下的派生谓词 |
| `CloseoutWitnesses.lean` | `Closeout2322.wit_firstPoint_connector_dir_asymmetry` | `ChanTest/Closeout2322Witnesses.lean`：`ChanTest.Closeout2322Witnesses.wit_firstPoint_connector_dir_asymmetry` | L6 手构分解；待 #2555 裁定 |
| `CloseoutWitnesses.lean` | `Closeout2322.thm_returnUnderBudget_refuted_all_deadlines` | `ChanTest/Closeout2322Witnesses.lean`：`ChanTest.Closeout2322Witnesses.thm_returnUnderBudget_refuted_all_deadlines` | L11，`ChanDyn.ReturnUnderBudgetStmt` 对任意期限否证 |
| `CloseoutWitnesses.lean` | `Closeout2322.thm_overshoot_satisfies_crossing` | `ChanTest/Closeout2322Witnesses.lean`：`ChanTest.Closeout2322Witnesses.thm_overshoot_satisfies_crossing` | L11，`ChanDyn.BoundedCrossingReturn` 正例 |

#### 2. `Regression.lean`（sha256 `067eb96f…`，共 47 条公开声明与 15 条私有引理，合计 62 条，全部入库至 `formal_math/ChanTest/Closeout2322Regressions.lean`）

| 原声明名（`Audit2322.*`） | 历史见证/定理 | 主干新声明名（`ChanTest.Closeout2322Regressions.*`） | 备注 |
|---|---|---|---|
| `w1`、`w2`、`w3`、`w4`、`w5`、`w6`、`w7`、`w8`、`w9`、`w10`、`w11`、`w13`、`w14`、`w15`、`w16`、`w19`、`w25`、`w27`、`w28b`、`w29w32`、`w34w35`、`w13_combined` | 本行 22 条：18 条历史分离定理的路径改写、W3/W8/W10 三条盘点见证，以及一条 W13 合并断言。 | 同名保留于 `ChanTest.Closeout2322Regressions.*`（`w1`、`w2`、`w3`、`w4`、`w5`、`w6`、`w7`、`w8`、`w9`、`w10`、`w11`、`w13`、`w14`、`w15`、`w16`、`w19`、`w25`、`w27`、`w28b`、`w29w32`、`w34w35`、`w13_combined`） | 22 条公开定理，原样保留命名并补全文档串 |
| `Paper.w17a_rejects_unobserved_lower_span`、`Paper.w17b_rejects_top_without_divergence`、`Paper.w17a_literal`、`Paper.w17b_literal` | W17a、W17b | 同名保留于 `ChanTest.Closeout2322Regressions.Paper.*` | 验证下层可观察性及主链与严格链的差别；关于区间套右端点，#2556 已裁定：保留现行，建议另加右端点钉在当下的派生谓词 |
| `Paper.w18a_requires_sublevel_third_sell`、`Paper.w18a_literal`、`Paper.w18b` | W18a、W18b | 同名保留于 `ChanTest.Closeout2322Regressions.Paper.*` | 小转大相关谓词的见证；#2556 已裁定：小转大不接入 `firstPoint`，维持现行 |
| `Paper.w23_formation_deadline_separates`、`Paper.w23_unbounded_on_path`、`Paper.w23_global_unbounded_fails` | W23 | 同名保留于 `ChanTest.Closeout2322Regressions.Paper.*` | 明确区分单路径断言与全路径规格 |
| `Paper.w24_no_uniform_bound` 与第 1409 行匿名 `example` | W24 | `Paper.w24_no_uniform_bound`、`Paper.w24_prefix_values` | 匿名 `example` 转为具名定理 |
| `Paper.PullbackRegression.w26_incomparable_pullbacks` | W26 | `Paper.PullbackRegression.w26_incomparable_pullbacks` | 同名保留 |
| `Paper.clock_read`、`Paper.per_layer`、`Paper.no_uniform` | 有界终结跨层界分离（L4） | `Paper.clock_read`、`Paper.per_layer`、`Paper.no_uniform` | #2556 已裁定：统一界、按层界、指定层三种规格并列，现行定义不改 |
| `Paper.w12`、`Paper.w22`、`Paper.w28a`、`Paper.w30`、`Paper.w31`、`Paper.w33` | 其余盘点组 | 同名保留于 `ChanTest.Closeout2322Regressions.Paper.*` | W12 用修正后的合法输入 `[0,1]`、`[2,3]` |
| `Ties.laws`、`Ties.w20`、`Ties.w21` | W20、W21 | 同名保留于 `ChanTest.Closeout2322Regressions.Ties.*` | 同名保留 |
| 15 条私有引理：`bCoord_succ_zero`、`bCoord_succ_one`、`bCoord_two`、`twoStep_pow`、`twoStep_abs`、`half_lt`、`half_eventual`、`modelB_half_stable`、`periodic_not_eventual`、`bNotStable`、`modelB_period_four`、`modelB_alternating`、`Paper.w23_after_five`、`Paper.w24Start_mono`、`Paper.w24_flat` | W34/W35 异步代理模型辅助、W23/W24 回归辅助 | 相对名不变，移至 `ChanTest.Closeout2322Regressions.*`（`bCoord_succ_zero`、`bCoord_succ_one`、`bCoord_two`、`twoStep_pow`、`twoStep_abs`、`half_lt`、`half_eventual`、`modelB_half_stable`、`periodic_not_eventual`、`bNotStable`、`modelB_period_four`、`modelB_alternating`、`Paper.w23_after_five`、`Paper.w24Start_mono`、`Paper.w24_flat`） | 15 条私有引理逐名映射，陈述与证明不变 |

## 去重清单

1. **已合并去重**：票 #2320 独审中 `Reachability.lean` 的 `Audit2320.fromTowerClosing` 与 `ReachableTrend.lean` 的 `Audit2320Trend.fromTowerClosing` 陈述与证明完全相同，合并为一条推广后的通用定理 `Chan.Proofs.TowerCloseout.ofTowerStage_closingDir_eq`。
2. **`Fm10dRegression.lean` 未删减说明**：保留原有 9 个定理名，将 83 个匿名 `example` 命名；合计 92 条完整入库至 `Fm10dBaseRegressions.lean` 与 `Fm10dBaseRegressionsB.lean`，未作删除以免遗漏字段或镜像投影检查。其中与 `Closeout2321Regressions.lean` 覆盖相同历史见证编号的重叠对照如下：`W1`（`w1_klineNormalize_barKeys`）、`W2`（`w2_classifyTriple_none_cases`）、`W3`（`w3_scanLocalFractals_and_mirror`、`w3_retainedFractal_shared_bar_false`）、`W4`（`w4_disjointFractalPenRule_counts`）、`W5a/W5b`（`w5a_rejects_midway_break`、`w5b_empty_envelope_rejects_both_sides`）、`W6a/W6b`（`w6a_rejects_empty_decomp`、`w6b_rejects_skipped_interior`）、`W7a/b/c`（`w7a_parsePens_tie_break`、`w7b_parsePens_backtrack`、`w7c_parsePens_default_output`、`w7c_alternate_chain_valid`）、`W8a/b`（`w8a_w8b_w8Pending_onlineState`）、`W9/W11/W12`（`w9_parseSegments_strict_vs_relaxed`、`w11_segmentOfPens_rejects_three_pens`、`w12_parseSegments_main_cases`）、`W10`（`w10_stdFeatureSeq_dual_and_boundary`）、`W13`（`w13_segmentBase_w9_end_to_end`、`w13_segmentBase_w12a_end_to_end`）、`W14/W15`（`w14_fractalDirectBase_policies_and_dual`、`w15_klineOverlapBase_empty_and_w14_dual`）、`W16a/b`（`w16_tickBase_spans_and_dual`）。

## 见证分类清单（供后续 `decl`/`audit` 登记与台账更新用）

### (a) 同一输入上的声明或配置对照

- **来源 #2320**：
  - `w11c_core_break_without_retest` 与 `w13_nocap_continuous_vs_unretested`：在同一输入 `w11cSteps` 上对比默认档 `carryRule`（`rank = some 0`）与 `noCapRule`（`rank = none`）。
  - `w12_same_level_depth_dispatch`：对比两种 `sameLevelRule` 配置（同一 `w12Upper` 上 `sameRule0` 即 `sameLevelRule 0 noCapRule` 返回 `none`，`sameLevelRule 1 seededRule` 返回 `some 0`；另有 `sameLevelRule 1 seededRule` 在 `w9bNine` 上返回 `some 2`）。
  - `w16_breakout_retest_switches`：对比同一谓词 `BreakoutRetest` 的 `allowGapLeave` 与 `useExitEndpoint` 开关组合（在 `twoGapSteps` 上枚举四组合，在 `twoWickSteps` 上固定 `allowGapLeave = true` 对比 `useExitEndpoint = true` 与 `false`）。
- **来源 #2321**：
  - `w4_disjointFractalPenRule_default`：在同一输入 `w4` 上对比不相交修饰器 `disjointFractalPenRule` 作用于默认 `newPenRule` 与作用于 `⟨3, 0, false⟩`。
  - `r9_internal_stack_tracking`：固定 `⟨3, 0, false⟩`，在同一条边上对比打开 `disjointFractalPenRule` 与关闭不相交要求的拒绝与接受。
  - `w7a_parsePens_tie_break`、`f4_tie_changes_pen_count`、`f7_full_tie_diverges`、`interiorTie_oldPen_tie_break`、`interiorTie_newPen_tie_break`：五条破平见证，在同一输入上对比 `PenTiePolicy.preferEarlier`（取早）与 `PenTiePolicy.preferLater`（取晚）。
  - `w9_11_12_segment_forward_and_parse`、`w9_parseSegments_strict_vs_relaxed`、`w9Pivot_parseSegments_configs`：在同一输入（`w9`、`w12c`、`w9Pivot`）上对比多档 `SegRuleConfig` 配置（连同下栏 `w9_to_w12c_segDualOK`，四条回归合计覆盖四档：`.main`、`⟨.anyThreePens, .eachTurningPoint⟩`、`⟨.thirdPenBreaksFirst, .extremeVertex⟩`、`⟨.anyThreePens, .extremeVertex⟩`；按列举顺序分别使用 3、2、3、3 档，最后一条是逐档镜像等变核查）。
- **来源 #2322**：
  - `w5`（U-1）：对比无向均线力度 `maAvgForce` 与带号均线力度 `maSignedAvgForce`。
  - `w13`、`w13_combined`（U-2）：`w13` 分别验证入枢窗 `ConsolDivEntry` 和再离窗 `ConsolDivRepeat`；`w13_combined` 验证统一入口 `ConsolDiv` 在两个指名窗上均为真。统一入口检查候选窗口，任一匹配窗通过即为真。
  - `w15`（U-3）：对比越沿确认 `DivConfirmed`（`DivCrossedCore`）与落核确认 `DivTouchedCore`；研究库过冲模型 `thm_returnUnderBudget_refuted_all_deadlines` 与 `thm_overshoot_satisfies_crossing`（L11）对比 `ChanDyn.ReturnUnderBudgetStmt`（含 `BoundedReturn`）与 `ChanDyn.BoundedCrossingReturn`。
  - `Paper.w17a_rejects_unobserved_lower_span`（U-4）：在 `crossingH` 与链 `[(2, topSpan), (0, topSpan)]` 上，验证下层可观察性，并对 `validLower` 对比主链 `NestedDivChain` 与严格链 `StrictNestedDivChain`。
  - `Paper.w23_formation_deadline_separates`、`Paper.w23_unbounded_on_path`、`Paper.w23_global_unbounded_fails`（U-5）：对比有期限弱安全 `WeakSafetySpec` 与无期限对照 `UnboundedWeakSafetySpec`（并区分单路径断言与全路径规格：具体路径 `w23Price` 上成立的是无期限后件，两个全局规格在 `w23Read` 与 `w23Buy` 上均已证否）。
  - `Paper.PullbackRegression.w26_incomparable_pullbacks`（U-7）：对比一致正回复 `PullbackHyp` 与线性回复 `LinearPullbackHyp`。

### 规则调用与接口覆盖

- **来源 #2320**：
  - `w9b_seeded_prefix_stability`、`w10b_legal_nonpreferred_seed_split`：固定调用 `seededRule`（`carryNineRule { default with timing := .seeded }`）。
  - `w9c_extension_count_not_block_length`：固定调用 `carryNineRule { default with entry := .requireEntry }`。
  - `w11a_nine_with_disjoint_hulls`、`w11b_non_seed_lead`、`w11c_core_break_without_retest`、`w11d_gap_pullback_upgrades`：各自固定调用默认档 `carryRule`（`carryNineRule CarryNineParams.default`；其中 `w11c_core_break_without_retest` 与 `w13_nocap_continuous_vs_unretested` 的同输入对照见上栏 (a)）。
  - `w9d_deterministic_blocks`、`w9d_tail_nonmonotonic`：固定调用 `sameRule0`（`sameLevelRule 0 noCapRule`）。
  - `w10a_nocap_rule_ranks`：只调用 `noCapRule`。
  - 两座规范塔各自验证方向读法，不作为两种块规则在同一输入上的分离：`oscillationTower_canonical_valid` 与 `oscillationBuy_flip_reachable`（震荡买规范塔）调用 `sameLevelSearchLeadRule 0 noCapRule`；`trendTower_canonical_valid` 与 `trendFirstBuy_flip_reachable`（86 段趋势规范塔）调用 `carryNineRule { default with timing := .seeded, entry := .requireEntry }`。本 PR 的 11 个新增文件均未调用 `cleanSplitRule`。
- **来源 #2321**：
  - `ChanExplore.PenBudgetExhaustive`（`budget_all_words_len_0_to_3`、`budget_inclusionFree_len_0_to_6`）：四条笔规则（`oldPenRule`、`newPenRule`、`sixBarPenRule`、`disjointFractalPenRule newPenRule`）乘两种破平策略的批量覆盖。
  - `w9_to_w12c_segDualOK`：对 3 档 `SegRuleConfig`（`.main`、`⟨.anyThreePens, .eachTurningPoint⟩`、`⟨.anyThreePens, .extremeVertex⟩`）在六组线段样本上做逐档镜像等变核查（与上栏 `w9_11_12_segment_forward_and_parse`、`w9_parseSegments_strict_vs_relaxed`、`w9Pivot_parseSegments_configs` 四条回归合计覆盖四档；按列举顺序分别使用 3、2、3、3 档，最后一条是逐档镜像等变核查）。
  - `w13_segmentBase_end_to_end`、`w14_15_fractalDirect_and_klineOverlap`、`w16_tickBase_flat_span`（及 `Fm10dBaseRegressions` 同名组）：四类基底（`BaseTag` 构造子 `.segments`、`.directFractals`、`.klineOverlap`、`.ticks`，由 `segmentBase`、`fractalDirectBase`、`klineOverlapBase`、`tickBase` 提供对应的 `BaseInterface`）在各自输入上验证对应接口，不是四个构造器在同一输入上的对照。

### (b) 已经分设为两个观察谓词、属已裁接口回归的见证

- **来源 #2320**：`w20a_oscillation_waits_for_reversal`、`w20b_gap_reversal_confirmed`、`w20c_sell_touch_unconfirmed`：已分设为在线观察谓词（`isOscillationBuy`、`isOscillationSell`）与确认观察谓词（`isConfirmedOscillationBuy`、`isConfirmedOscillationSell`），属已裁接口回归。

### (c) #2555 待裁；#2556 已裁，按以下结论登记

- **待 #2555 裁定**：
  - `ChanTest.Closeout2320Witnesses.oscillationBuy_flip_reachable`（深度 1 的存在例，震荡买规范塔，调用 `sameLevelSearchLeadRule 0 noCapRule`）与 `ChanTest.Closeout2320Witnesses.trendFirstBuy_flip_reachable`（深度 1 的存在例，86 段趋势规范塔，独审对 F3 的规范塔补证，调用 `carryNineRule { default with timing := .seeded, entry := .requireEntry }`）：深度 1 粗段起笔、收笔与净价方向读取差异。
  - `ChanTest.Closeout2322Witnesses.wit_firstPoint_connector_dir_asymmetry`（L6，手构深度 1 合法分解）：连接段方向读取差异。
- **#2556 已裁，按以下结论登记**：
  - `ChanTest.Closeout2322Witnesses.wit_k3_reference_set_gap`（L1/K-3）：`MakesNewExtreme` 参照集范围；#2556 已裁定：四种参照集读法并列登记，主干保持现行。
  - `Chan.Proofs.DivergenceCloseout.last_scope_is_singleton`、`Chan.Proofs.DivergenceCloseout.second_branch_entry_always_none`、`ChanTest.Closeout2322Witnesses.internal_reversal_reachable`（L2）：末枢作用域与内部反转支入枢窗、再离窗；#2556 已裁定：内部反转支登记未决，保持现行，现行写法仅经再离窗返回。
  - L3 的右端点见证是 `ChanTest.Closeout2322Witnesses.wit_checkedChain_early_right_end`：当下为 6、下层右端为 5，两种现行链仍为真；#2556 已裁定：保留现行，建议另加右端点钉在当下的派生谓词。`Paper.w17a_rejects_unobserved_lower_span` 验证下层可观察性及主链与严格链的差别，列在 (a)。
  - `ChanTest.Closeout2322Regressions.Paper.per_layer`、`Paper.no_uniform`（L4）：`BoundedTerminationSpec` 跨层界；#2556 已裁定：统一界、按层界、指定层三种规格并列，现行定义不改。
  - `ChanTest.Closeout2322Regressions.Paper.w18a_requires_sublevel_third_sell`、`Paper.w18a_literal`、`Paper.w18b`：小转大相关谓词的见证；#2556 已裁定：小转大不接入 `firstPoint`，维持现行。

## 七步闸门实测结果（首个提交 `299890b4ee`，基线 `74f4d38f7e`）

以下为首个提交 `299890b4eec78045f94551165b4b5dcf9beba0bb` 的本地七步闸门实测结果（托管工作流 `formal-math-pr` 在该首个提交上亦已通过，check-run `146342768296`）。返修提交 `c7260462d6` 的复跑结果见下方「返修」一节。

命令：`python3 -I formal_math/verification/runner/run.py --repo ... --base 74f4d38f7e3ded7075ea71effb9f2c0ef46e5e47 --head 299890b4eec78045f94551165b4b5dcf9beba0bb --branch proof/2557-closeout-regressions --workdir /tmp/fm-2557-gate-r3 --packages /Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`

- 退出码：`0`（`FM RESULT GREEN 七步全绿`）
- 第 1 步 `precheck`：`GREEN`（`0.5s`，`role=proof`）
- 第 2 步 `fetch`：`GREEN`（`3.3s`，受信 840 个文件，内容 93 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树）
- 第 3 步 `auditor`：`GREEN`（`5.1s`，`sha256=f77bbec2275b612ee38f98d91f4c0e1a9cfc9f928c9cad94a716202badb11369`）
- 第 4 步 `headers`：`GREEN`（`0.1s`，93 个文件头）
- 第 5 步 `shape`：`GREEN`（`127.4s`，93 个文件分 26 组库导入，3688 条命令，118 个派生目标类节点；传递闭包 3426 个模块；1762 个外部模块通过 Lake 只读缓存核验）
- 第 6 步 `build`：`GREEN`（`60.2s`，`lake build --wfail`，3730 个作业，93 个模块均有产物，`.lake` 全部目录项合乎形状表）
- 第 7 步 `env`：`GREEN`（`6.5s`，93 个模块，3562 条锁行，与基线 `statement-lock.json` 零差分）

## 返修（按非作者核验订正文档串与 PR 正文）

- **核验裁决与依据**：非作者独立核验对首个提交 `299890b4eec78045f94551165b4b5dcf9beba0bb` 裁决 `BLOCK`（确认 253 条源声明无漏搬、无改弱，七步闸门、公理与托管 `formal-math-pr` check-run `146342768296` 均已通过；阻断项全部在文档串与 PR 正文）。核验完整记录见镜像分支 `wip/fm-pre-research-mirror` 提交 `899bb6586e2b410a84094c97bb22c177d5354e0f` 的 `pre-research/fm-pre-verify-2563/`。
- **返修范围与不变性**：返修提交 `c7260462d65f3cfcdae941e41f218b4997d980b1` 仅修改 9 个新增 Lean 文件中的文档串与来源标记，不改动任何定理的陈述、证明或定义；按嵌套块注释与行注释边界剥除注释与文档串后，全部 11 个新增 `.lean` 文件相对首个提交 `299890b4ee` 逐字相同。全部 11 个文件文档串中反引号引用的全限定声明名均经 Lean `#check` 验证存在。
- **文档串订正位置**：
  - `formal_math/Chan/Proofs/DivergenceCloseout.lean`（第 112 行反例引用改为 `ChanTest.Closeout2322Regressions.w15`；第 238、287 行补 `L2` 标记）。
  - `formal_math/ChanTest/Closeout2322Regressions.lean`（第 39 行模块头总述；第 1326 行 `w17a_rejects_unobserved_lower_span` 明确分析器与链；第 1550、1553 行 `per_layer` 与 `no_uniform` 补 `L4` 且 `no_uniform` 补齐固定参数；第 1562 行 `w22` 补齐固定参数）。
  - `formal_math/ChanTest/Closeout2322Witnesses.lean`（模块头及第 216、237、361、465、508、539 行补齐 `L2`、`L1/K-3`、`L3`、`L6`、`L11` 标记）。
  - `formal_math/ChanTest/Closeout2320Regressions.lean`（第 19 行模块头总述；第 211 行改指本模块 `sameRule0` 即主干 `sameLevelRule 0 noCapRule`；第 327 行改为对买侧价格作 `x ↦ 60 - x`；第 729 行明确固定 `allowGapLeave = true`）。
  - `formal_math/ChanTest/Closeout2320Witnesses.lean`（模块头及第 188、194 行注明 86 段趋势塔为独审对 F3 的规范塔补证）。
  - `formal_math/ChanTest/Closeout2321Regressions.lean`（第 12 行模块头总述）。
  - `formal_math/ChanTest/Fm10dBaseRegressions.lean`（第 10 行拆分原因改写为 `--as=64GiB --nproc=1024` 线程创建失败退出 134 的实测记录；第 13 行模块头总述）。
  - `formal_math/ChanTest/Fm10dBaseRegressionsB.lean`（第 23 行改写为 `keysFor` 分别等于 `oscillationKeys` 前 2、3、4、5 项）。
  - `formal_math/ChanExplore/PenBudgetExhaustive.lean`（第 14 至 20 行模块头订正历史 447,896 次、两定理覆盖、重叠 392 次与未覆盖 440,112 次）。
- **返修头七步闸门实测结果**（`role=proof`，基线 `74f4d38f7e3ded7075ea71effb9f2c0ef46e5e47`，返修头 `c7260462d65f3cfcdae941e41f218b4997d980b1`）：
  - 退出码：`0`（`FM RESULT GREEN 七步全绿`）
  - 第 1 步 `precheck`：`GREEN`（`0.6s`，`role=proof`）
  - 第 2 步 `fetch`：`GREEN`（`8.1s`，受信 840 个文件，内容 93 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树）
  - 第 3 步 `auditor`：`GREEN`（`5.0s`，`sha256=f77bbec2275b612ee38f98d91f4c0e1a9cfc9f928c9cad94a716202badb11369`）
  - 第 4 步 `headers`：`GREEN`（`0.1s`，93 个文件头）
  - 第 5 步 `shape`：`GREEN`（`126.1s`，93 个文件分 26 组库导入，3688 条命令，118 个派生目标类节点；传递闭包 3426 个模块；1762 个外部模块通过 Lake 只读缓存核验）
  - 第 6 步 `build`：`GREEN`（`60.9s`，93 个模块均有产物，`.lake` 全部目录项合乎形状表）
  - 第 7 步 `env`：`GREEN`（`6.8s`，93 个模块，3562 条锁行，与基线 `statement-lock.json` 零差分）

## 第二次返修（按第二轮核验订正正文与 #2556 口径，并追平主干）

- **第二轮核验裁决与依据**：非作者独立核验对头 `c7260462d65f3cfcdae941e41f218b4997d980b1` 裁决 `BLOCK`（确认 253 条源声明全部有去向、11 个 Lean 文件非注释内容逐字未变、七步闸门通过、上一轮文档串问题均已改到位；阻断只在 PR 正文三处，并附 #2556 已关闭的时效备注）。核验完整记录见镜像分支 `wip/fm-pre-research-mirror` 提交 `04d177c684ec83d006e126973d35f332edb76f8c` 的 `pre-research/fm-pre-verify-2563-r2/`。
- **PR 正文三处阻断修订**：
  1. W13 口径：修正 `ConsolDiv` 的运算口径，改写为 `w13` 分别验证 `ConsolDivEntry` 和 `ConsolDivRepeat`、`w13_combined` 验证统一入口 `ConsolDiv` 在两个指名窗上均为真，统一入口检查候选窗口、任一匹配窗通过即为真。
  2. (a) 栏拆分与校正：原 (a) 栏改名为「同一输入上的声明或配置对照」，只保留同输入对照见证；另立「规则调用与接口覆盖」栏收纳单规则、跨输入与批量覆盖回归；四条 `SegRuleConfig` 回归改写为合计覆盖四档、按列举顺序分别使用 3、2、3、3 档且最后一条为逐档镜像等变核查；四类基底明确为在各自输入上验证对应接口。
  3. W17a 归属：将 `Paper.w17a_rejects_unobserved_lower_span` 移出 L3 下层右端点读法，明确 L3 右端点见证为 `ChanTest.Closeout2322Witnesses.wit_checkedChain_early_right_end`（当下 6、下层右端 5），`Paper.w17a_rejects_unobserved_lower_span` 列在 (a)。
- **按 #2556 裁定结论更新文档串与正文**：文档串提交 `3efbca191bca53c5db98317bbb5ae81c4f2224a2` 共更新 3 个文件 14 处（`formal_math/Chan/Proofs/DivergenceCloseout.lean` 3 处、`formal_math/ChanTest/Closeout2322Regressions.lean` 5 处、`formal_math/ChanTest/Closeout2322Witnesses.lean` 6 处），并同步更新正文去向表与 (c) 栏（栏目改名为「#2555 待裁；#2556 已裁，按以下结论登记」，W18 三条写为小转大相关谓词的见证，#2555 相关说法不变）。
- **不动陈述与证明**：本次未改动任何定理的陈述、证明或定义；按嵌套块注释与行注释边界剥除注释与文档串后，全部 11 个新增 `.lean` 文件相对 `c7260462d6`（以及首个提交 `299890b4ee`）均逐字相同，未触及 11 个文件以外的任何路径。文档串中全部反引号引用的全限定与带点声明名（含 `Chan.Defs.Signal.firstPoint`）经 Lean `#check` 全部通过（退出码 0）。
- **追平主干**：合并提交 `4af5f9bc8875bb7e0dc8f9c447bec8937797ba88` 以 `--no-ff` 无冲突并入主干 `d1e9d5a95b9ed5317a2efa902717d828219fe81b`（`merge: 追平 main（d1e9d5a95b）`），稳定补丁标识（`git diff d1e9d5a95b9ed5317a2efa902717d828219fe81b 4af5f9bc8875bb7e0dc8f9c447bec8937797ba88 | git patch-id --stable`）为 `be5de62643a8eba1d0884e23caa1e7e0ef4db4e4`。
- **本次七步闸门实测结果**（`role=proof`，新基线 `d1e9d5a95b9ed5317a2efa902717d828219fe81b`，新头 `4af5f9bc8875bb7e0dc8f9c447bec8937797ba88`）：
  - 退出码：`0`（`FM RESULT GREEN 七步全绿`）
  - 第 1 步 `precheck`：`GREEN`（`0.6s`，`role=proof`）
  - 第 2 步 `fetch`：`GREEN`（`7.6s`，受信 840 个文件，内容 94 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树）
  - 第 3 步 `auditor`：`GREEN`（`4.7s`，`sha256=f77bbec2275b612ee38f98d91f4c0e1a9cfc9f928c9cad94a716202badb11369`）
  - 第 4 步 `headers`：`GREEN`（`0.1s`，94 个文件头）
  - 第 5 步 `shape`：`GREEN`（`121.3s`，94 个文件分 26 组库导入，3739 条命令，118 个派生目标类节点；传递闭包 3426 个模块；1762 个外部模块通过 Lake 只读缓存核验）
  - 第 6 步 `build`：`GREEN`（`59.0s`，94 个模块都有产物，`.lake` 全部目录项合乎形状表）
  - 第 7 步 `env`：`GREEN`（`6.7s`，94 个模块，3562 条锁行，与新基线 `statement-lock.json` 零差分）

## 公理汇总（全部 228 条新增公开定理逐条 `#print axioms`）

零 `sorry`、零 `native_decide`、零自定义公理；所有公理均落在 Lean 标准三公理（`propext`、`Classical.choice`、`Quot.sound`）子集内（返修提交未改动任何陈述与证明）：

- `Chan.Proofs.TowerCloseout`（共 3 条公开定理）：3 条（Quot.sound, propext）
- `Chan.Proofs.PenSublist`（共 2 条公开定理）：2 条（Classical.choice, Quot.sound, propext）
- `Chan.Proofs.DivergenceCloseout`（共 10 条公开定理）：1 条（propext）；1 条（Quot.sound, propext）；8 条（Classical.choice, Quot.sound, propext）
- `ChanTest.Closeout2320Regressions`（共 44 条公开定理）：5 条（无公理）；14 条（propext）；23 条（Quot.sound, propext）；2 条（Classical.choice, Quot.sound, propext）
- `ChanTest.Closeout2320Witnesses`（共 4 条公开定理）：4 条（Quot.sound, propext）
- `ChanTest.Closeout2321Regressions`（共 17 条公开定理）：5 条（propext）；10 条（Quot.sound, propext）；2 条（Classical.choice, Quot.sound, propext）
- `ChanTest.Fm10dBaseRegressions`（共 46 条公开定理）：1 条（无公理）；10 条（propext）；24 条（Quot.sound, propext）；11 条（Classical.choice, Quot.sound, propext）
- `ChanTest.Fm10dBaseRegressionsB`（共 46 条公开定理）：17 条（propext）；7 条（Quot.sound, propext）；22 条（Classical.choice, Quot.sound, propext）
- `ChanTest.Closeout2322Regressions`（共 48 条公开定理）：2 条（Quot.sound, propext）；46 条（Classical.choice, Quot.sound, propext）
- `ChanTest.Closeout2322Witnesses`（共 6 条公开定理）：6 条（Classical.choice, Quot.sound, propext）
- `ChanExplore.PenBudgetExhaustive`（共 2 条公开定理）：2 条（propext）

## 未做事项

- 未改动 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Audit/Literal/`、`Chan/Audit/Separation/`、`statement-lock.json`、`formalization.yaml`、`HISTORY.md`、`formal_math/verification/`、`lakefile.toml`、旧目录 `formal/` 与 `rust/`。
- 票面中涉及 `Chan/Audit/Separation/` 与 `formalization.yaml` 台账登记的部分不属于 `proof` 角色路径，留待后续 `decl` / `audit` 路径按上方见证分类清单另行处理。
- `Exhaustive.lean` 历史程序在长度 0 至 6 的全部 55,987 串上共运行 447,896 次；内核定理已覆盖长度 0 至 3 全部串（2,072 次）与长度 0 至 6 相邻无包含串（6,104 次），两域重叠 392 次；余下长度 4 至 6 且至少一对相邻区间有包含的 440,112 次不在内核定理内。

作者模型：gemini-4-neon。
