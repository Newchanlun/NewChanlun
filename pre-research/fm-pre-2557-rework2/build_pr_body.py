#!/usr/bin/env python3
"""Build updated PR #2563 body from pr2563-body-orig.md with exact verified replacements."""
from pathlib import Path

ROOT = Path("/Volumes/AgentStorage/fm/tmp/fm-pre-2557-rework2")
text = (ROOT / "pr2563-body-orig.md").read_text(encoding="utf-8")

replacements = [
    # 1. Table #2556 updates (lines 262-266, 276-277, 281)
    (
        "| `Scope.lean` | `Audit2322.last_scope_is_singleton` | `Chan/Proofs/DivergenceCloseout.lean`：`Chan.Proofs.DivergenceCloseout.last_scope_is_singleton` | L2，同名入库；该处读法待 #2556 裁定 |",
        "| `Scope.lean` | `Audit2322.last_scope_is_singleton` | `Chan/Proofs/DivergenceCloseout.lean`：`Chan.Proofs.DivergenceCloseout.last_scope_is_singleton` | L2，同名入库；#2556 已裁定：内部反转支登记未决，保持现行，现行写法仅经再离窗返回 |",
    ),
    (
        "| `Internal.lean` | `Audit2322.internal_reachable` | `ChanTest/Closeout2322Witnesses.lean`：`ChanTest.Closeout2322Witnesses.internal_reversal_reachable` | L2，再离窗触发内部反转正例；该处读法待 #2556 裁定 |",
        "| `Internal.lean` | `Audit2322.internal_reachable` | `ChanTest/Closeout2322Witnesses.lean`：`ChanTest.Closeout2322Witnesses.internal_reversal_reachable` | L2，再离窗触发内部反转正例；#2556 已裁定：内部反转支登记未决，保持现行，现行写法仅经再离窗返回 |",
    ),
    (
        "| `CloseoutWitnesses.lean` | `Closeout2322.wit_k3_reference_set_gap` | `ChanTest/Closeout2322Witnesses.lean`：`ChanTest.Closeout2322Witnesses.wit_k3_reference_set_gap` | L1/K-3 参照集；待 #2556 裁定 |",
        "| `CloseoutWitnesses.lean` | `Closeout2322.wit_k3_reference_set_gap` | `ChanTest/Closeout2322Witnesses.lean`：`ChanTest.Closeout2322Witnesses.wit_k3_reference_set_gap` | L1/K-3 参照集；#2556 已裁定：四种参照集读法并列登记，主干保持现行 |",
    ),
    (
        "| `CloseoutWitnesses.lean` | `Closeout2322.thm_second_branch_entry_always_none` | `Chan/Proofs/DivergenceCloseout.lean`：`Chan.Proofs.DivergenceCloseout.second_branch_entry_always_none` | L2，一般性定理入 `Chan/Proofs/`；待 #2556 裁定 |",
        "| `CloseoutWitnesses.lean` | `Closeout2322.thm_second_branch_entry_always_none` | `Chan/Proofs/DivergenceCloseout.lean`：`Chan.Proofs.DivergenceCloseout.second_branch_entry_always_none` | L2，一般性定理入 `Chan/Proofs/`；#2556 已裁定：内部反转支登记未决，保持现行，现行写法仅经再离窗返回 |",
    ),
    (
        "| `CloseoutWitnesses.lean` | `Closeout2322.wit_checkedChain_early_right_end` | `ChanTest/Closeout2322Witnesses.lean`：`ChanTest.Closeout2322Witnesses.wit_checkedChain_early_right_end` | L3 区间套右端点；待 #2556 裁定 |",
        "| `CloseoutWitnesses.lean` | `Closeout2322.wit_checkedChain_early_right_end` | `ChanTest/Closeout2322Witnesses.lean`：`ChanTest.Closeout2322Witnesses.wit_checkedChain_early_right_end` | L3 区间套右端点；#2556 已裁定：保留现行，建议另加右端点钉在当下的派生谓词 |",
    ),
    (
        "| `Paper.w17a_rejects_unobserved_lower_span`、`Paper.w17b_rejects_top_without_divergence`、`Paper.w17a_literal`、`Paper.w17b_literal` | W17a、W17b | 同名保留于 `ChanTest.Closeout2322Regressions.Paper.*` | 区间套右端点另待 #2556 裁定 |",
        "| `Paper.w17a_rejects_unobserved_lower_span`、`Paper.w17b_rejects_top_without_divergence`、`Paper.w17a_literal`、`Paper.w17b_literal` | W17a、W17b | 同名保留于 `ChanTest.Closeout2322Regressions.Paper.*` | 验证下层可观察性及主链与严格链的差别；关于区间套右端点，#2556 已裁定：保留现行，建议另加右端点钉在当下的派生谓词 |",
    ),
    (
        "| `Paper.w18a_requires_sublevel_third_sell`、`Paper.w18a_literal`、`Paper.w18b` | W18a、W18b | 同名保留于 `ChanTest.Closeout2322Regressions.Paper.*` | 小转大接线另待 #2556 裁定 |",
        "| `Paper.w18a_requires_sublevel_third_sell`、`Paper.w18a_literal`、`Paper.w18b` | W18a、W18b | 同名保留于 `ChanTest.Closeout2322Regressions.Paper.*` | 小转大相关谓词的见证；#2556 已裁定：小转大不接入 `firstPoint`，维持现行 |",
    ),
    (
        "| `Paper.clock_read`、`Paper.per_layer`、`Paper.no_uniform` | 有界终结跨层界分离（L4） | `Paper.clock_read`、`Paper.per_layer`、`Paper.no_uniform` | 该处读法待 #2556 裁定 |",
        "| `Paper.clock_read`、`Paper.per_layer`、`Paper.no_uniform` | 有界终结跨层界分离（L4） | `Paper.clock_read`、`Paper.per_layer`、`Paper.no_uniform` | #2556 已裁定：统一界、按层界、指定层三种规格并列，现行定义不改 |",
    ),
    # 2. Section (a) split + W13 wording + SegRuleConfig wording
    (
        """### (a) 实际对比了主干两个或多个并列声明的见证

- **来源 #2320**：
  - `w9b_seeded_prefix_stability`、`w10b_legal_nonpreferred_seed_split`：调用 `seededRule`（`carryNineRule { default with timing := .seeded }`）。
  - `w9c_extension_count_not_block_length`：调用 `carryNineRule { default with entry := .requireEntry }`。
  - `w11a_nine_with_disjoint_hulls`、`w11b_non_seed_lead`、`w11c_core_break_without_retest`、`w11d_gap_pullback_upgrades`：调用默认档 `carryRule`（`carryNineRule CarryNineParams.default`）。
  - `w9d_deterministic_blocks`、`w9d_tail_nonmonotonic`、`w12_same_level_depth_dispatch`：调用 `sameRule0`（`sameLevelRule 0 noCapRule`），其中 `w12_same_level_depth_dispatch` 并列调用 `sameLevelRule 0 noCapRule` 与 `sameLevelRule 1 seededRule`。
  - `w10a_nocap_rule_ranks`、`w13_nocap_continuous_vs_unretested`：调用 `noCapRule`（其中 `w13_nocap_continuous_vs_unretested` 与 `w11c_core_break_without_retest` 形成同一输入 `w11cSteps` 上 `noCapRule` 与 `carryRule` 的对照）。
  - 规则调用范围说明：`sameLevelSearchLeadRule` 仅出现在震荡买规范塔 `oscillationTower_canonical_valid` 与 `oscillationBuy_flip_reachable`（`sameLevelSearchLeadRule 0 noCapRule`）；一买规范塔 `trendTower_canonical_valid` 与 `trendFirstBuy_flip_reachable` 调用 `carryNineRule { default with timing := .seeded, entry := .requireEntry }`；本 PR 的 11 个新增文件均未调用 `cleanSplitRule`。
  - `w16_breakout_retest_switches`：对比 `BreakoutRetest` 的 `allowGapLeave` 与 `useExitEndpoint` 开关组合（在 `twoGapSteps` 上枚举四组合，在 `twoWickSteps` 上固定 `allowGapLeave = true` 对比 `useExitEndpoint = true` 与 `false`）。
- **来源 #2321**：
  - `w4_disjointFractalPenRule_default`：对比不相交修饰 `disjointFractalPenRule` 作用于默认 `newPenRule` 与作用于 `⟨3, 0, false⟩`。
  - `r9_internal_stack_tracking`：固定 `⟨3, 0, false⟩`，对比开启 `disjointFractalPenRule` 与关闭开关对同一条边的拒绝与接受。
  - `ChanExplore.PenBudgetExhaustive`（`budget_all_words_len_0_to_3`、`budget_inclusionFree_len_0_to_6`）：同域枚举 `oldPenRule`、`newPenRule`、`sixBarPenRule`、`disjointFractalPenRule newPenRule` 四条规则与两种破平策略。
  - `w7a_parsePens_tie_break`、`f4_tie_changes_pen_count`、`f7_full_tie_diverges`、`interiorTie_oldPen_tie_break`、`interiorTie_newPen_tie_break`：对比 `PenTiePolicy.preferEarlier` 与 `PenTiePolicy.preferLater`。
  - `w9_11_12_segment_forward_and_parse`、`w9_parseSegments_strict_vs_relaxed`、`w9Pivot_parseSegments_configs`、`w9_to_w12c_segDualOK`：对比 `SegRuleConfig` 的 `.main`、`⟨.anyThreePens, .eachTurningPoint⟩`、`⟨.thirdPenBreaksFirst, .extremeVertex⟩`、`⟨.anyThreePens, .extremeVertex⟩` 四种配置。
  - `w13_segmentBase_end_to_end`、`w14_15_fractalDirect_and_klineOverlap`、`w16_tickBase_flat_span`（及 `Fm10dBaseRegressions` 同名组）：对应四个 `BaseTag` 构造子（`.segments`、`.directFractals`、`.klineOverlap`、`.ticks`），由四个小写函数 `segmentBase`、`fractalDirectBase`、`klineOverlapBase`、`tickBase` 提供相应的 `BaseInterface`。
- **来源 #2322**：
  - `w5`（U-1）：对比无向均线力度 `maAvgForce` 与带号均线力度 `maSignedAvgForce`。
  - `w13`、`w13_combined`（U-2）：对比盘整背驰入枢窗 `ConsolDivEntry`、再离窗 `ConsolDivRepeat` 与合取入口 `ConsolDiv`。
  - `w15`（U-3）：对比越沿确认 `DivConfirmed`（`DivCrossedCore`）与落核确认 `DivTouchedCore`；研究库过冲模型 `thm_returnUnderBudget_refuted_all_deadlines` 与 `thm_overshoot_satisfies_crossing`（L11）对比 `ChanDyn.ReturnUnderBudgetStmt`（含 `BoundedReturn`）与 `ChanDyn.BoundedCrossingReturn`。
  - `Paper.w17a_rejects_unobserved_lower_span`（U-4）：在 `crossingH` 与链 `[(2, topSpan), (0, topSpan)]` 上，对 `validLower` 对比主链 `NestedDivChain` 与严格链 `StrictNestedDivChain`。
  - `Paper.w23_formation_deadline_separates`、`Paper.w23_unbounded_on_path`、`Paper.w23_global_unbounded_fails`（U-5）：对比有期限弱安全 `WeakSafetySpec` 与无期限对照 `UnboundedWeakSafetySpec`（并区分单路径断言与全路径规格）。
  - `Paper.PullbackRegression.w26_incomparable_pullbacks`（U-7）：对比一致正回复 `PullbackHyp` 与线性回复 `LinearPullbackHyp`。""",
        """### (a) 同一输入上的声明或配置对照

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
  - `w13_segmentBase_end_to_end`、`w14_15_fractalDirect_and_klineOverlap`、`w16_tickBase_flat_span`（及 `Fm10dBaseRegressions` 同名组）：四类基底（`BaseTag` 构造子 `.segments`、`.directFractals`、`.klineOverlap`、`.ticks`，由 `segmentBase`、`fractalDirectBase`、`klineOverlapBase`、`tickBase` 提供对应的 `BaseInterface`）在各自输入上验证对应接口，不是四个构造器在同一输入上的对照。""",
    ),
    # 3. Section (c) title, #2556 rulings, W17a attribution, W18 wording
    (
        """### (c) 读法待 #2555 或 #2556 裁定的见证

- **待 #2555 裁定**：
  - `ChanTest.Closeout2320Witnesses.oscillationBuy_flip_reachable`（深度 1 的存在例，震荡买规范塔，调用 `sameLevelSearchLeadRule 0 noCapRule`）与 `ChanTest.Closeout2320Witnesses.trendFirstBuy_flip_reachable`（深度 1 的存在例，86 段趋势规范塔，独审对 F3 的规范塔补证，调用 `carryNineRule { default with timing := .seeded, entry := .requireEntry }`）：深度 1 粗段起笔、收笔与净价方向读取差异。
  - `ChanTest.Closeout2322Witnesses.wit_firstPoint_connector_dir_asymmetry`（L6，手构深度 1 合法分解）：连接段方向读取差异。
- **待 #2556 裁定**：
  - `ChanTest.Closeout2322Witnesses.wit_k3_reference_set_gap`（L1/K-3）：`MakesNewExtreme` 参照集范围读法。
  - `Chan.Proofs.DivergenceCloseout.last_scope_is_singleton`、`Chan.Proofs.DivergenceCloseout.second_branch_entry_always_none`、`ChanTest.Closeout2322Witnesses.internal_reversal_reachable`（L2）：末枢作用域与内部反转支入枢窗、再离窗读法。
  - `ChanTest.Closeout2322Witnesses.wit_checkedChain_early_right_end`（L3）及 `Paper.w17a_rejects_unobserved_lower_span` 涉及的区间套下层右端点读法。
  - `ChanTest.Closeout2322Regressions.Paper.per_layer`、`Paper.no_uniform`（L4）：`BoundedTerminationSpec` 跨层界读法。
  - `ChanTest.Closeout2322Regressions.Paper.w18a_requires_sublevel_third_sell`、`Paper.w18a_literal`、`Paper.w18b`：小转大接线读法。""",
        """### (c) #2555 待裁；#2556 已裁，按以下结论登记

- **待 #2555 裁定**：
  - `ChanTest.Closeout2320Witnesses.oscillationBuy_flip_reachable`（深度 1 的存在例，震荡买规范塔，调用 `sameLevelSearchLeadRule 0 noCapRule`）与 `ChanTest.Closeout2320Witnesses.trendFirstBuy_flip_reachable`（深度 1 的存在例，86 段趋势规范塔，独审对 F3 的规范塔补证，调用 `carryNineRule { default with timing := .seeded, entry := .requireEntry }`）：深度 1 粗段起笔、收笔与净价方向读取差异。
  - `ChanTest.Closeout2322Witnesses.wit_firstPoint_connector_dir_asymmetry`（L6，手构深度 1 合法分解）：连接段方向读取差异。
- **#2556 已裁，按以下结论登记**：
  - `ChanTest.Closeout2322Witnesses.wit_k3_reference_set_gap`（L1/K-3）：`MakesNewExtreme` 参照集范围；#2556 已裁定：四种参照集读法并列登记，主干保持现行。
  - `Chan.Proofs.DivergenceCloseout.last_scope_is_singleton`、`Chan.Proofs.DivergenceCloseout.second_branch_entry_always_none`、`ChanTest.Closeout2322Witnesses.internal_reversal_reachable`（L2）：末枢作用域与内部反转支入枢窗、再离窗；#2556 已裁定：内部反转支登记未决，保持现行，现行写法仅经再离窗返回。
  - L3 的右端点见证是 `ChanTest.Closeout2322Witnesses.wit_checkedChain_early_right_end`：当下为 6、下层右端为 5，两种现行链仍为真；#2556 已裁定：保留现行，建议另加右端点钉在当下的派生谓词。`Paper.w17a_rejects_unobserved_lower_span` 验证下层可观察性及主链与严格链的差别，列在 (a)。
  - `ChanTest.Closeout2322Regressions.Paper.per_layer`、`Paper.no_uniform`（L4）：`BoundedTerminationSpec` 跨层界；#2556 已裁定：统一界、按层界、指定层三种规格并列，现行定义不改。
  - `ChanTest.Closeout2322Regressions.Paper.w18a_requires_sublevel_third_sell`、`Paper.w18a_literal`、`Paper.w18b`：小转大相关谓词的见证；#2556 已裁定：小转大不接入 `firstPoint`，维持现行。""",
    ),
    # 4. Add second rework section right after "返修" section (before 公理汇总)
    (
        """  - 第 7 步 `env`：`GREEN`（`6.8s`，93 个模块，3562 条锁行，与基线 `statement-lock.json` 零差分）

## 公理汇总""",
        """  - 第 7 步 `env`：`GREEN`（`6.8s`，93 个模块，3562 条锁行，与基线 `statement-lock.json` 零差分）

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

## 公理汇总""",
    ),
]

for idx, (old, new) in enumerate(replacements, 1):
    count = text.count(old)
    if count != 1:
        raise SystemExit(f"Replacement #{idx} matched {count} times (expected 1): {old[:80]!r}")
    text = text.replace(old, new, 1)

text = text.rstrip("\n") + "\n"

(ROOT / "pr-body-new.md").write_text(text, encoding="utf-8")
print(f"Wrote pr-body-new.md ({len(text.splitlines())} lines, {len(text.encode('utf-8'))} bytes)")
