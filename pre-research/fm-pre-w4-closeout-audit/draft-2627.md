## 结论对账（FM-81，#2627）

台账登记见 PR #2646（合入提交：`{{SQUASH_2646}}`）。下列状态取该 PR 头。

### 各组

* **已入库** B-6：`Chan.Audit.Math.SegmentBoundaryRefutation.refute_b6_case1IgnoreBoundaryBanEquivLiteral` 以指定合法分界否定第一种情况下跨界合并与分开合并的顶分型判定恒等。对构造笔列，`Chan.Audit.Separation.SegmentRuleSeparation.w9_confirm_controls` 分离确认门，`Chan.Audit.Separation.SegmentRuleSeparation.w9pivot_same_confirmation_different_pivots` 在同一确认门下分离顶点门，`Chan.Audit.Separation.SegmentRuleSeparation.w9_start_changes_open_cut` 给出六笔列换起点后的不同开放段；同侧包含方向见附录第 3 项。**未决**：历史逆势跳空缺两种读法的共同输入定义。`audit_status`：`null`。
* **已入库** B-7：`Chan.Audit.Separation.PenRuleSeparation.mainline_old_new_pen` 在同一组构造 K 线的归一结果上，新笔产一笔，老笔与主干六根档均产零笔；`Chan.Audit.Separation.PenRuleSeparation.b7_oldNewPenRuleSeparated_witness` 用这组行情的字面投影见证字面新老笔分离。`audit_status`：`已分离`。
* **已入库** B-8：`Chan.Audit.Math.PrecisionRefutation.refute_b8_for_every_positive_tol` 否定任意正整数容差下的候选传递性；`Chan.Audit.Math.PrecisionRefutation.precision_changes_pen_on_synthetic_quotes` 在同一合成行情上经整点量化使老笔由一笔变零笔。**未决**：历史 `FM60A-031` 的 0.08 点判例缺有来源的分钟行情，标为不可回归。`audit_status`：`已分离`。
* **已入库** B-9：`Chan.Audit.Math.LiteralRefutations.refute_b9_standardizedStrokeSegsAlwaysConnectedLiteral` 与 `Chan.Audit.Math.LiteralRefutations.refute_b9_standardizedAlwaysConnectedLiteral` 分别在笔序列破坏载体、抽象相邻段载体上否定独立标准化后必然连通。`Chan.Audit.Cases.SegmentStandardizationCase.mainline_actual_joint_not_standardized_joint` 在构造行情所得笔列上，已确认上段和开放下段的实际接点为 64，独立标准化后两侧端点为 64、80。`audit_status`：`已否证`。

### 计划附录条目

1. **未决**：票面未点名原附录的两个靶命题。本批已入库 `Chan.Audit.Math.SegmentBoundaryRefutation.refute_b6_case1IgnoreBoundaryBanEquivLiteral` 和 `Chan.Audit.Math.PrecisionRefutation.refute_b8_for_every_positive_tol`；若指早期清点列出的两条笔命题，`Chan.Audit.Math.MainlinePenRefutations.refute_b7_penDecompUniqueLiteral` 与 `Chan.Audit.Math.MainlinePenRefutations.refute_b7_penOnlineStateAlwaysSomeLiteral` 分别否定仅限无包含 K 线的合法笔分解唯一性、无包含且非空时在线笔状态总存在。
2. **已入库**：`Chan.Audit.Separation.SegmentRuleSeparation.rollback_priority_on_same_pen` 在同一构造九笔列的末笔上，主线先判分型得到第二分型确认，先撤回的对照配置不确认。`Chan.Audit.Separation.SegmentRuleSeparation.locked_literal_keeps_breaking_pen` 在该笔列上证锁定字面规则保留触发截停的末笔、八笔不确认而九笔确认；`Chan.Audit.Separation.SegmentRuleSeparation.plan_no_gap_third_pen_does_not_revive_mainline` 在无缺口构造的创新高臂上，主线不确认而字面版确认，等高对照臂两者都确认。
3. **已入库**：`Chan.Audit.Separation.SegmentRuleSeparation.plan_p1_1_containment_direction` 用构造行情所得、首笔向下的五笔列取同侧特征元素，主线和字面合并保留的高点不同，这不是已确认向上线段；`Chan.Audit.Separation.PenRuleSeparation.plan_p1_2_six_raw_bars_not_six_between_extrema` 在给定六根原始点 K 上分离字面整列六根与主干极值间距档，`Chan.Audit.Separation.PenRuleSeparation.plan_p1_2_merged_six_new_not_old` 在给定七根点 K 合并成六根后见证主干与字面各自的新老笔分离。

### 入库与核验

* PR #2636，squash 提交 `ce46b9dbd552095e368e2dd0253bb966b048b5d2`，[独审评论](https://github.com/Newchanlun/NewChanlun/pull/2636#issuecomment-7505889636)。

### 留给后续

* B-6 历史逆势跳空等两种读法的共同输入定义。
* B-8 历史判例等 `FM60A-031` 有来源的分钟行情。
* 附录第 1 项的唯一指代等原附录点名。
* B-9 的否证已入库，`delivery_state` 仍为 `待证反例陈述`，字段是交付物类别还是交付进度尚未写明，若改则七个已否证组一起改并定一个取值（[该台账问题见 #2598 第 3 项](https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7508908486)）。
