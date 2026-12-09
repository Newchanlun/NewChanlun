# FM-41（#2718，M17 背驰与区间套）陈述起草报告

- 票号：Newchanlun/NewChanlun#2718（FM-41，M17 `Chan/Defs/Dynamics/Divergence`）
- 任务书来源：孤立分支 `pack/w4-stmts` 提交 `a8413565aefc328521b757398489a4621c14063d`，路径 `pack/w4-stmts/briefs/DRAFT-FM-41.md`（SHA-256 核对通过：`08d577987233731581623740e09a7425391294aa3c04adf77899dc56967d9b91`）
- 起草基线：`2c89ae26c469cf584fff8c918f937bbfa5173b59`（批 5 分支 `proof/fm-w4-batch5` 提交，含 FM-25 入库文件 `SignalBasics.lean` 与 `SignalWitnesses.lean`）
- 工具链：Lean `4.36.0`（aarch64-unknown-linux-gnu，OrbStack Ubuntu），只读 bind-mount 金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0`（`ro,bind`），未触发 Mathlib 重编或金源写入。

## 一、磁盘空间检查（`df -h`）

### Mac 宿主侧

```text
Filesystem            Size    Used   Avail Capacity Mounted on
/dev/disk3s1s1       926Gi    15Gi    56Gi    22%   /
/dev/disk3s5         926Gi   825Gi    56Gi    94%   /System/Volumes/Data
/dev/disk7s1         931Gi   910Gi    21Gi    98%   /Volumes/AgentStorage
OrbStack:/OrbStack   111Gi    58Gi    53Gi    53%   /Users/silencehan/OrbStack
```

### OrbStack Linux 侧

```text
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       112G   59G   54G  53% /
mac             927G  871G   57G  94% /mnt/mac
```

## 二、逐项对照表（基线 `2c89ae26c469cf584fff8c918f937bbfa5173b59`）

下表按票面「待证清单」全部 11 项（其中第 8 项拆为 8a 至 8f，第 9 项拆为 9a 至 9e）逐条核对主干定义与已有定理/判例的陈述本身（不按名字猜测）。

| 编号 | 票面待证项 | 基线现状 | 基线已有声明（全限定名、文件与行号、覆盖度） | 本次起草处置（`Fm41Stmts.lean` / `Fm41Witnesses.lean`） |
|---|---|---|---|---|
| 1 | 在线背驰由前缀决定（定在线谓词与前缀读法） | 缺（仅局部覆盖） | `Chan.Proofs.DivergenceLimitsExtremeRef.makesNewExtremeWith_causal`（`Chan/Proofs/DivergenceLimitsExtremeRef.lean:624`，仅覆盖极值比较）；`Chan.Proofs.DivergenceLimitsSmallToBig.s1_with_divJudge_causal`（`Chan/Proofs/DivergenceLimitsSmallToBig.lean:142`，包在 `firstPointWith .unwired` 内）。未覆盖 `evalForce`、`forceWeaker`、`passes`、`DivJudgeCausal`、`DivJudgeIndepOfIndex`、`DivJudgeMirrorEquiv` 与 `DivOnline` 柱集可观测性。 | 新陈述 9 条：`evalForce_causal`、`forceWeaker_causal`、`passes_causal`、`divJudge_causal`、`divJudge_indepOfIndex`、`divJudge_mirrorEquiv`、`divOnline_prefix_determined`、`divOnline_prefixObservable`、`divOnline_exists_prefixObservable`；见证 `wit_prefix_and_mirror_premises_satisfiable`。 |
| 2 | 事后确认不由前缀决定（同一前缀、两延拓 `DivConfirmed` 一真一假） | 已有（盘整场景）+ 补趋势场景 | `Chan.Audit.Separation.Fm83Consol.b16_samePrefixDifferentConfirmation`（`Chan/Audit/Separation/Fm83Consol.lean:139`）与 `b16_postHocCannotBePrefixSignal`（`:147`）：在单枢盘整背驰上已证 `postHoc [8] = true ∧ postHoc [12, 8] = false`，覆盖单枢盘整场景，未展示趋势背驰场景及直接展开的 `DivConfirmed`。 | 引用基线盘整见证，另在 `Fm41Witnesses.lean` 补卖侧趋势背驰上的具体见证 `wit_divConfirmed_not_prefix_determined`（同一 `sellTrendH`，延拓 `[12]` 使 `DivTouchedCore` 与 `DivConfirmed` 均为真，`[17, 12]` 与 `[14]` 均为假）。 |
| 3 | `divTouchedCore_imp_crossedCore` | 已有（完全覆盖） | `Chan.Proofs.DivergenceCloseout.divTouchedCore_imp_crossedCore`（`Chan/Proofs/DivergenceCloseout.lean:113`），签名对任意 `r, a, k, n, h, t, d, s, m` 证 `DivTouchedCore = true → DivCrossedCore = true`；反向跳穿反例已有 `ChanTest.Closeout2322Regressions.w15`（`ChanTest/Closeout2322Regressions.lean:626`）与 `Chan.Audit.Separation.Fm83Consol.b17_crossingNeedNotTouch`（`Chan/Audit/Separation/Fm83Consol.lean:170`）。 | 不重写，直接引用。 |
| 4a | `nestedDivChain_of_strict` | 已有（完全覆盖） | `Chan.Proofs.DivergenceCloseout.nestedDivChain_of_strict`（`Chan/Proofs/DivergenceCloseout.lean:131`），完全覆盖；反向分离见证已有 `Chan.Audit.Separation.Fm83Nest.b20_mainAndStrictSeparate`（`Chan/Audit/Separation/Fm83Nest.lean:179`）。 | 不重写，直接引用。 |
| 4b | `nestedDivChain_erase` | 已有（完全覆盖） | `Chan.Proofs.DivergenceCloseout.nestedDivChain_erase`（`Chan/Proofs/DivergenceCloseout.lean:171`），完全覆盖（保首项、对尾列取任意 `Sublist`）。 | 不重写，直接引用。 |
| 5 | 趋势背驰与盘整背驰的作用域互斥 | 缺（仅有单点见证与长度引理） | `Chan.Audit.Separation.Fm83Consol.b15_singleCenterConsolNotTrend`（`Chan/Audit/Separation/Fm83Consol.lean:126`，仅单点见证）；`Chan.Proofs.DivergenceLimitsInternalBranch.consolWindowPair_of_length_ge_two`（`Chan/Proofs/DivergenceLimitsInternalBranch.lean:229`，仅窗口对长度引理）。缺 `TrendDiv` 与 `ConsolDiv` 互斥的一般定理。作用域按 `DivGeometry.sameScope f.stage since h.length` 读取。 | 新陈述 2 条：`trendWindow_consolWindows_disjoint`、`trendDiv_consolDiv_disjoint`（同一 `(rule, analyse, depth, since, h)` 下对任意两侧方向、力度配置与比较档互斥）；前提满足见 `wit_divConfirmed_not_prefix_determined`。 |
| 6 | 趋势终结三标签（`TrendEndCase`）互斥，并给不穷尽见证 | 互斥缺；不穷尽已有并补新见证 | 不穷尽已有 `Chan.Audit.Separation.Fm83Turn.b18_finishedTurnWithoutThreeLabels`（`Chan/Audit/Separation/Fm83Turn.lean:494`，已证相邻上涨块与盘整块转折处三标签全假）。缺一般互斥定理。标签按 `trendEndClassify` / `DivGeometry.confirmedCase?` 读取。 | 新陈述 1 条：`trendEndClassify_disjoint`（`l₁ ≠ l₂` 时不能同为 `true`）；新见证 1 条：`wit_trendEndClassify_nonexhaustive`（延拓后形成相邻上涨与盘整完成块、三标签全假），并引用 `Fm83Turn.b18_finishedTurnWithoutThreeLabels`。 |
| 7 | `trendSide` 与 `classifyTrend` 同输入同输出 | 缺 | 基线无直接对齐定理（仅 `Chan.Proofs.ForceSpecBasics.trendSide_mapEmb` 在 `ForceSpecBasics.lean:463` 证保序换价不变性，与 `Chan.Proofs.TrendTypeBasics.classifyTrend_eq_*` 各自独立）。输入对齐条件：`trendSide` 取完成块 `b` 的中枢列表 `b.centers`（或分解作用域满足 `sameScope d since n = b.centers`）。 | 新陈述 2 条：`trendSide_eq_classifyTrend`、`trendSide_sameScope_eq_classifyTrend`；不对齐反例见证 `wit_trendSide_classifyTrend_alignment_and_counterexamples`（含切点清空 `sameScope` 与同作用域混入第二枢两类反例）。 |
| 8a | 第一类买卖点只对应终结三分的情形一 | 缺（仅结构单向与局部判例；无对齐前提的反向不成立） | `Chan.Proofs.SignalBasics.firstPoint_implies_structure_and_judge`（`Chan/Proofs/SignalBasics.lean:278`，已证 `firstPoint = true` 蕴含 `z.stop < cut`）；`Chan.Audit.Separation.Fm83Windows.b18_independentDivergentExit`（`:148`）与 `b18_directReversalWithoutIndependentExit`（`:347`）仅为个案。缺 `confirmedCase? = some .divergentExit` 必有独立离开段与无独立离开段排除 `firstPoint` 的桥接定理。 | 新陈述 2 条：`no_firstPoint_without_independent_exit`、`confirmedCase_divergentExit_has_independent_exit`；见证 `wit_sellTrend_divergentExit_and_firstSell` 与边界反例 `wit_firstPoint_and_confirmedCase_boundaries`（说明无独立离开段必无一类点，且有 `firstPoint` 在延拓未回拉时不自动推出 `some .divergentExit`）。 |
| 8b | 趋势终点之后的完全分类（不带「必然」） | 已有三分基础；缺 `oldTrend?` 后继二元分类 | `Chan.Proofs.TrendTypeBasics.classifyTrend_trichotomy_of_isSome`（`Chan/Proofs/TrendTypeBasics.lean:310`）与 `trendKind_clauses_pairwise_disjoint`（`:274`）覆盖任意已分类完成块三分；缺从 `DivGeometry.oldTrend? d side turn = some span` 抽出原趋势与异类后继必为盘整或反向趋势的定理。不带「必然」由 `Fm83Return.b17_trendNeedNotReturn` 佐证。 | 引用 `TrendTypeBasics.classifyTrend_trichotomy_of_isSome`；补新陈述 1 条：`oldTrend?_implies_post_turn_classification`（前提满足见 `wit_trendEndClassify_nonexhaustive`）。 |
| 8c | 小转大的必要条件 | 已有局部与反例；缺定义必要条件抽取及自由 `DivAnalysis` 强版分离说明 | `Chan.Proofs.DivergenceLimitsSmallToBig` 含 `smallDivTriggersBigTurn_empty_tail_false`（`:108`）等；`Chan.Audit.Separation.Fm83Turn` 含 `wit_C3_*`（`:286`, `:448`, `:473`）与 `b21_*`（`:509`, `:521`）；`ChanTest.Closeout2322Regressions.w18a_literal`（`:1867`）证无 `oldTrend?` 时为假。缺显式从 `SmallDivTriggersBigTurn = true` 抽出次级末枢反向三类点的定理。 | 新陈述 1 条：`smallDivTriggersBigTurn_implies_sublevel_third`（明示该次级三类点由定义中 `subBreak ... true` 门抽出）；见证 `wit_smallToBig_separation_and_premise`（含次级三类点非充分性、自由 `DivAnalysis` 下小级背驰加转折不自动蕴含次级三类点的分离见证，以及前提满足实例）。 |
| 8d | 背驰段逐级嵌套 | 已有基础与右端等价；缺全序传递与链长上界 | `Chan.Proofs.DivergenceCloseout.nestedDivChain_of_strict`（`:131`）、`nestedDivChain_erase`（`:171`）；`Chan.Proofs.DivergenceLimitsNestedRightEnd` 含 `divSegment_last_eq_now`（`:270`）、`nested_n2_n3a_n3b_equiv`（`:447`）、`strict_nested_n2_n3a_n3b_equiv`（`:465`）、`pinned_contains_now`（`:520`）、`strictPinned_left_strictly_increases`（`:543`）等。其中 `adjacent_iff_pairwise` 为 `private`，缺公开逐对嵌套与链长上界。 | 新陈述 4 条：`nestedDivChain_singleton_iff`、`strictNestedDivChain_singleton_iff`、`nestedDivChain_pairwise_nested`（含 `chain.length ≤ k₀ + 1`）、`strictNestedDivChain_pairwise_strict`；见证见 `wit_fixture_multibar_nondegenerate_and_nested`。 |
| 8e | 创新高与力度独立，四种组合各有见证 | 缺 | 基线仅有单个组合或极值参照集分离见证，未在同一窗与同一力度配方上同时给出 `(MakesNewExtreme, forceWeaker)` 的全部四种布尔组合 `(T,T)`、`(T,F)`、`(F,T)`、`(F,F)`。 | 新见证 1 条：`wit_extreme_force_four_combinations`（固定窗口 `[0,1]`、`[2,3]` 与端点差配方，严格档与非严格档同时验证四组合）。 |
| 8f | 两可延拓定理 | 缺（仅有盘整单点双后缀实例） | 基线仅有单点见证 `Fm83Consol.b16_samePrefixDifferentConfirmation`（`:139`），缺对任意在线背驰成立前缀的一般存在性定理。 | 新陈述 1 条：`divOnline_two_way_extension`（任意满足 `DivOnline = true` 的输入必同时存在使 `DivTouchedCore` 与 `DivConfirmed` 均真的延拓 `tail₁` 与使 `DivConfirmed` 为假的延拓 `tail₂`）。 |
| 9a | 背了又背的路径 | 缺 | `Chan.Audit.Math.Fm83Return.b17_trendNeedNotReturn`（`:180`）与 `ChanTest.DynamicsCrossingWitnesses.wit_trend_refutes_divReturnsToCenterHyp`（`:589`）仅证单次在线背驰不回拉，未证同一路径两度触发在线背驰。 | 新见证 1 条：`wit_double_divergence_and_third_center_case`（前缀 `backH1` 触发首次在线趋势底背驰，延拓打破并形成第三枢，在 `backH2` 再次触发在线趋势底背驰）。 |
| 9b | 没有背驰的转折 | 已有（完全覆盖） | `Chan.Audit.Separation.Fm83Turn.b21_smallTriggerWithoutBigDivergence`（`:509`）、`b21_bigTurnWithoutSmallTrigger`（`:521`）、`ChanTest.Closeout2322Regressions.w18b`（`:1848`）。 | 不重写，直接引用。 |
| 9c | 区间套不必逐级背驰 | 已有（完全覆盖） | `Chan.Audit.Math.Fm83NestLiteral.b20_marketTraceChecks`（`:203`）与 `refute_b20_everyValidNestChainHasAllSameLevelDivProposal`（`:216`）。 | 不重写，直接引用。 |
| 9d | 用 `DivConfirmed` 陈述「背驰则回拉」时证明只用投影 | 已有单点实例；缺一般投影定理 | `Chan.Audit.Separation.Fm83Consol.b16_confirmationUsesOwnReturnGuard`（`Chan/Audit/Separation/Fm83Consol.lean:155`）仅固定在 `w13aH` 与 `z13a` 上。缺任意输入下的一般投影抽取定理。 | 引用 `b16_confirmationUsesOwnReturnGuard`，补新陈述 2 条：`divConfirmed_return_by_projection` 与 `divTouchedCore_return_by_projection`。 |
| 9e | `105:518` 进判例记录 | 缺 | 基线无该判例记录（`grep 105:518` 为空）。 | 在 `Fm41Witnesses.lean` 以纯结构判例 `wit_double_divergence_and_third_center_case` 落库（下跌两枢在线趋势底背驰后全程未回拉第二枢下沿，反在下方形成严格下移的第三下跌中枢并续跌；Lean 文档串不新增课行号与原文句子）。 |
| 10 | 创新极值参照集四种读法分离见证 | 已有 6/7 真值向量；缺 `1101`（`C4=T, C3=F`） | `Chan.Proofs.DivergenceLimitsExtremeRef` 已证 `c3_imp_c1`（`:310`）、`c2_imp_c1`（`:318`）、`c4_imp_c2`（`:327`），故逻辑可达真值向量恰 7 个。`ChanTest/Fm2556ExtremeRefWitnesses.lean` 已有 `0000`（`:148`）、`1000`（`:61`）、`1100`（`:77`）、`1010`（`:94`）、`1110`（`:110`）、`1111`（`:127`），仅缺 `1101`。 | 引用 `Fm2556ExtremeRefWitnesses.lean` 既有 6 个向量，补第 7 个可达向量见证 `wit_extremeRef_1101_c4_true_c3_false`（分离 `C4 = true` 与 `C3 = false`），实现 8 个可分离有序对与 7 个可达向量全覆盖。 |
| 11 | 沿用 FM-25 账本夹具并补缺口 | 缺 3 类夹具 | `ChanTest/SignalWitnesses.lean` 仅有买侧趋势 `fixtureDivFrameTrend`（`opened := none`）与买侧盘整 `fixtureDivFrameConsol`（单步 `legs` 端点退化），缺卖侧趋势 `DivFrame`、非退化多点 `DivFrame`、跨级别区间套夹具。 | 通过公开定理沿用 FM-25 夹具（`wit_prefix_and_mirror_premises_satisfiable`），并补齐全部 3 类新夹具：卖侧上涨趋势 `sellTrendDivFrame`、21 点多格非退化 `multiBarDivFrame`（端点差、正变差、单位速度正变差与段斜率均不退化）、跨级别双层区间套 `multiBarNestAnalysis`（深度 1 与深度 0）。 |

## 三、形状未定或接口边界说明

本票待证清单的每一项在现行 `Chan/Defs/` 接口下均已落出明确的定理陈述、具体见证或反例边界，没有完全写不出 Lean 形状的空缺项；但以下两处「强版直觉命题」在现行接口下明确不可直接表述为无条件定理（需在冻结与后续议题中留记）：

1. **第 8c 项的「非预设版小转大必要条件」**：现行 `SmallDivTriggersBigTurn` 定义直接将次级最后中枢的反向第三类点（`subBreak ... thirdOnly := true`）作为合取门，因此 `smallDivTriggersBigTurn_implies_sublevel_third` 属于定义投影。若去掉该合取门，仅凭「小级背驰确认 + 大级 `oldTrend?` 转折」试图推导次级最后中枢必出反向第三类点，在现行自由 `DivAnalysis` 接口下**不成立**（反例已写成 `wit_smallToBig_separation_and_premise` 中的 `smallTurnNoSubThirdAnalysis`）。缺的是把 `DivAnalysis` 约束到由同一底层路径提取的跨层规范塔（`LevelTower`）并给出大级完成块与次级中枢之间的覆盖耦合公理。
2. **第 8a 项的「强双向等价」与 `#2556` 既留未决点**：在现行定义中，`firstPoint` 仅读取当下前缀完成块，而 `confirmedCase?` 同时读取延拓 `tail` 并按 `if-else` 顺序分派（内部反转支按 `z.start` 调用 `ConsolDiv` 且与反向三类点重叠时的优先级已在 `#2556` 登记为未决）。因此 `firstPoint = true` 不自动蕴含 `confirmedCase? = some .divergentExit`（反例见 `wit_firstPoint_and_confirmedCase_boundaries`），仅在独立离开段结构层面成立两向桥接（`no_firstPoint_without_independent_exit` 与 `confirmedCase_divergentExit_has_independent_exit`）。

## 四、新陈述总表（`Fm41Stmts.lean`，共 25 条）

命名空间：`Chan.Proofs.DivergenceBasics`（均通过 `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.unusedVariables=true` 严格类型检查，零错误、零未使用变量警告，零重名）。

### 实算与穷举结果摘要（脚本留存 `scripts/`）

- `scripts/check_models.py`（日志 `scripts/check_models.log`）：
  - `evalForce_causal`：在 3 种因果势（含依赖全部 `past` 的非局部势）、2 种 `ReadingKind`、3 种 `EndpointConv`、2 种 `Dir`、2 种 `ForceLeg` 与多组短前缀/截断/延拓组合上共检验 `155,880` 组输入，`0` 失败。
  - `trendSide_eq_classifyTrend`：在中枢数 `0..3` 与有界区间外缘组合上共检验 `2,222` 组输入，`0` 失败。
  - 创新极值与力度减弱独立四组合：在同一窗口 `[0,1]`、`[2,3]` 与端点差配方上验证 4 组 `(T,T)`、`(T,F)`、`(F,T)`、`(F,F)` 均命中（严格档与非严格档一致）。
  - 参照集四读法可达向量穷举：枚举 `trendStart ∈ {0, 2}`、多类锚跨度与长度为 6 的序列，恰好得到 `7` 个逻辑可达向量，确认仅缺 `1101`。
  - 21 点多格原始价格序列实算：`endpointDiff = (12, 6)`、`posVar = (14, 8)`、`MakesNewExtreme = true`。
- `scripts/eval_probe.lean`（日志 `scripts/eval_probe.log`，Lean 4.36.0 实算）：
  - 核实 `sellTrend`、`multiBar`（`ep=(12,6)`、`pv=(14,8)`、`unitSpeed+pv=(14,11)`、`MNE=true`）、`indep` 四组合、`1101` 向量与 `back` 三下跌中枢核与外缘全部与预期逐位一致。

### 25 条陈述签名与对应项

1. **第 1 项** `evalForce_causal`
   ```lean
   theorem evalForce_causal (spec : ForceSpec) (h₁ h₂ : List ℚ) (side : Dir) (leg : ForceLeg)
       (hpre : h₁.take (spec.window.later.last + 1) = h₂.take (spec.window.later.last + 1)) :
       evalForce spec h₁ side leg = evalForce spec h₂ side leg
   ```
2. **第 1 项** `forceWeaker_causal`
   ```lean
   theorem forceWeaker_causal (mode : ForceCompareMode) (spec : ForceSpec)
       (h₁ h₂ : List ℚ) (side : Dir)
       (hpre : h₁.take (spec.window.later.last + 1) = h₂.take (spec.window.later.last + 1)) :
       forceWeaker mode spec h₁ side = forceWeaker mode spec h₂ side
   ```
3. **第 1 项** `passes_causal`
   ```lean
   theorem passes_causal (mode : ForceCompareMode) (spec : ForceSpec)
       (h₁ h₂ : List ℚ) (side : Dir) (w : ForceWindow)
       (hpre : h₁.take (spec.window.later.last + 1) = h₂.take (spec.window.later.last + 1)) :
       passes mode spec h₁ side w = passes mode spec h₂ side w
   ```
4. **第 1 项** `divJudge_causal`
   ```lean
   theorem divJudge_causal (recipe : ForceRecipe) (mode : ForceCompareMode) :
       DivJudgeCausal recipe mode
   ```
5. **第 1 项** `divJudge_indepOfIndex`
   ```lean
   theorem divJudge_indepOfIndex (recipe : ForceRecipe) (mode : ForceCompareMode) :
       DivJudgeIndepOfIndex recipe mode
   ```
6. **第 1 项** `divJudge_mirrorEquiv`
   ```lean
   theorem divJudge_mirrorEquiv (recipe : ForceRecipe) (mode : ForceCompareMode) :
       DivJudgeMirrorEquiv recipe mode
   ```
7. **第 1 项** `divOnline_prefix_determined`
   ```lean
   theorem divOnline_prefix_determined (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
       (depth since n : Nat) (x y : InfPath ℚ) (side : Dir)
       (spec : ForceSpec) (mode : ForceCompareMode)
       (hpre : prefixOf x n = prefixOf y n) :
       DivOnline rule analyse depth since (prefixOf x n) side spec mode =
         DivOnline rule analyse depth since (prefixOf y n) side spec mode
   ```
8. **第 1 项** `divOnline_prefixObservable`
   ```lean
   theorem divOnline_prefixObservable (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
       (depth since n : Nat) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode) :
       PrefixObservable (fun x : InfPath ℚ =>
         DivOnline rule analyse depth since (prefixOf x n) side spec mode = true)
   ```
9. **第 1 项** `divOnline_exists_prefixObservable`
   ```lean
   theorem divOnline_exists_prefixObservable (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
       (depth since : Nat) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode) :
       PrefixObservable (fun x : InfPath ℚ =>
         ∃ n, DivOnline rule analyse depth since (prefixOf x n) side spec mode = true)
   ```
10. **第 5 项** `trendWindow_consolWindows_disjoint`
    ```lean
    theorem trendWindow_consolWindows_disjoint {rule : BlockRule.{0}} {depth : Nat} {h : List ℚ}
        (f : DivFrame rule depth h) (since : Nat) (side₁ side₂ : Dir) (w : ForceWindow)
        (ht : trendWindow? f since side₁ = some w) :
        consolWindows f since side₂ = []
    ```
11. **第 5 项** `trendDiv_consolDiv_disjoint`
    ```lean
    theorem trendDiv_consolDiv_disjoint (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
        (depth since : Nat) (h : List ℚ)
        (side₁ side₂ : Dir) (spec₁ spec₂ : ForceSpec) (mode₁ mode₂ : ForceCompareMode)
        (ht : TrendDiv rule analyse depth since h side₁ spec₁ mode₁ = true) :
        ConsolDiv rule analyse depth since h side₂ spec₂ mode₂ = false
    ```
12. **第 6 项** `trendEndClassify_disjoint`
    ```lean
    theorem trendEndClassify_disjoint (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
        (depth since : Nat) (h tail : List ℚ) (side : Dir)
        (spec : ForceSpec) (mode : ForceCompareMode) (l₁ l₂ : TrendEndCase)
        (hne : l₁ ≠ l₂)
        (h₁ : trendEndClassify rule analyse depth since h tail side spec mode l₁ = true) :
        trendEndClassify rule analyse depth since h tail side spec mode l₂ = false
    ```
13. **第 7 项** `trendSide_eq_classifyTrend`
    ```lean
    theorem trendSide_eq_classifyTrend (xs : List (Seg ℚ)) (b : Finished xs) (side : Dir) :
        trendSide side b.centers = decide (classifyTrend b = some (trendKind side))
    ```
14. **第 7 项** `trendSide_sameScope_eq_classifyTrend`
    ```lean
    theorem trendSide_sameScope_eq_classifyTrend (d : Decomposition ℚ) (since n : Nat)
        (b : Finished d.steps) (side : Dir)
        (halign : sameScope d since n = b.centers) :
        trendSide side (sameScope d since n) = decide (classifyTrend b = some (trendKind side))
    ```
15. **第 8a 项** `no_firstPoint_without_independent_exit`
    ```lean
    theorem no_firstPoint_without_independent_exit (d : Decomposition ℚ)
        (judge : StrengthJudge ℚ) (side : Dir) (cut : Nat)
        (hno : ∀ b ∈ d.ledger.completed,
          b.stop = cut → classifyTrend b = some (trendKind side) →
          ∀ z, b.centers.getLast? = some z → b.stop ≤ z.stop) :
        firstPoint d judge side.flip cut = false
    ```
16. **第 8a 项** `confirmedCase_divergentExit_has_independent_exit`
    ```lean
    theorem confirmedCase_divergentExit_has_independent_exit
        (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
        (depth since : Nat) (h tail : List ℚ) (side : Dir)
        (spec : ForceSpec) (mode : ForceCompareMode)
        (hcase : confirmedCase? rule analyse depth since h tail side spec mode = some .divergentExit) :
        TrendDiv rule analyse depth since h side spec mode = true ∧
        DivConfirmed rule analyse depth since h tail side spec mode = true ∧
        ∃ (g : DivFrame rule depth (h ++ tail)) (finished : Finished g.stage.steps) (z' : Center ℚ),
          analyse depth (h ++ tail) = some g ∧
          finished ∈ g.stage.ledger.completed ∧
          finished.first = since ∧
          classifyTrend finished = some (trendKind side) ∧
          finished.centers.getLast? = some z' ∧
          z'.stop < finished.stop
    ```
17. **第 8b 项** `oldTrend?_implies_post_turn_classification`
    ```lean
    theorem oldTrend?_implies_post_turn_classification (d : Decomposition ℚ)
        (side : Dir) (turn : Nat) (span : Span)
        (hold : oldTrend? d side turn = some span) :
        ∃ a b,
          (a, b) ∈ d.ledger.completed.zip d.ledger.completed.tail ∧
          a.stop = b.first ∧
          classifyTrend a = some (trendKind side) ∧
          (classifyTrend b = some .consolidation ∨ classifyTrend b = some (trendKind side.flip))
    ```
18. **第 8c 项** `smallDivTriggersBigTurn_implies_sublevel_third`
    ```lean
    theorem smallDivTriggersBigTurn_implies_sublevel_third
        (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
        (small big since turn : Nat) (h tail : List ℚ) (side : Dir)
        (spec : ForceSpec) (mode : ForceCompareMode)
        (htrig : SmallDivTriggersBigTurn rule analyse small big since turn h tail side spec mode = true) :
        small < big ∧
        h.length - 1 ≤ turn ∧
        (∃ n < tail.length,
          DivConfirmed rule analyse small since h (tail.take (n + 1)) side spec mode = true) ∧
        ∃ (g : DivFrame rule big (h ++ tail)) (sub : DivFrame rule (big - 1) (h ++ tail))
          (span : Span) (z : Center ℚ) (i : Nat) (retest : Seg ℚ),
          analyse big (h ++ tail) = some g ∧
          analyse (big - 1) (h ++ tail) = some sub ∧
          oldTrend? g.stage side turn = some span ∧
          span.first ≤ spec.window.later.first ∧
          (sub.stage.ledger.centers.filter fun v =>
            decide (span.first ≤ v.a.source.first ∧ v.c.source.last ≤ span.last)).getLast? = some z ∧
          z.departureIndex? side.flip sub.stage.steps = some i ∧
          sub.stage.steps[i + 1]? = some retest ∧
          h.length - 1 ≤ retest.source.last
    ```
19. **第 8d 项** `nestedDivChain_singleton_iff`
    ```lean
    theorem nestedDivChain_singleton_iff (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
        (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
        (mode : ForceCompareMode) (k : Nat) (s : Span) :
        NestedDivChain rule analyse since h side spec mode [(k, s)] =
          DivSegment rule analyse k since h side spec mode s
    ```
20. **第 8d 项** `strictNestedDivChain_singleton_iff`
    ```lean
    theorem strictNestedDivChain_singleton_iff (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
        (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
        (mode : ForceCompareMode) (k : Nat) (s : Span) :
        StrictNestedDivChain rule analyse since h side spec mode [(k, s)] =
          DivSegment rule analyse k since h side spec mode s
    ```
21. **第 8d 项** `nestedDivChain_pairwise_nested`
    ```lean
    theorem nestedDivChain_pairwise_nested (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
        (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
        (mode : ForceCompareMode) (chain : List (Nat × Span))
        (hnest : NestedDivChain rule analyse since h side spec mode chain = true) :
        ∃ k₀ s₀ tl,
          chain = (k₀, s₀) :: tl ∧
          DivSegment rule analyse k₀ since h side spec mode s₀ = true ∧
          chain.Pairwise (fun x y => y.1 < x.1 ∧ SpanWithin y.2 x.2) ∧
          chain.length ≤ k₀ + 1
    ```
22. **第 8d 项** `strictNestedDivChain_pairwise_strict`
    ```lean
    theorem strictNestedDivChain_pairwise_strict (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
        (since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec)
        (mode : ForceCompareMode) (chain : List (Nat × Span))
        (hstrict : StrictNestedDivChain rule analyse since h side spec mode chain = true) :
        chain.Pairwise (fun x y => y.1 < x.1 ∧ SpanWithin y.2 x.2 ∧ x.2 ≠ y.2)
    ```
23. **第 8f 项** `divOnline_two_way_extension`
    ```lean
    theorem divOnline_two_way_extension (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
        (depth since : Nat) (h : List ℚ) (side : Dir)
        (spec : ForceSpec) (mode : ForceCompareMode)
        (hon : DivOnline rule analyse depth since h side spec mode = true) :
        (∃ tail₁ : List ℚ,
          DivTouchedCore rule analyse depth since h tail₁ side spec mode = true ∧
          DivConfirmed rule analyse depth since h tail₁ side spec mode = true) ∧
        (∃ tail₂ : List ℚ,
          DivConfirmed rule analyse depth since h tail₂ side spec mode = false)
    ```
24. **第 9d 项** `divConfirmed_return_by_projection`
    ```lean
    theorem divConfirmed_return_by_projection (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
        (depth since : Nat) (h tail : List ℚ) (side : Dir)
        (spec : ForceSpec) (mode : ForceCompareMode)
        (hconf : DivConfirmed rule analyse depth since h tail side spec mode = true) :
        DivOnline rule analyse depth since h side spec mode = true ∧
        ∃ (f : DivFrame rule depth h) (z : Center ℚ),
          analyse depth h = some f ∧
          (sameScope f.stage since h.length).getLast? = some z ∧
          tail.any (fun p => !ahead side p (edge side z.core)) = true
    ```
25. **第 9d 项** `divTouchedCore_return_by_projection`
    ```lean
    theorem divTouchedCore_return_by_projection (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
        (depth since : Nat) (h tail : List ℚ) (side : Dir)
        (spec : ForceSpec) (mode : ForceCompareMode)
        (htouch : DivTouchedCore rule analyse depth since h tail side spec mode = true) :
        DivOnline rule analyse depth since h side spec mode = true ∧
        ∃ (f : DivFrame rule depth h) (z : Center ℚ),
          analyse depth h = some f ∧
          (sameScope f.stage since h.length).getLast? = some z ∧
          tail.any (touches z) = true
    ```

## 五、见证、反例与新夹具总表（`Fm41Witnesses.lean`，共 11 条内核闭合定理 + 3 组新夹具）

命名空间：`ChanTest.DivergenceWitnesses`（使用 `@[expose] public section`，全部由 `decide +kernel` 闭合，零错误、零警告、零未完证明、零重名）。

| 定理名 | 对应票面项 | 内容与前提覆盖 |
|---|---|---|
| `wit_divConfirmed_not_prefix_determined` | 第 2、5、8f、9d、11 项 | 卖侧上涨趋势夹具 `sellTrendDivFrame` 上验证 `TrendDiv = true`、`ConsolDiv = false`、`DivOnline = true`，同一前缀 `sellTrendH` 配 `[12]` 使 `DivTouchedCore` 与 `DivConfirmed` 均为真、配 `[17, 12]` 与 `[14]` 均为假。 |
| `wit_sellTrend_divergentExit_and_firstSell` | 第 6、8a、11 项 | 卖侧延拓完成帧 `sellTrendExtFrameAny` 上验证 `confirmedCase? = some .divergentExit`、三标签仅情形一为真、`z'.stop < finished.stop` 且 `isFirstSell = true`。 |
| `wit_fixture_multibar_nondegenerate_and_nested` | 第 8d、11 项 | 21 点多格非退化夹具 `multiBarDivFrame`（`endpointDiff = (12, 6)`、`posVar = (14, 8)`、`unitSpeed + posVar = (14, 11)`、`segSlope = (3, 3/2)`）与跨级别双层分析器 `multiBarNestAnalysis`（验证 `NestedDivChain` 与 `StrictNestedDivChain` 成立）。 |
| `wit_trendEndClassify_nonexhaustive` | 第 6、8b 项 | 延拓后形成相邻上涨块与盘整块、`oldTrend? = some [0, 8]`，但 `trendEndClassify` 对三个 `TrendEndCase` 标签均返回 `false`。 |
| `wit_firstPoint_and_confirmedCase_boundaries` | 第 8a 项 | 无独立离开段完成块排除 `isFirstSell`（即使常真力度判定）；以及有 `isFirstSell = true` 但在刷新极值尾段 `[17]` 上 `confirmedCase? = none`。 |
| `wit_trendSide_classifyTrend_alignment_and_counterexamples` | 第 7 项 | `sameScope` 被 `marks` 清空时 `classifyTrend = some .uptrend` 而 `trendSide = false`；`sameScope` 混入第二枢时 `classifyTrend = some .consolidation` 而 `trendSide = true`；对齐时二者相等。 |
| `wit_smallToBig_separation_and_premise` | 第 8c 项 | 自由 `DivAnalysis` 下小级确认背驰加 `oldTrend?` 成立而无次级三类点使 `SmallDivTriggersBigTurn = false`；次级三类点加小级确认背驰而无大级转折使 `SmallDivTriggersBigTurn = false`；并复用 `Fm83Turn.analyseW3` 确认 `SmallDivTriggersBigTurn = true` 前提可满足。 |
| `wit_extreme_force_four_combinations` | 第 8e 项 | 固定窗口与配方下 `(MakesNewExtreme, forceWeaker)` 的四种布尔组合 `(T,T)`、`(T,F)`、`(F,T)`、`(F,F)`（严格档与非严格档一致）。 |
| `wit_double_divergence_and_third_center_case` | 第 9a、9e 项 | 下跌两枢在线趋势底背驰后延拓全程低于第二枢核下沿（`DivConfirmed = false`），反而在下方走出严格下移的第三下跌中枢，并在延拓前缀再次触发在线趋势底背驰。 |
| `wit_extremeRef_1101_c4_true_c3_false` | 第 10 项 | 补齐参照集四读法缺失的第 7 个可达真值向量 `1101`（`C1 = T, C2 = T, C3 = F, C4 = T`）。 |
| `wit_prefix_and_mirror_premises_satisfiable` | 第 1、11 项 | 验证第 1 项所有带前提陈述与 `DivJudgeMirrorEquiv` 内层前提可满足，并通过公开定理沿用 FM-25 夹具 `fixtureDivFrameConsol` 与 `fixtureDivFrameTrend`。 |

## 六、观察

1. **FM-25 夹具在 Lean 4.36 `module` 体系下的可见性限制**：`ChanTest/SignalWitnesses.lean` 使用了 `module` 加 `public section`（未加 `@[expose]`）。跨 `module` 的文件通过 `public import ChanTest.SignalWitnesses` 导入 `fixtureDivFrameConsol` 与 `fixtureDivFrameTrend` 后，这两个 `def` 的定义体对 `decide +kernel` 不透明，无法直接展开内部字段进行新的内核求值，只能引用其已证公开定理 `fixture_divframe_consol_ok` 与 `fixture_divframe_trend_ok`。本票新写的 `Fm41Witnesses.lean` 统一采用 `@[expose] public section`，确保后续 FM-51 可直接对本票新夹具做内核计算；若 FM-25 尚未关票，建议顺手将 `SignalWitnesses.lean` 补上 `@[expose]`。
2. **第 10 项参照集四读法的真值向量完备性**：由基线 `DivergenceLimitsExtremeRef.lean` 已证三条蕴含（`C3 → C1`、`C2 → C1`、`C4 → C2`），`2^4 = 16` 个向量中逻辑可达的恰好为 `7` 个（`0000`、`1000`、`1010`、`1100`、`1101`、`1110`、`1111`）。基线 `Fm2556ExtremeRefWitnesses.lean` 已有 6 个，唯独漏掉 `1101`（即 `C4 = true` 而 `C3 = false`，发生在锚覆盖不落于 `[min trendStart w.earlier.first, w.later.first]` 时）。补上 `wit_extremeRef_1101_c4_true_c3_false` 后，全部 7 个可达向量与 8 个可分离有序对已 100% 闭环。
3. **第 8a 项的无多余前提结构推导**：在 `confirmedCase_divergentExit_has_independent_exit` 中，起初预期推导 `z'.stop < finished.stop` 需要额外假设段末坐标严格递增；精读定义后发现，由 `TrendDiv` 隐含的 `progresses` 严格不等式可得 `w.first < w.last`，配合 `endZ ≤ w.first`、`Finished.inside` 及 `DivFrame.chronological` 自带的单调不减序（`a.source.last ≤ b.source.first ≤ b.source.last`），逆否即无条件推出 `z'.stop < finished.stop`，无需任何额外假设。
4. **第 8f 项两可延拓定理可直接强化到 `DivTouchedCore`**：`DivOnline = true` 蕴含末点 `now` 满足 `ahead side now (edge side z.core)` 且 `now ∈ samples h spec.window.later`，故取单点尾段 `[edge side z.core]` 不但使 `DivConfirmed = true`，而且同时满足更严的 `DivTouchedCore = true`；取超极值单点尾段即得 `DivConfirmed = false`，无任何多余前提。
5. **第 7 项 `sameScope` 切点清空的严格边界**：`sameScope d since n` 的清空条件是 `s.source.last + 1 < n`（严格小于），因此当末段 `source.last = 7` 时，`n = 8` 尚不触发清空，`n = 9` 才清空为 `[]`；该边界已在 `wit_trendSide_classifyTrend_alignment_and_counterexamples` 中经内核验证。

## 七、两份交付文件的 SHA-256

- `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm41/Fm41Stmts.lean`：
  `7f9d2a52af847da418409e0723329f726f69641e2651698fc4ff3ea1c3c34c18`
- `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-draft-fm41/Fm41Witnesses.lean`：
  `8fb9ce4070604396b4c25f4d772cea4f8cb1b5fce748e0886c5d4357333329f7`
