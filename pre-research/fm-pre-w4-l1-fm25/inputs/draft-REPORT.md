# FM-25（#2708）M15 买卖点谓词族陈述起草报告

## 一、环境、基线与磁盘读数

- 仓库：`Newchanlun/NewChanlun`，议题：`https://github.com/Newchanlun/NewChanlun/issues/2708`
- 任务书来源：孤立分支 `pack/w4-stmts` 提交 `1519ff8a3c821c529955f046b34b5f5628a6d80b`，路径 `pack/w4-stmts/briefs/DRAFT-FM-25.md`，SHA-256 核对一致：`8c9aabd0a1f4aa22e7ec67e3a773501a9dbd0d53c8321843a396026252197204`（本地副本见 `logs/brief.md`）。
- 主干基线提交：`8852fec33e6a2750b45f803e6a93bb354efb75fe`。
- 共享主检出 `/Users/silencehan/Projects/NewChanlun` 全程零写操作、零 `git fetch`、零新建 worktree。
- 工作目录在 OrbStack Linux `/var/tmp/fm-pre-w4-draft-fm25/` 内完成无 blob 稀疏检出（仅 `formal_math` 与 `scripts`），只读 bind 挂载金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 至 `formal_math/.lake/packages`，通过 `scripts/build_deps.sh` 仅增量编译本项目所需模块（`Chan.Defs.Signal.{Phase,Points,Rhythm,RhythmTimeline}`、`Chan.Defs.Dynamics.Divergence`、`Chan.Proofs.DirectionReadersStructure`、`Chan.Audit.Cases.Fm82BottomThirdSell`，2023 jobs，约 12 秒，未触碰金源与 Mathlib，日志见 `logs/build_deps.log`）。
- 磁盘读数（`df -h`）：
  - 作业初期：Mac 主机 `/` 可用 48Gi，`/Volumes/AgentStorage` 可用 21Gi，OrbStack Linux `/` 可用 46Gi。
  - 核验后复测：Mac 主机 `/`（`/dev/disk3s1s1`，926Gi 总量，15Gi 已用，56Gi 可用，22%），`/Volumes/AgentStorage`（`/dev/disk7s1`，931Gi 总量，911Gi 已用，20Gi 可用，98%），OrbStack Linux `/`（`/dev/vdb1`，112G 总量，59G 已用，54G 可用，53%）。

## 二、票 #2708 全部 12 项逐项对照主干表

本节按票面「待证清单」逐项并拆分子项对照主干 `8852fec33e6a2750b45f803e6a93bb354efb75fe` 的定义与全部已有定理（检索覆盖 `Chan/Defs/`、`Chan/Proofs/`、`Chan/Audit/`、`ChanTest/`，完整公开定理行号表存 `logs/public_theorems_index.txt` 与 `logs/audit_deliverables.log`）。

| 票面项 | 子项说明 | 主干已有（全限定名、路径与行号） | 覆盖度与差额 | 本次处置 |
| :--- | :--- | :--- | :--- | :--- |
| 1 | 正式三买及三类/类三类点蕴含 `Center.thirdAt` | `Chan.Defs.Signal.thirdGeometry` / `thirdPoint` / `isThirdBuy` / `isThirdSell` / `isPseudoThirdBuy` / `isPseudoThirdSell`（`Chan/Defs/Signal/Points.lean:77-122`）；`Chan.Defs.Center.Center.thirdAt`（`Chan/Defs/Center/Center.lean:152`）；主干证明层尚无直接蕴含定理（`ChanTest/Fm10bChoiceSignal.lean:194-287` 仅为特定事件参数下的特例引理） | 缺一般定理 | 新增 5 条一般陈述：`thirdPoint_implies_thirdAt`、`isThirdBuy_implies_thirdAt`、`isThirdSell_implies_thirdAt`、`isPseudoThirdBuy_implies_thirdAt`、`isPseudoThirdSell_implies_thirdAt` |
| 2 | 一类点蕴含结构条件与 `judge` 为真 | `Chan.Proofs.SecondPointCandidatesAgreement.firstPoint_implies_completedTurnNoDiv`（`SecondPointCandidatesAgreement.lean:45`）、`firstPoint_implies_localTurnAnchor`（`:76`）、`firstPoint_implies_recent_some`（`:105`） | 覆盖不全：已有定理导出无背驰完成折返、局部折返锚与前枢存在，但未拆出完成块 `b ∈ d.ledger.completed` 的 `b.stop = cut`、`classifyTrend` 方向、`closingDir?`、`prices?`、`firstExit` 出核条件、`8 ≤ cut` 及连接段 `judge d z i (cut - 1) = true` | 新增 1 条完整一般陈述：`firstPoint_implies_structure_and_judge` |
| 3 | 二类点蕴含其前两段处有一类点 | `Chan.Proofs.SecondPointCandidatesDefs.main_none_of_not_firstPoint`（`SecondPointCandidatesDefs.lean:456`）与 `allWith_needPrior`（`:465`）；`SecondPointCandidatesAgreement.secondPointCore_requireTransition_phase`（`:491`）与 `secondPointWith_requireTransition_phase`（`:509`） | 覆盖不全：`main_none_of_not_firstPoint` 为逆否形式（无一类点则 `secondStrength? = none`），未打包正向导出 `3 ≤ cut`、理论下界 `10 ≤ cut` 与 `10 ≤ d.steps.length`、`cut = d.origin + 2`、`phaseAt = some .transition` 及 `isSecondBuy`/`isSecondSell` 特化 | 新增 3 条一般陈述：`secondStrength_some_implies_firstPoint`、`isSecondBuy_implies_isFirstBuy`、`isSecondSell_implies_isFirstSell` |
| 4 | 最强档二类点蕴含离开段下标不小于成核起点加 3 | 主干无直接定理 | 缺；经定义分析与小模型实算发现，由 `d.recent 0 (cut - 2) = some z` 得 `z.start + 3 ≤ cut - 2`，同时由 `StageLedger.respectsCuts` 与 `accounts` 强制推出 `z.stop < cut - 2` | 新增 1 条一般陈述：`secondStrength_strongest_implies_departure_ge_seed_add_three`；具体见证见 `strongest_dual_view_third_buy_coincide` 与 `premise_witness_first_and_second_sell` |
| 5a | 同一分解同一切点上各类买卖点互斥 | 已有：`DirectionReadersCoupling.firstPoint_oscillation_disjoint`（`:52`）、`oscillation_buy_sell_disjoint`（`:65`）、`firstPoint_buy_sell_disjoint`（`:87`）；`SecondPointCandidatesAgreement.secondPointCore_requireTransition_disjoint_thirdPoint`（`:529`）、`secondPointCore_requireTransition_disjoint_oscillationPoint`（`:542`）、`secondPointWith_requireTransition_disjoint_third_and_osc`（`:555`） | 覆盖不全：缺现行主干谓词 `firstPoint` 与 `secondStrength?`、`firstPoint` 与 `thirdPoint`、`secondStrength?` 与 `thirdPoint`/`oscillationPoint`、`thirdPoint` 与 `oscillationPoint`、`secondStrength?` 买卖互斥、`thirdPoint` 买卖互斥 | 新增 7 条一般陈述：`firstPoint_secondStrength_disjoint`、`firstPoint_thirdPoint_disjoint`、`secondStrength_thirdPoint_disjoint`、`secondStrength_oscillationPoint_disjoint`、`thirdPoint_oscillationPoint_disjoint`、`secondStrength_buy_sell_disjoint`、`thirdPoint_buy_sell_disjoint` |
| 5b | 二买最强档与第三类买点的重合界线（二三合一） | 主干无直接定理 | 缺；经实算与推演，在**同一分解账本中的原末枢 `z`** 上，`z.stop < cut - 2` 强制导致 `z.thirdAt side d.steps (cut - 2) = false`，换 `origin` 也不重合；真正的「二三合一」在**同一段表的双视角分解**下成立（新视角报二买最强档，旧枢延伸视角报正式三买） | 新增 1 条一般陈述：`strongest_not_same_center_thirdAt`；新增 1 条双视角重合兼同枢不重合内核见证：`strongest_dual_view_third_buy_coincide` |
| 6a | 单层内三类点按深度 `d.depth` 的分界 | 主干仅定义 `isThirdBuy`/`isThirdSell`（要求 `0 < d.depth`）与 `isPseudoThirdBuy`/`isPseudoThirdSell`（要求 `d.depth = 0`），`Closeout2320Regressions.w19c_depth_zero_routes_to_pseudo`（`:536`）仅为单点回归 | 缺一般分界定理 | 新增 1 条一般陈述：`thirdPoint_depth_partition` |
| 6b | 跨级别买卖点级别定理 | 主干无（`Points.lean` 四个核心谓词均为单层 `Decomposition P` 签名，`firstPoint`/`secondStrength?`/`oscillationPoint` 不读取 `d.depth`） | **形状未定**（详第五节：缺塔上相邻层 `StageLedger` 相容约束、跨层 `StrengthJudge` 对应契约、跨层信号接口） | 登记为形状未定，不编造声明 |
| 7 | 完备性的结构版：任何走势类型的起点和终点都落在谓词族之一上 | 主干无正面定理；`Chan/Proofs/TrendTypeBasics.lean`（25 条定理）仅刻画 `classifyTrend` 分类与长度；`Fm82Oscillation.oscillationWithoutAnyClass`（`:56`）与 `Fm83Turn.b18_finishedTurnWithoutThreeLabels`（`:494`）给出局部缺失见证但未按「完成块起止点对十谓词」定向反证 | **在现行声明下为假**：取 `Finished` 完成块（按 `classifyTrend` 分类为盘整或趋势）且「落在」读为十个主干信号谓词之一为真时，起点 `0` 在一切分解下恒无信号，终点在盘整完成块与非背驰趋势完成块上亦全假 | 新增 1 条一般陈述 `cut_zero_no_signal`；新增 2 条内核反例：`completeness_structural_consolidation_counterexample`、`completeness_structural_nondiv_trend_counterexample` |
| 8a | 分解与阶段不变量 | 已有：`RhythmTimelineBasics.reorigin?_isSome_iff`（`:495`）至 `firstPointAt_le_length`（`:542`）；`RealEndpoints.lean`（24 条）与 `TowerCloseout.lean`（3 条）刻画塔与端点；`SecondPointCandidatesAgreement.lean:363` 私有引理涉及局部 `phaseAt` | 覆盖不全：缺 `Decomposition.recent` 规范与单调性、`prices?` 存在与区间界、`phaseAt` 域充要条件与 `origin` 处恒为 `.transition` | 新增 6 条一般陈述：`recent_spec`、`recent_mono`、`prices?_isSome_iff`、`prices?_eq_some_spec`、`phaseAt_isSome_iff`、`phaseAt_origin`（连同 `cut_zero_no_signal` 共 7 条） |
| 8b | 买点定律的改正版（补上卖点一侧） | 单层镜像已有：`DirectionReadersStructure.oscillationPointWith_mirror`（`:262`）、`firstPointWith_mirror`（`:383`）；`SecondPointCandidatesMirror.firstPoint_mirror`（`:206`）、`secondStrengthCore_mirror`（`:368`）、`secondStrength_main_mirror`（`:463`）。跨级买点定律本体无 | 拆两层：(i) 单层买卖双侧镜像尚缺 `thirdGeometry`、`thirdPoint`、`isThirdBuy`/`isThirdSell`、`isPseudoThirdBuy`/`isPseudoThirdSell`、确认震荡点、`constructionOutcome?`、`rhythmAt?`；(ii) 跨级「大级别二买由次级别一买构成」本体**形状未定**（同项 6b 且 `#2597` 尚未冻结无本级一类点时的跨级入口） | 单层镜像新增 1 个辅助定义 `rhythmDual` 与 7 条一般陈述；跨级本体登记为形状未定（详第五节） |
| 8c | 底、中间、顶三阶段的状态机定理 | 主干 W3 `#2596` 已完整入库 `Chan/Proofs/RhythmBasics.lean`（17 条公开定理）与 `Chan/Proofs/RhythmTimelineBasics.lean`（43 条公开定理），详细逐条清单见下节「二附表」 | 基本完全覆盖单锚点与全时间轴状态机的判定充要、转移律、中间态吸收性、忠实性与无重叠策略一致性；仅缺买卖侧镜像等变（`constructionOutcome?_mirror`、`rhythmAt?_mirror`） | 引用已有 60 条定理不另证；补 2 条镜像等变陈述（计入 8b） |
| 9 | 阶段单向推进为假（震荡到离开再回到震荡） | 全仓无该反例：`ChanTest/Closeout2320Regressions.w15_phase_at_boundaries`（`:712`）仅验证 `phaseAt` 在合法切点 7 为 `.oscillation`、越界 8 与 0 为 `none`；`SameLevelNoCapWitnesses.lean:135` 虽含 `[0, 1, 0, 3, 2, 3, 0]` 但用于空塔口径而非阶段回跳 | 缺该反例 | 按附录读数 `[0, 1, 0, 3, 2, 3, 0]` 用 `Chan.Defs.Signal.phaseAt` 新增内核见证：`phase_non_monotone_osc_dep_osc`（切点 3 震荡、4 与 5 离开、6 退回震荡） |
| 10a | 两种合法分解对同一点是否第三类卖点结论相反 | `Chan.Audit.Cases.Fm82BottomThirdSell.thirdSellThenNonBreakingSecondBuy`（`Fm82BottomThirdSell.lean:29`）在同段表上给 `oldView`（`noCapRule`、`origin = 0`）于切点 9 报 `isThirdSell = true`、`newView`（`sampleRule`、`origin = 8`）于切点 10 报次强二买，但未在定理中显式断言 `isThirdSell newView 9 = false`，且两分解规则与起点均不同 | 覆盖不全：缺同规则同深度同起点的严格反例，且缺对 `Fm82BottomThirdSell` 切点 9 双视角三卖相反的显式断言 | 新增 2 条内核见证：`same_rule_two_decomps_opposite_thirdSell`（同 `noCapRule`、同深度 1、同起点 0，切点 7 三卖一真一假）与 `fm82_bottom_views_opposite_thirdSell_at_9` |
| 10b | 版本一与版本四判定不同的最小例 | `Chan.Audit.Separation.Fm82SecondBuy.v4WeakButV1Rejects`（`Fm82SecondBuy.lean:133`）给出 10 段实算分离（端价 `(14, 17, 13)`，版本四弱二买成立、版本一不破低门为假）；`#2628` Comment 2 与 Comment 4 记明旧字面命题 `Chan.Audit.Literal.b10_v1AndV4Separated` 含自由均线布尔字段 `isFemaleFirstKiss`，待 `#2598` 定口径 | 结构分离已入库，但主干未证明「10 段即理论最小段数」 | 由 `secondStrength_some_implies_firstPoint` 给出 `10 ≤ d.steps.length` 一般下界，新增内核复核见证 `v4_vs_v1_min_length_ten`；不填自由均线布尔字段，尊重 `#2628` 独审裁定 |
| 10c | 第三类卖点在底部误触发 | `Chan.Audit.Cases.Fm82BottomThirdSell.thirdSellThenNonBreakingSecondBuy`（`:29`）、`integerProjectionExact`（`:54`）、`computedScenarioSeparates`（`:64`）、`literalSeparationFromHistory`（`:71`） | 已完全覆盖（含实算分离与字面层投影） | 直接引用主干定理，另附 `fm82_bottom_views_opposite_thirdSell_at_9` 补明切点 9 新视角为假 |
| 11 | 两条待裁事项：破坏与信号是否应当同判；#2320 裁定四的论证重做 | 查证 `#2296`（18 条评论）、`#2555`（2 条评论）、`#2570`（2 条评论），并对照 `Chan/Audit/Separation/Fm82ThirdPoints.lean` | 现状已查清（详第六节）：11a 主干冻结分离不同判，U-3 独立模板与正式接口留台账 B-11 待选；11b 中 S2 离开段读收笔已未重开并随 `#2570` 入库，4.4 节一般出核对齐仍为证明阶段未完成义务 | 本工位不裁，完整登记现状、精确评论 URL 与未决范围（见第六节） |
| 12 | 账本夹具一次做好，供 FM-41 共用 | 主干账本核心类型为 `Chan.Defs.Signal.StageLedger`（封装于 `Decomposition`），FM-41 背驰框架类型为 `Chan.Defs.Dynamics.DivFrame`（`Divergence.lean`），`RealEndpoints.tower_allStages_divFrame_exists`（`:871`）提供存在性桥接，尚缺覆盖全阶段形状并直接可算的共享夹具族 | 缺系统化可计算夹具族 | 新增 5 组经内核核验的账本夹具及验证定理（中阴无枢、单枢双向在线/确认震荡、二类买点三档全覆盖、FM-41 趋势背驰 `DivFrame`、FM-41 盘整背驰 `DivFrame`），并列出 FM-41 背驰读数接口需求（见第七节） |

### 二附表：项 8c 主干 `RhythmBasics.lean` 与 `RhythmTimelineBasics.lean` 已有 60 条公开定理逐条对照

以下 60 条公开定理全部存在于基线 `8852fec33e6a2750b45f803e6a93bb354efb75fe`，已覆盖单锚点与全时间轴的三阶段状态机理论，本工位直接引用、不另重写。

#### 1. `formal_math/Chan/Proofs/RhythmBasics.lean`（17 条）

| 行号 | 全限定名 | 覆盖内容 |
| ---: | :--- | :--- |
| 124 | `Chan.Proofs.RhythmBasics.constructionOutcome?_eq_none_iff` | 单锚点构造结果为空的充要条件（无一类点或切点越界） |
| 156 | `Chan.Proofs.RhythmBasics.constructionOutcome?_origin` | 观察起点处一类点成立时构造结果为 `.forming` |
| 173 | `Chan.Proofs.RhythmBasics.constructionOutcome?_settled` | 构造一旦进入 `.completed` 或 `.failed` 后在后续切点保持不变 |
| 220 | `Chan.Proofs.RhythmBasics.inConstruction_iff` | `inConstruction` 与 `constructionOutcome? = some .forming` 等价 |
| 227 | `Chan.Proofs.RhythmBasics.inConstruction_of_le` | 构造中状态向更早合法切点回溯保持 |
| 270 | `Chan.Proofs.RhythmBasics.completed_imp_third` | 构造完成蕴含存在同侧第三类买卖点切点 |
| 317 | `Chan.Proofs.RhythmBasics.failed_imp_third` | 构造失败蕴含存在反侧第三类买卖点切点 |
| 364 | `Chan.Proofs.RhythmBasics.constructionOutcome?_sides_exclusive` | 同一分解同一切点上买侧与卖侧构造不同时有值 |
| 383 | `Chan.Proofs.RhythmBasics.rhythmAt?_eq_bottom_iff` | `rhythmAt? = some .bottom` 充要条件（买侧构造中） |
| 397 | `Chan.Proofs.RhythmBasics.rhythmAt?_eq_top_iff` | `rhythmAt? = some .top` 充要条件（卖侧构造中） |
| 411 | `Chan.Proofs.RhythmBasics.rhythmAt?_eq_middle_iff` | `rhythmAt? = some .middle` 充要条件（任一侧已结清完成或失败） |
| 465 | `Chan.Proofs.RhythmBasics.rhythmAt?_eq_none_iff` | `rhythmAt? = none` 充要条件 |
| 480 | `Chan.Proofs.RhythmBasics.rhythmAt?_origin_bottom_iff` | 观察起点处读作 `.bottom` 当且仅当一买成立 |
| 494 | `Chan.Proofs.RhythmBasics.rhythmAt?_origin_top_iff` | 观察起点处读作 `.top` 当且仅当一卖成立 |
| 508 | `Chan.Proofs.RhythmBasics.rhythmAt?_isSome_of_le` | 单锚点节奏有值向更早合法切点保持 |
| 531 | `Chan.Proofs.RhythmBasics.rhythm_step` | 单步推进状态机转移律（底/顶可保态或转中间，不直接底顶互跳） |
| 598 | `Chan.Proofs.RhythmBasics.rhythm_middle_absorbing` | 单锚点下 `.middle` 为吸收态 |

#### 2. `formal_math/Chan/Proofs/RhythmTimelineBasics.lean`（43 条）

| 行号 | 全限定名 | 覆盖内容 |
| ---: | :--- | :--- |
| 495 | `Chan.Proofs.RhythmTimelineBasics.reorigin?_isSome_iff` | `reorigin?` 有值充要条件 `o ≤ d.steps.length` |
| 500 | `Chan.Proofs.RhythmTimelineBasics.reorigin?_fields` | `reorigin?` 保持除 `origin` 外的全部字段不变 |
| 508 | `Chan.Proofs.RhythmTimelineBasics.reorigin?_reorigin?` | 连续两次 `reorigin?` 合并律 |
| 515 | `Chan.Proofs.RhythmTimelineBasics.reorigin?_origin` | 以当前 `d.origin` 换起点返回自身 |
| 521 | `Chan.Proofs.RhythmTimelineBasics.firstPointAt_reorigin` | `firstPointAt` 对换起点不变 |
| 527 | `Chan.Proofs.RhythmTimelineBasics.firstPointAt_origin` | `origin` 处 `firstPointAt` 归约到 `firstPoint` |
| 532 | `Chan.Proofs.RhythmTimelineBasics.firstPointAt_sides_exclusive` | 同切点 `firstPointAt` 买卖互斥 |
| 542 | `Chan.Proofs.RhythmTimelineBasics.firstPointAt_le_length` | `firstPointAt` 为真蕴含切点不越界 |
| 549 | `Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_spec` | 选出的锚点不大于当前切点且该处存在一类点 |
| 557 | `Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_latestPoint_eq_some_iff` | `latestPoint` 策略下锚点存在的充要条件 |
| 569 | `Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_latestActive_eq_some_iff` | `latestActive` 策略下锚点存在的充要条件 |
| 580 | `Chan.Proofs.RhythmTimelineBasics.originActive_imp_firstPointAt` | 活动锚点蕴含该处存在一类点 |
| 586 | `Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_active_originActive` | 存在活动锚点时活动策略选出活动锚点 |
| 595 | `Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_active_of_choose` | 活动策略在自定义选择器下的选锚刻画 |
| 613 | `Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_active_fallback` | 无活动锚点时活动策略回退至最近点锚点 |
| 642 | `Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_eq_none_iff` | 锚点为空的充要条件 |
| 652 | `Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_self` | 切点自身即一类点时的锚点性质 |
| 658 | `Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_latestPoint_mono` | `latestPoint` 策略锚点随切点单调非降 |
| 668 | `Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_reorigin` | 锚点选择对 `reorigin?` 不变 |
| 678 | `Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_reorigin` | 时间轴节奏对 `reorigin?` 不变 |
| 686 | `Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_eq_rhythmAt?` | 时间轴节奏等于在所选锚点换起点后的 `rhythmAt?` |
| 693 | `Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_isSome_iff` | 时间轴节奏有值的充要条件 |
| 716 | `Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_isSome_of_le` | 时间轴节奏有值向后单调保持 |
| 728 | `Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_at_firstBuy` | 一买切点处 `latestPoint` 读作 `.bottom` |
| 741 | `Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_at_firstSell` | 一卖切点处 `latestPoint` 读作 `.top` |
| 754 | `Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_single` | 单一类点区间上时间轴与单锚点节奏一致 |
| 805 | `Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_latestPoint_congr_prefix` | `latestPoint` 时间轴前缀同余性 |
| 837 | `Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_latestActive_congr_prefix` | `latestActive` 时间轴前缀同余性 |
| 887 | `Chan.Proofs.RhythmTimelineBasics.rhythmTimeline_step_of_anchor_eq` | 同锚点下时间轴一步状态转移律 |
| 902 | `Chan.Proofs.RhythmTimelineBasics.rhythmTimeline_latestPoint_step` | `latestPoint` 全时间轴状态机转移律 |
| 922 | `Chan.Proofs.RhythmTimelineBasics.bottom_imp_active` | 读作 `.bottom` 蕴含存在买侧活动构造 |
| 928 | `Chan.Proofs.RhythmTimelineBasics.top_imp_active` | 读作 `.top` 蕴含存在卖侧活动构造 |
| 934 | `Chan.Proofs.RhythmTimelineBasics.active_eq_middle_iff` | 活动策略读作 `.middle` 当且仅当无活动构造但有历史锚点 |
| 972 | `Chan.Proofs.RhythmTimelineBasics.faithful_active` | 活动策略忠实性 |
| 986 | `Chan.Proofs.RhythmTimelineBasics.active_bottom_or_top_of_both_active` | 双侧同时活动时活动策略必读 `.bottom` 或 `.top` |
| 998 | `Chan.Proofs.RhythmTimelineBasics.faithfulAt_of_both_active` | 双侧同时活动处的忠实性刻画 |
| 1013 | `Chan.Proofs.RhythmTimelineBasics.faithful_unique_of_not_both_active` | 非双侧同时活动处忠实读数唯一 |
| 1027 | `Chan.Proofs.RhythmTimelineBasics.active_representation` | 活动策略忠实表示定理 |
| 1064 | `Chan.Proofs.RhythmTimelineBasics.active_representation_iff` | 活动策略表示充要条件 |
| 1084 | `Chan.Proofs.RhythmTimelineBasics.not_both_active_of_noOverlap` | 无重叠前提下不出现双侧同时活动 |
| 1099 | `Chan.Proofs.RhythmTimelineBasics.rhythmAnchor?_policy_eq_of_noOverlap` | 无重叠前提下不同策略选出相同锚点 |
| 1106 | `Chan.Proofs.RhythmTimelineBasics.rhythmTimeline?_policy_eq_of_noOverlap` | 无重叠前提下不同策略时间轴节奏完全一致 |
| 1113 | `Chan.Proofs.RhythmTimelineBasics.faithful_latestPoint_of_noOverlap` | 无重叠前提下 `latestPoint` 策略满足忠实性 |

## 三、新增一般陈述清单（`Fm25Stmts.lean`，33 条）

命名空间：`Chan.Proofs.SignalBasics`，另有 1 个辅助定义 `rhythmDual : Rhythm → Rhythm`（将 `.bottom` 与 `.top` 互换、保持 `.middle`）。所有 33 条陈述均已在主干基线 `8852fec33e6a2750b45f803e6a93bb354efb75fe` 上通过 `lake env lean` 类型检查（日志见 `logs/check_stmts.log`），全仓零短名冲突（日志见 `logs/audit_deliverables.log`）。

说明：因主干 `Chan.Defs.Signal.secondStrength?`、`isSecondBuy`、`isSecondSell` 的类型被推导固定在宇宙 0（`P : Type`），其余谓词为全宇宙（`P : Type u`），下表中涉及二类点的定理均显式标明 `{P : Type}`。

| 序号 | 声明名 | 对应票面项 | 完整签名摘要 | 实算与核验结果 | 对应前提满足实例（`Fm25Witnesses.lean`） |
| ---: | :--- | :--- | :--- | :--- | :--- |
| 1 | `recent_spec` | 8a | `{P : Type u} [LinearOrder P] (d : Decomposition P) (since cut : Nat) (z : Center P) (h : d.recent since cut = some z) : z ∈ d.ledger.centers ∧ since ≤ z.start ∧ z.start + 3 ≤ cut ∧ z.stop ≤ d.steps.length ∧ d.steps.extract z.start z.stop = z.cover` | 由 `Decomposition.recent` 与 `StageLedger.actual` 核验一致；实算在 `strongestNewView` 与 `phaseReturnStage` 成立 | `strongest_dual_view_third_buy_coincide`、`premise_witness_recent_and_rhythm` |
| 2 | `recent_mono` | 8a | `(d : Decomposition P) (since cut₁ cut₂ : Nat) (z₁ z₂ : Center P) (hle : cut₁ ≤ cut₂) (h₁ : d.recent since cut₁ = some z₁) (h₂ : d.recent since cut₂ = some z₂) : z₁ = z₂ ∨ z₁.stop ≤ z₂.start` | 由 `StageLedger.chronological` 与 `filter` 末元性质核验一致；双枢实算 `3 ≤ 7` 时 `c1.stop = 3 ≤ 4 = c2.start` | `premise_witness_recent_and_rhythm` |
| 3 | `prices?_isSome_iff` | 8a | `(d : Decomposition P) (i : Nat) : (d.prices? i).isSome = true ↔ i < d.steps.length` | 由 `Decomposition.prices?` 分支定义直接吻合；无附加前提 | 无前提（实算示例见 `premise_witness_recent_and_rhythm`） |
| 4 | `prices?_eq_some_spec` | 8a | `(d : Decomposition P) (i : Nat) (en ex : P) (h : d.prices? i = some (en, ex)) : ∃ s, d.steps[i]? = some s ∧ en = s.entry ∧ ex = s.exit ∧ s.range.lo ≤ en ∧ en ≤ s.range.hi ∧ s.range.lo ≤ ex ∧ ex ≤ s.range.hi` | 由 `DirectedEndpoints.fromSeg` 与 `Seg` 端价不变式核验；实算切点 7 端价 `(19, 14)` 落包络内 | `premise_witness_recent_and_rhythm` |
| 5 | `phaseAt_isSome_iff` | 8a | `(d : Decomposition P) (cut : Nat) : (phaseAt d cut).isSome = true ↔ d.origin ≤ cut ∧ cut ≤ d.steps.length` | 由 `phaseAt` 边界门核验；在 `phaseReturnStage` 切点 `0..7` 逐点实算吻合 | 无前提（实算示例见 `phase_non_monotone_osc_dep_osc`） |
| 6 | `phaseAt_origin` | 8a | `(d : Decomposition P) : phaseAt d d.origin = some .transition` | 因任意中枢 `z.start + 3 ≤ d.origin` 与 `d.origin ≤ z.start` 矛盾故 `recent d.origin d.origin = none`；实算吻合 | 无前提（实算示例见 `phase_non_monotone_osc_dep_osc`、`fixture_transition_only_ok`） |
| 7 | `cut_zero_no_signal` | 7、8a | `{P : Type} [LinearOrder P] (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) : firstPoint d judge side 0 = false ∧ secondStrength? d judge side 0 = none ∧ thirdPoint d side 0 = false ∧ oscillationPoint d side 0 = false` | 各谓词在 `cut = 0` 下门控分别要求完成趋势块（`cut ≥ 8`）、`3 ≤ cut`、`2 ≤ cut`、`0 < cut`；全为假 | 无前提（实算示例见 `completeness_structural_consolidation_counterexample`） |
| 8 | `thirdPoint_implies_thirdAt` | 1 | `(d : Decomposition P) (side : Dir) (cut : Nat) (h : thirdPoint d side cut = true) : 2 ≤ cut ∧ phaseAt d cut = some .departure ∧ phaseAt d (cut - 2) = some .oscillation ∧ ∃ z, d.recent d.origin cut = some z ∧ z.thirdAt side d.steps (cut - 2) = true` | 逐行核对 `thirdPoint` 与 `thirdGeometry` 展开；实算 `strongestOldView` 切点 10 与 `oppThirdSellD1` 切点 7 均吻合 | `premise_witness_third_and_pseudo_both_sides` |
| 9 | `isThirdBuy_implies_thirdAt` | 1 | `(d : Decomposition P) (cut : Nat) (h : isThirdBuy d cut = true) : 0 < d.depth ∧ 2 ≤ cut ∧ ∃ z, d.recent d.origin cut = some z ∧ z.thirdAt .up d.steps (cut - 2) = true` | `isThirdBuy` 要求 `0 < d.depth` 且 `thirdPoint d .up cut = true`；实算吻合 | `premise_witness_third_and_pseudo_both_sides`、`strongest_dual_view_third_buy_coincide` |
| 10 | `isThirdSell_implies_thirdAt` | 1 | `(d : Decomposition P) (cut : Nat) (h : isThirdSell d cut = true) : 0 < d.depth ∧ 2 ≤ cut ∧ ∃ z, d.recent d.origin cut = some z ∧ z.thirdAt .down d.steps (cut - 2) = true` | 对称于第 9 条；实算 `oppThirdSellD1` 切点 7 吻合 | `premise_witness_third_and_pseudo_both_sides`、`same_rule_two_decomps_opposite_thirdSell` |
| 11 | `isPseudoThirdBuy_implies_thirdAt` | 1 | `(d : Decomposition P) (cut : Nat) (h : isPseudoThirdBuy d cut = true) : d.depth = 0 ∧ 2 ≤ cut ∧ ∃ z, d.recent d.origin cut = some z ∧ z.thirdAt .up d.steps (cut - 2) = true` | `isPseudoThirdBuy` 要求 `d.depth = 0`；实算 `thirdBuyBaseStage` 切点 10 吻合 | `premise_witness_third_and_pseudo_both_sides` |
| 12 | `isPseudoThirdSell_implies_thirdAt` | 1 | `(d : Decomposition P) (cut : Nat) (h : isPseudoThirdSell d cut = true) : d.depth = 0 ∧ 2 ≤ cut ∧ ∃ z, d.recent d.origin cut = some z ∧ z.thirdAt .down d.steps (cut - 2) = true` | `isPseudoThirdSell` 要求 `d.depth = 0`；实算 `thirdSellBaseStage` 切点 7 吻合 | `premise_witness_third_and_pseudo_both_sides` |
| 13 | `thirdPoint_depth_partition` | 1、6a | `(d : Decomposition P) (cut : Nat) : (isThirdBuy d cut = true ∨ isPseudoThirdBuy d cut = true ↔ thirdPoint d .up cut = true) ∧ ¬ (isThirdBuy d cut = true ∧ isPseudoThirdBuy d cut = true) ∧ (isThirdSell d cut = true ∨ isPseudoThirdSell d cut = true ↔ thirdPoint d .down cut = true) ∧ ¬ (isThirdSell d cut = true ∧ isPseudoThirdSell d cut = true)` | 由 `d.depth = 0` 与 `0 < d.depth` 互斥完备直接成立；实算吻合 | 无前提（实算示例见 `premise_witness_third_and_pseudo_both_sides`） |
| 14 | `firstPoint_implies_structure_and_judge` | 2 | `(d : Decomposition P) (judge : StrengthJudge P) (side : Dir) (cut : Nat) (h : firstPoint d judge side cut = true) : cut = d.origin ∧ phaseAt d cut = some .transition ∧ 8 ≤ cut ∧ ∃ b ∈ d.ledger.completed, b.stop = cut ∧ classifyTrend b = some (match side with \| .up => .downtrend \| .down => .uptrend) ∧ ∃ z prev rest entry lastPrice, b.centers.reverse = z :: prev :: rest ∧ d.closingDir? (cut - 1) = some side.flip ∧ d.prices? (cut - 1) = some (entry, lastPrice) ∧ z.stop < cut ∧ prev.stop < z.start ∧ firstExit z side.flip lastPrice = true ∧ ∃ i connector, prev.stop ≤ i ∧ i < z.start ∧ d.steps[i]? = some connector ∧ connector.dir = side.flip ∧ judge d z i (cut - 1) = true` | 逐项核对 `firstPoint` 定义体；两枢各至少 3 段、中间至少 1 连接段、末枢后至少 1 离开段故 `8 ≤ cut`；实算买侧与卖侧皆成立 | `strongest_dual_view_third_buy_coincide`、`premise_witness_first_and_second_sell` |
| 15 | `secondStrength_some_implies_firstPoint` | 3、10b | `{P : Type} [LinearOrder P] (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) (cut : Nat) (st : SecondStrength) (h : secondStrength? d judge side cut = some st) : 3 ≤ cut ∧ 10 ≤ cut ∧ 10 ≤ d.steps.length ∧ cut = d.origin + 2 ∧ firstPoint d judge side (cut - 2) = true ∧ phaseAt d cut = some .transition` | 结合 `firstPoint` 的 `8 ≤ cut - 2` 得 `10 ≤ cut`，结合 `phaseAt` 边界得 `10 ≤ d.steps.length`；三档实例均精确验证 | `fixture_second_strength_three_tiers_ok`、`premise_witness_first_and_second_sell` |
| 16 | `isSecondBuy_implies_isFirstBuy` | 3 | `{P : Type} [LinearOrder P] (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) (h : isSecondBuy d judge cut = true) : 3 ≤ cut ∧ isFirstBuy d judge (cut - 2) = true` | 第 15 条买侧特化；实算吻合 | `strongest_dual_view_third_buy_coincide` |
| 17 | `isSecondSell_implies_isFirstSell` | 3 | `{P : Type} [LinearOrder P] (d : Decomposition P) (judge : StrengthJudge P) (cut : Nat) (h : isSecondSell d judge cut = true) : 3 ≤ cut ∧ isFirstSell d judge (cut - 2) = true` | 第 15 条卖侧特化；实算吻合 | `premise_witness_first_and_second_sell` |
| 18 | `secondStrength_strongest_implies_departure_ge_seed_add_three` | 4 | `{P : Type} [LinearOrder P] (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) (cut : Nat) (h : secondStrength? d judge side cut = some .strongest) : ∃ z rebound test, d.recent 0 (cut - 2) = some z ∧ d.steps[cut - 2]? = some rebound ∧ d.steps[cut - 1]? = some test ∧ rebound.dir = side ∧ test.dir = side.flip ∧ ahead side (edge side.flip test.range) (edge side z.core) = true ∧ z.start + 3 ≤ cut - 2 ∧ z.stop < cut - 2` | 实算买侧与卖侧均得到 `z.start = 4, z.stop = 7, cut - 2 = 8`，满足 `4 + 3 ≤ 8` 与 `7 < 8`；且 `z.stop < cut - 2` 由账本切点与完成块约束强制保证 | `strongest_dual_view_third_buy_coincide`、`premise_witness_first_and_second_sell` |
| 19 | `firstPoint_secondStrength_disjoint` | 5a | `{P : Type} [LinearOrder P] (d : Decomposition P) (judge₁ judge₂ : StrengthJudge P) (s₁ s₂ : Dir) (cut : Nat) (h : firstPoint d judge₁ s₁ cut = true) : secondStrength? d judge₂ s₂ cut = none` | 由 `cut = d.origin` 与 `cut = d.origin + 2` 矛盾成立 | `strongest_dual_view_third_buy_coincide` |
| 20 | `firstPoint_thirdPoint_disjoint` | 5a | `(d : Decomposition P) (judge : StrengthJudge P) (s₁ s₂ : Dir) (cut : Nat) (h : firstPoint d judge s₁ cut = true) : thirdPoint d s₂ cut = false` | 由 `phaseAt = some .transition` 与 `some .departure` 互斥成立 | `strongest_dual_view_third_buy_coincide` |
| 21 | `secondStrength_thirdPoint_disjoint` | 5a | `{P : Type} [LinearOrder P] (d : Decomposition P) (judge : StrengthJudge P) (s₁ s₂ : Dir) (cut : Nat) (st : SecondStrength) (h : secondStrength? d judge s₁ cut = some st) : thirdPoint d s₂ cut = false` | 由 `phaseAt = some .transition` 与 `some .departure` 互斥成立 | `strongest_dual_view_third_buy_coincide` |
| 22 | `secondStrength_oscillationPoint_disjoint` | 5a | `{P : Type} [LinearOrder P] (d : Decomposition P) (judge : StrengthJudge P) (s₁ s₂ : Dir) (cut : Nat) (st : SecondStrength) (h : secondStrength? d judge s₁ cut = some st) : oscillationPoint d s₂ cut = false` | 由 `phaseAt = some .transition` 与 `some .oscillation` 互斥成立 | `strongest_dual_view_third_buy_coincide` |
| 23 | `thirdPoint_oscillationPoint_disjoint` | 5a | `(d : Decomposition P) (s₁ s₂ : Dir) (cut : Nat) (h : thirdPoint d s₁ cut = true) : oscillationPoint d s₂ cut = false` | 由 `phaseAt = some .departure` 与 `some .oscillation` 互斥成立 | `premise_witness_third_and_pseudo_both_sides` |
| 24 | `secondStrength_buy_sell_disjoint` | 5a | `{P : Type} [LinearOrder P] (d : Decomposition P) (judge₁ judge₂ : StrengthJudge P) (cut : Nat) (st : SecondStrength) (h : secondStrength? d judge₁ .up cut = some st) : secondStrength? d judge₂ .down cut = none` | 由反弹段方向 `rebound.dir = .up` 与 `.down` 互斥成立 | `strongest_dual_view_third_buy_coincide` |
| 25 | `thirdPoint_buy_sell_disjoint` | 5a | `(d : Decomposition P) (cut : Nat) (h : thirdPoint d .up cut = true) : thirdPoint d .down cut = false` | 由离开段方向 `s.dir = .up` 与 `.down` 互斥成立 | `premise_witness_third_and_pseudo_both_sides` |
| 26 | `strongest_not_same_center_thirdAt` | 5b | `{P : Type} [LinearOrder P] (d : Decomposition P) (judge : StrengthJudge P) (side : Dir) (cut : Nat) (h : secondStrength? d judge side cut = some .strongest) : ∀ z, d.recent 0 (cut - 2) = some z → z.thirdAt side d.steps (cut - 2) = false` | 由第 18 条推出 `z.stop < cut - 2`，违背 `Center.thirdAt` 要求离开段起点落于 `z.stop` 之内；实算 `strongestLastCenter.thirdAt .up strongestSteps 8 = false` | `strongest_dual_view_third_buy_coincide` |
| 27 | `thirdGeometry_mirror` | 8b | `{d : Decomposition P} {d' : Decomposition (OrderDual P)} (h : IsDualDecomp d d') (side : Dir) (cut : Nat) : thirdGeometry d' side.flip cut = thirdGeometry d side cut` | 由 `IsDualDecomp`、`Center.dual` 与 `ahead` 镜像对称核验一致 | `premise_witness_dual_decomp_mirror` |
| 28 | `thirdPoint_mirror` | 8b | `{d : Decomposition P} {d' : Decomposition (OrderDual P)} (h : IsDualDecomp d d') (side : Dir) (cut : Nat) : thirdPoint d' side.flip cut = thirdPoint d side cut` | 结合 `thirdGeometry_mirror` 与 `phaseAt` 不变性核验一致 | `premise_witness_dual_decomp_mirror` |
| 29 | `isThirdBuy_mirror` | 8b | `{d : Decomposition P} {d' : Decomposition (OrderDual P)} (h : IsDualDecomp d d') (cut : Nat) : isThirdSell d' cut = isThirdBuy d cut ∧ isThirdBuy d' cut = isThirdSell d cut` | 结合 `thirdPoint_mirror` 与 `h.depthEq` 核验一致 | `premise_witness_dual_decomp_mirror` |
| 30 | `isPseudoThirdBuy_mirror` | 8b | `{d : Decomposition P} {d' : Decomposition (OrderDual P)} (h : IsDualDecomp d d') (cut : Nat) : isPseudoThirdSell d' cut = isPseudoThirdBuy d cut ∧ isPseudoThirdBuy d' cut = isPseudoThirdSell d cut` | 结合 `thirdPoint_mirror` 与 `h.depthEq` 核验一致 | `premise_witness_dual_decomp_mirror` |
| 31 | `isConfirmedOscillation_mirror` | 8b | `{d : Decomposition P} {d' : Decomposition (OrderDual P)} (h : IsDualDecomp d d') (cut : Nat) : isConfirmedOscillationSell d' cut = isConfirmedOscillationBuy d cut ∧ isConfirmedOscillationBuy d' cut = isConfirmedOscillationSell d cut` | 结合主干 `oscillationPointWith_mirror` 与后继段方向镜像核验一致 | `premise_witness_dual_decomp_mirror` |
| 32 | `constructionOutcome?_mirror` | 8b、8c | `{d : Decomposition P} {d' : Decomposition (OrderDual P)} (h : IsDualDecomp d d') {jP : StrengthJudge P} {jD : StrengthJudge (OrderDual P)} (hj : ∀ z i k, jD d' z.dual i k = jP d z i k) (side : Dir) (cut : Nat) : constructionOutcome? d' jD side.flip cut = constructionOutcome? d jP side cut` | 结合主干 `firstPoint_mirror` 与第 28 条 `thirdPoint_mirror` 核验一致 | `premise_witness_dual_decomp_mirror` |
| 33 | `rhythmAt?_mirror` | 8b、8c | `{d : Decomposition P} {d' : Decomposition (OrderDual P)} (h : IsDualDecomp d d') {jP : StrengthJudge P} {jD : StrengthJudge (OrderDual P)} (hj : ∀ z i k, jD d' z.dual i k = jP d z i k) (cut : Nat) : rhythmAt? d' jD cut = (rhythmAt? d jP cut).map rhythmDual` | 结合第 32 条与 `rhythmDual` 核验一致（底顶互换、中间不变） | `premise_witness_dual_decomp_mirror` |

## 四、新增见证与账本夹具清单（`Fm25Witnesses.lean`，16 条）

命名空间：`ChanTest.SignalWitnesses`，共 16 条定理与 60 条辅助构造定义，全部以 `decide +kernel`、`decide`、`rfl`、`simp` 经 Lean 4.36.0 内核核验通过，零 `sorry`、零警告、零报错（日志见 `logs/check_witnesses.log`）。

| 序号 | 定理名 | 对应票面项 | 实算构造与核验结论 |
| ---: | :--- | :--- | :--- |
| 1 | `phase_non_monotone_osc_dep_osc` | 9 | 价列 `[0, 1, 0, 3, 2, 3, 0]` 建单枢（核 `[0, 1]`），`phaseAt` 切点 0 至 2 为 `.transition`，切点 3 为 `.oscillation`，切点 4 与 5 为 `.departure`，切点 6 因末段 `[0, 3]` 再触核退回 `.oscillation`，切点 7 为 `none` |
| 2 | `strongest_dual_view_third_buy_coincide` | 4、5b | 底背驰 8 段加反弹至 23、回试至 20（核上沿 19）；新视角切点 8 一买、切点 10 二买最强档，`z.start = 4`、`z.stop = 7`、`4 + 3 ≤ 8`、`7 < 8`，原末枢 `thirdAt = false` 且 `reorigin? 0` 后 `thirdPoint = false`；同段表旧枢延伸至 9 的旧视角在切点 10 报 `isThirdBuy = true` |
| 3 | `completeness_structural_consolidation_counterexample` | 7 | 4 段单枢盘整完成块 `[10, 15, 11, 16, 13]`，`classifyTrend = some .consolidation`，在全部 `origin ∈ 0..4` 与常真力度下起点 0 与终点 4 的十个信号谓词全为 `false` |
| 4 | `completeness_structural_nondiv_trend_counterexample` | 7 | 8 段非背驰上涨趋势完成块 `[10, 14, 11, 15, 19, 17, 21, 18, 28]`，`classifyTrend = some .uptrend`，真实端点差力度 `divJudge = false`，起止点 0 与 8 的十个信号谓词全为 `false` |
| 5 | `same_rule_two_decomps_opposite_thirdSell` | 10a | 7 段折线 `[12, 16, 12, 15, 8, 13, 6, 9]`，同规则 `noCapRule`、同深度 1、同起点 0 的两套合法分解（中枢 `[0, 6)` 核 `[12, 15]` vs `[3, 6)` 核 `[8, 13]`）在切点 7 分别报 `isThirdSell = true`（`.departure`）与 `false`（`.oscillation`） |
| 6 | `fm82_bottom_views_opposite_thirdSell_at_9` | 10a、10c | 在 `Fm82BottomThirdSell` 的 `oldView` 与 `newView` 上显式证明同段表切点 9 报 `isThirdSell` 一真一假 |
| 7 | `v4_vs_v1_min_length_ten` | 10b | 复核 `Fm82SecondBuy.v4WeakButV1Rejects` 恰好取理论最小段数 `10`，实算三价 `(14, 17, 13)` 满足版本四弱二买而不满足版本一不破低门 |
| 8 | `premise_witness_first_and_second_sell` | 2、3、4 | 卖侧 10 段顶背驰实例（`strongestPrices` 取负），满足一卖、二卖最强档、`z.start + 3 ≤ 8` 与 `z.stop < 8` 全部前提 |
| 9 | `premise_witness_third_and_pseudo_both_sides` | 1、6a | 深度 1 与深度 0 买卖双侧四类三类/类三类点前提满足实例 |
| 10 | `premise_witness_dual_decomp_mirror` | 8b、8c | 构造 `strongestOldView` 与 `dualOldView : Decomposition (OrderDual ℚ)` 证明 `IsDualDecomp` 与力度回调等变前提可满足 |
| 11 | `fixture_transition_only_ok` | 12 | 夹具 1（中阴无枢）：2 段严格交替 `[10, 12, 11]`，`CanSeedCenter = false`，切点 `0..2` 全为 `.transition` |
| 12 | `fixture_oscillation_both_ok` | 12 | 夹具 2（单枢双向震荡）：`[10, 16, 12, 18, 11, 17, 13]`（核 `[12, 16]`），切点 4 在线及确认震荡买皆真，切点 5 在线及确认震荡卖皆真 |
| 13 | `fixture_second_strength_three_tiers_ok` | 12 | 夹具 3（二类买点三档全覆盖）：分别在切点 10 实算取到 `.strongest`、`.intermediate`、`.weak` |
| 14 | `fixture_divframe_trend_ok` | 12 | 夹具 4（FM-41 趋势背驰帧）：将底背驰完成账本封装为 `DivFrame sampleRule 1 strongestPrices`，内核验证 `observed`、`chronological`、`trendWindowOfDecomp?` 有值、`divJudge = true` 与 `isFirstBuy = true` |
| 15 | `fixture_divframe_consol_ok` | 12 | 夹具 5（FM-41 盘整背驰帧）：`[20, 10, 14, 11, 15, 7]` 前 4 段建中枢 `[11, 14]`、开放尾段 `opened = some 4` 跌至 7 创低，内核验证 `consolWindowPair` 给出入枢窗、前后段端点差力度 `10` 与 `8` 且 `DivGeometry.passes = true` |
| 16 | `premise_witness_recent_and_rhythm` | 8a、8c | 补充前提满足实例：双枢 `recent_mono`（`c1.stop ≤ c2.start`）、`prices? 7 = some (19, 14)`、买侧 `rhythmAt? = some .bottom` 与卖侧 `rhythmAt? = some .top` |

## 五、形状未定项及所缺前置

两项内容在现行受锁声明基线 `8852fec33e6a2750b45f803e6a93bb354efb75fe` 上尚无法定出忠实的跨层陈述形状，登记如下：

1. **项 6b（跨级别买卖点级别定理）**：
   - 单层内 `d.depth` 对正式三类点与类三类点的分界已由 `thirdPoint_depth_partition` 陈述。
   - 但跨级「某级别买卖点与其相邻级别走势/买卖点的级别对应定理」在现行主干缺三件前置：
     1. **塔上相邻两层 `StageLedger` 的层间相容约束**：`Decomposition.ofTowerStage?`（`Chan/Defs/Signal/Phase.lean`）每次只为单个给定深度 `depth` 传入独立的 `certify` 证书与账本，主干没有约束深度 `k` 与深度 `k + 1` 两份 `Decomposition` 的中枢、完成块与 `origin` 之间对应关系的受锁结构；
     2. **跨层 `StrengthJudge` 对应契约**：`StrengthJudge P` 是按单层 `Decomposition P` 传入的黑盒回调，无相邻两层力度判定器的关联公理或标准构造；
     3. **跨层买卖点谓词接口**：`Points.lean` 中四个核心谓词全部只收单个 `Decomposition P`，且 `firstPoint`、`secondStrength?`、`oscillationPoint` 均不读取 `d.depth`。
2. **项 8b（跨级买点定律改正版本体：大级别二类买卖点由次级别相应走势一类买卖点构成）**：
   - 单层内买卖双侧镜像对称已由主干已有定理加本次 7 条新陈述补齐。
   - 但跨级买点定律本体除缺少上述 6b 的全部三件跨层前置外，还受 `#2597` 裁定约束（见 `#2296` Comment 13 第二节第 1 件）：现行受锁 `secondStrength?`、`isSecondBuy`、`isSecondSell` 已限定为「已有本级一类点之后的子入口」，无本级一类点时的跨级替代锚（含次级别一类点候选 `cfgC2a`/`cfgC2b`）在 `#2597` 中仅作并列登记、尚未冻结入受锁声明，故无法在当前锁基线上写出跨级买点定律本体的忠实陈述。

## 六、项 11 两条待裁事项的查证现状（本工位不裁）

经通读 `#2296`（18 条评论）、`#2555`（2 条评论）、`#2570`（2 条评论）全文（本地存档见 `logs/issue-2296.md`、`logs/issue-2555.md`、`logs/issue-2570.md`），两条待裁事项截至主干 `8852fec33e6a2750b45f803e6a93bb354efb75fe` 的处理状态如下：

### 1. 项 11a：破坏与信号是否应当同判

- **处理状态**：主干声明冻结基线维持**分离不同判**，未重开改为同判；相关端点/极值出核差异（U-3）登记为「现行不改、部分待选（台账 B-11）」。
- **具体依据与引用评论**：
  - 主干受锁声明 `Center.thirdAt` 与 `thirdPoint` / `isThirdBuy` / `isPseudoThirdBuy` 保持分层分离，`Chan/Audit/Separation/Fm82ThirdPoints.lean` 已入库 `destroyedButEntryOutside`、`destroyedButNotListed`、`destroyedButOnlyPseudo`、`fixedPairSeparates` 等分离见证。
  - `#2296` Comment 4（`https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7471485952`）第一类第 10 条指出：独立模板 `BreakoutRetest` 含跳空与端点两开关，现行 `firstExit` 比实际末价与核沿，正式 `thirdGeometry` 不调用该模板。
  - `#2296` Comment 6（`https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7482176753`）与 Comment 11（`https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7486215327`）明确：第 10 条 U-3（B-11）保留现行，不能把模板回归写成正式信号已支持切换。
  - `#2296` Comment 13（`https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7488999637`）第四节第 10 条正式定调「现行不改，登记为部分待选（台账 B-11）」，并由 Comment 18（`https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7500973454`）作为证明阶段声明基线关票。
- **未处理部分需裁什么**：若未来要改变现行分离口径或把 `BreakoutRetest` 的跳空/端点开关接入正式 `thirdGeometry` 与 `firstExit` 的共同接口，需新开普通决策裁定三点：是否将中枢破坏与三类买卖点信号合为同一谓词、正式三类点离开段是否允许跳空离开、以及三卖与一买出核统一采用端价还是包络极值（如改定义须走 `decl` PR 改声明锁）。

### 2. 项 11b：`#2320` 裁定四的论证重做

- **处理状态**：分为两半，**前半（S2 离开段读收笔）已明确不重开并完成定理与文档串入库**；**后半（裁定四第 4.4 节「三卖离开段与一买结构出核对齐」）尚未完成一般性证明，仍作为证明阶段义务挂账**。
- **具体依据与引用评论**：
  - 前半（S2 离开段读收笔）：`#2555` Comment 1（`https://github.com/Newchanlun/NewChanlun/issues/2555#issuecomment-7470586337`）与 `#2296` Comment 4（`https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7471485952`）第四类均写明「离开段读收笔（`#2320` 裁定四的 S2），`#2555` 没有重开」；`#2555` 的定理见证与文档串修订已随 `#2570` Comment 1（`https://github.com/Newchanlun/NewChanlun/issues/2570#issuecomment-7474095436`，PR `#2576`）与 Comment 2（`https://github.com/Newchanlun/NewChanlun/issues/2570#issuecomment-7476993430`，PR `#2578`）全部合入并关票。
  - 后半（第 4.4 节出核对齐）：`#2296` Comment 4 第二节明确记为「裁定四第 4.4 节的三卖离开段与一买结构出核对齐：仓外只在实际收束价等于离开段低点时证过」；`#2296` Comment 13 第六节将其纳入带进证明阶段的义务，截至基线 `8852fec33e` 主干未见一般性定理。
- **未处理部分需裁什么**：需明确第 4.4 节对齐究竟在「实际收束价等于离开段极值（端价与包络重合）」的条件下作为证明层定理补齐，还是要在不假设端价等于极值的一般 `Seg` 上改动 `firstExit` 或 `thirdGeometry`（后者会牵动 U-3 与声明锁）。

## 七、项 12 账本夹具总览与 FM-41 背驰读数接口需求

### 1. 账本类型核实

经核对 `Chan/Defs/Signal/Phase.lean` 与 `Chan/Defs/Dynamics/Divergence.lean`，计划附录所指「账本」即主干 **`Chan.Defs.Signal.StageLedger`**（由 `Chan.Defs.Signal.Decomposition` 持有，并进一步作为 `Chan.Defs.Dynamics.DivFrame.stage` 被 FM-41 复用）。

### 2. 夹具覆盖的阶段形状

`Fm25Witnesses.lean` 提供了 5 组覆盖全阶段形状且全经内核验证的账本夹具：

1. **中阴无枢（`fixtureTransitionOnly`）**：2 段严格交替折线，不能成核，全切点处于 `.transition`。
2. **单枢双向震荡（`fixtureOscillationBoth`）**：单枢内部反复震荡，同时包含买侧与卖侧的在线震荡点及确认震荡点。
3. **单枢离开与回跳（`phaseReturnStage` / `strongestOldView` / `oppThirdSellD1`）**：覆盖中阴、震荡、离开完整切换，包含离开后退回震荡、向上正式/类三买与向下正式/类三卖。
4. **双枢完成趋势与二类点三档（`strongestNewView`、`sellStrongestView`、配合 `Fm82SecondBuy.turnStage`、封装为 `fixtureDivFrameTrend`）**：覆盖下跌与上涨完成趋势块、一买/一卖、二买 `.strongest` / `.intermediate` / `.weak` 全三档，以及 `DivFrame` 趋势背驰桥接。
5. **单枢盘整开放尾段背驰（`fixtureDivFrameConsol`）**：覆盖 `opened = some j` 的盘整背驰开放尾段场景，直接对接 `consolWindowPair` 与 `DivGeometry.passes`。

### 3. FM-41 复用账本夹具时的背驰读数接口需求（不写 FM-41 陈述）

查阅 `formal_math/Chan/Defs/Dynamics/{Potential,ForceSpec,StructImpulse,Divergence}.lean` 后，FM-41 若直接沿用本票的 `StageLedger` / `Decomposition` 夹具，尚需补齐或满足以下 5 类接口条件：

1. **原始价格历史绑定（`h : List P` 与 `DivFrame.observed`）**：`StageLedger` 本身只保存粗化后的 `Seg P` 与 `DirectedEndpoints`，FM-41 需绑定原始价格列表 `h`，并对每段给出 `observed` 证明（段首末价分别等于 `h[s.source.first]`、`h[s.source.last]`，且段包络 `[s.range.lo, s.range.hi]` 等于闭窗 `h[first..last]` 的极值）。
2. **段源跨度单调（`DivFrame.chronological`）**：要求相邻段的原始索引区间满足 `s_i.source.last ≤ s_{i+1}.source.first`（`fixtureDivFrameTrend` 与 `fixtureDivFrameConsol` 已提供可计算示例）。
3. **趋势背驰窗口与力度配方对接**：需具备至少两枢的完成块（`prev`、`z`）与离开段 `leave`，以使 `trendWindowOfDecomp?` 返回 `some w`，并选定具体 `ForceRecipe`（如 `amplitude`）、`ForceCompareMode`（`.strict` / `.nonstrict`）与 `MakesNewExtreme` 极值条件来实例化 `divJudge`。
4. **盘整背驰开放尾段与边界条件（`opened` 与 `boundary`）**：盘整背驰 `consolWindowPair` / `consolWindows` 需明确 `opened : Option Nat` 指向正在形成中的离开段起点并满足 `boundary` 衔接律（且注意 `#2296` Comment 13 第五节「乙3」备注：当主确认从枢起点出发时入枢窗为空，故需要带入枢段的前置结构，见 `fixtureDivFrameConsol`）。
5. **多尺度与替代力度接口（如 FM-41 需覆盖）**：除 `amplitude` 外，若 FM-41 测试面积、斜率或结构冲量（`StructImpulse`），夹具上的原始价格序列 `h` 需保证非零长度且无零跨度除零退化（当前 5 组夹具均采用严格交替有理数点列，无平段与退化窗）。

## 八、实算与核验中的观察

1. **宇宙层级约束（主干现状）**：主干 `secondStrength?`、`isSecondBuy`、`isSecondSell` 在 `Points.lean` 中因内部 `do` 块未标注宇宙变量，被 Lean 推导固定在 `Type 0`（`P : Type`），而 `firstPoint`、`thirdPoint`、`oscillationPoint` 与 `rhythmAt?` 为全宇宙（`P : Type u`）。本草案如实对齐这一签名事实，涉及二类点的定理显式写 `{P : Type}`，未触动任何受锁声明。
2. **项 4 与项 5 的结构耦合（同枢二三合一为假）**：通过小模型实算（`scripts/probe_fm25.lean`）与定义体推导确认，`secondStrength? d judge side cut = some .strongest` 必然蕴含先导末枢 `z` 满足 `z.stop < cut - 2`（因切点 `cut - 2 = d.origin` 处完成块已结束且 `StageLedger.respectsCuts` 禁止中枢跨过完成切点）。而 `Center.thirdAt side steps (cut - 2)` 要求 `cut - 2 ≤ z.stop`（且实测中离开段起始于 `z.stop`）。因此，**在同一分解的原末枢上二买最强档与 `thirdAt` 互斥**（陈述为 `strongest_not_same_center_thirdAt`）；二三合一只在同段表的**双视角分解**下发生（`strongest_dual_view_third_buy_coincide`）。
3. **项 7 完备性反例中的微妙现象**：在 8 段非背驰上涨趋势块 `[10, 14, 11, 15, 19, 17, 21, 18, 28]` 上，`origin ∈ {5, 6, 7, 8}` 时终点 8 十个信号全为假；但当 `origin ∈ {0, 1, 2, 3, 4}` 时，因末段 `[18, 28]` 的起点 `18` 恰好触及第二中枢核 `[18, 21]` 的下沿，使 `z.extendsWith` 为真，现行 `phaseAt` 仍将其判为 `.oscillation` 并报 `isOscillationSell = true`（见 `logs/probe_fm25.log` 第 20 至 22 行）。这说明在无背驰趋势上，改变观察起点会导致同一终点的信号读数从「无信号」跳变为「震荡卖点」，进一步印证完备性结构版依赖视角且不普遍成立。
4. **B-10 最小例下界与自由布尔字段纪律**：`secondStrength_some_implies_firstPoint` 给出 `10 ≤ d.steps.length` 的普遍下界，从而表明主干 `Fm82SecondBuy.v4WeakButV1Rejects`（10 段）已达到绝对最小段数，不可能存在 9 段及以下反例。同时遵循 `#2628` Comment 2 与 Comment 4 的独审口径，本票不在 `Fm25Witnesses.lean` 中填自由布尔字段去构造 `b10_v1AndV4Separated`，该旧字面载体的验收口径继续由 `#2598` 决定。
5. **全仓检索未见重复声明与遗漏反例**：经 `scripts/audit_deliverables.py` 扫描整个 `formal_math/`（含 `TrendTypeBasics.lean`、`RealEndpoints.lean`、`TowerCloseout.lean`、`Closeout2320*.lean`、`SecondPointCandidates*.lean`、`DirectionReaders*.lean`、`Fm82*.lean`），确认 `Fm25Stmts.lean` 与 `Fm25Witnesses.lean` 所有声明名全仓零重名，且全仓此前确实不存在项 9 的阶段回跳反例。

## 九、两份文件的编译核验与 SHA-256

在主干基线 `8852fec33e6a2750b45f803e6a93bb354efb75fe`（Lean `4.36.0`）上逐文件执行 `lake env lean`：

- `Fm25Stmts.lean`（324 行，15039 字节，1 个辅助定义 + 33 条一般陈述）：
  - 核验命令：`scripts/check_stmts.sh`，日志 `logs/check_stmts.log`。
  - 结果：退出码 0，零报错，仅 33 条预期的 `declaration uses 'sorry'` 警告；零禁用词（`native_decide`/`axiom`/`unsafe`/`implemented_by`/`set_option`/`#eval`）。
  - SHA-256：`68e8ea8cb7d64a3663727a159097da3ca9da312228ca4ea5579f744ff7e3ef75`
- `Fm25Witnesses.lean`（531 行，25202 字节，60 个辅助构造定义 + 16 条见证定理）：
  - 核验命令：`scripts/check_witnesses.sh`，日志 `logs/check_witnesses.log`。
  - 结果：退出码 0，零报错，零警告，零 `sorry`；零禁用词。
  - SHA-256：`c3624b9f67bcfe9072529a49a346c9873b137b1280a3ea459d41ab9b29a8816d`
