# W4 退出报告核对表

主干 `1003df70fb14f6b63fd1eb06b862ffc1f16fc607`。数据文件取自孤立分支 `pack/w4-stmts` 提交 `f8d80aeb48eec0ab4bf7ba97e035c77e5f1c056c` 的 `pack/w4-stmts/exit/`，与本机 `/home/workspace/fm/tmp-work/w4/exit/` 下同名副本逐文件 SHA-256 一致（`git --no-pager show f8d80aeb48:pack/w4-stmts/exit/<文件> | sha256sum` 对比 `sha256sum <本机文件>`，比了 `W4Graph.lean`、`graph.py`、`loadbearing-final.tsv`、`loadbearing-final.json`）。

## 一、全限定名与「文件路径:行号」

核法：对每个名字在主干上 `git --no-pager grep -nE "(theorem|def|structure|abbrev|inductive|class|lemma|opaque|instance) +<末段>"`，再读该文件的 `namespace`/`section`/`end` 确认所在命名空间等于名字前缀（脚本 `/tmp/w4exit-tools/fqn.py`）。脚本没有识别 `@[expose] public section`，`Chan.Proofs.KlineBasics` 四条与 `Chan.Proofs.RhythmBasics` 一条因此先报缺失；人工读 `KlineBasics.lean` 第 7、13、28、844 行与 `RhythmBasics.lean` 第 6、13、33、608 行，确认这五条位于 `namespace Chan.Proofs.KlineBasics` 与 `namespace Chan.Proofs.RhythmBasics` 内（第 28、33 行的 `end` 关闭的是 `public section`）。承重表 20 条另在 `w4graph-final.tsv`（Lean 环境导出）里逐条存在。

模块名（`Chan.Proofs.InterfaceLaws` 等，承重表「所在模块」列）照抄 `loadbearing-final.tsv` 第 2 列，对应文件 `formal_math/<模块路径>.lean`。

| 全限定名 | 文件:行 |
|---|---|
| `Chan.Audit.Literal.b10_v1AndV4Separated` | `formal_math/Chan/Audit/Literal/SignalsAndLevels.lean:162` |
| `Chan.Defs.Base.BaseInterface` | `formal_math/Chan/Defs/Base/Instance.lean:46` |
| `Chan.Defs.Center.thirdAt` | `formal_math/Chan/Defs/Center/Center.lean:138` |
| `Chan.Defs.Dynamics.DivAnalysis` | `formal_math/Chan/Defs/Dynamics/Divergence.lean:65` |
| `Chan.Defs.Dynamics.NestedDivChain` | `formal_math/Chan/Defs/Dynamics/Divergence.lean:466` |
| `Chan.Defs.Level.classifyTrend` | `formal_math/Chan/Defs/Level/TrendType.lean:46` |
| `Chan.Defs.Level.IsLocalCanonical` | `formal_math/Chan/Defs/Level/Canonical.lean:33` |
| `Chan.Defs.Signal.firstPoint` | `formal_math/Chan/Defs/Signal/Points.lean:73` |
| `Chan.Defs.Signal.thirdPoint` | `formal_math/Chan/Defs/Signal/Points.lean:173` |
| `Chan.Proofs.CanonicalTower.emptyTower_unique` | `formal_math/Chan/Proofs/CanonicalTowerBase.lean:566` |
| `Chan.Proofs.CanonicalTower.mem_ends` | `formal_math/Chan/Proofs/CanonicalTowerBase.lean:96` |
| `Chan.Proofs.CanonicalTower.ranked_mem` | `formal_math/Chan/Proofs/CanonicalTowerBase.lean:580` |
| `Chan.Proofs.CanonicalTower.win_fields` | `formal_math/Chan/Proofs/CanonicalTowerBase.lean:640` |
| `Chan.Proofs.DivergenceBasics.divOnline_delayedCausal` | `formal_math/Chan/Proofs/DivergenceBasics.lean:382` |
| `Chan.Proofs.DivergenceBasics.divOnline_two_way_extension` | `formal_math/Chan/Proofs/DivergenceBasics.lean:1141` |
| `Chan.Proofs.DivergenceBasics.trendEndClassify_disjoint` | `formal_math/Chan/Proofs/DivergenceBasics.lean:432` |
| `Chan.Proofs.DivergenceLimitsBoundedTerm.CarryCapBridge` | `formal_math/Chan/Proofs/DivergenceLimitsBoundedTerm.lean:276` |
| `Chan.Proofs.DivergenceLimitsExtremeRef.c2_imp_c3_of_cover_within` | `formal_math/Chan/Proofs/DivergenceLimitsExtremeRef.lean:338` |
| `Chan.Proofs.HistoryBasics.delayedCausal_of_le` | `formal_math/Chan/Proofs/HistoryBasics.lean:251` |
| `Chan.Proofs.HypothesesBasics.adversarial_extension_fixed_inertia` | `formal_math/Chan/Proofs/HypothesesBasics.lean:1161` |
| `Chan.Proofs.HypothesesBasics.core_hit_in_closed_window` | `formal_math/Chan/Proofs/HypothesesBasics.lean:767` |
| `Chan.Proofs.InterfaceLaws.dual_core` | `formal_math/Chan/Proofs/InterfaceLaws.lean:864` |
| `Chan.Proofs.InterfaceLaws.firstSeedFrom_info` | `formal_math/Chan/Proofs/InterfaceLaws.lean:143` |
| `Chan.Proofs.InterfaceLaws.window?_le_len` | `formal_math/Chan/Proofs/InterfaceLaws.lean:207` |
| `Chan.Proofs.InterfaceLaws.window?_prefix` | `formal_math/Chan/Proofs/InterfaceLaws.lean:199` |
| `Chan.Proofs.KlineBasics.klineNormalize_eq_nil_iff` | `formal_math/Chan/Proofs/KlineBasics.lean:581` |
| `Chan.Proofs.KlineBasics.klineNormalize_getLast_source` | `formal_math/Chan/Proofs/KlineBasics.lean:635` |
| `Chan.Proofs.KlineBasics.klineNormalize_snoc_of_inclusion` | `formal_math/Chan/Proofs/KlineBasics.lean:695` |
| `Chan.Proofs.KlineBasics.klineNormalize_snoc_of_not_inclusion` | `formal_math/Chan/Proofs/KlineBasics.lean:725` |
| `Chan.Proofs.LivenessBasics.not_uniform_boundedTermination_of_minThree_tower` | `formal_math/Chan/Proofs/LivenessBasics.lean:492` |
| `Chan.Proofs.PenBridge.pen_dir_ne_of_link` | `formal_math/Chan/Proofs/PenBridge.lean:134` |
| `Chan.Proofs.PenInvariantsBase.scanFractalsFrom_spec` | `formal_math/Chan/Proofs/PenInvariantsBase.lean:83` |
| `Chan.Proofs.PenInvariantsBase.scanLocalFractals_bars_getElem?` | `formal_math/Chan/Proofs/PenInvariantsBase.lean:134` |
| `Chan.Proofs.PenInvariantsDecomp.inv1_validPenDecomp` | `formal_math/Chan/Proofs/PenInvariantsDecomp.lean:121` |
| `Chan.Proofs.PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule` | `formal_math/Chan/Proofs/PenInvariantsUniqueness.lean:1011` |
| `Chan.Proofs.RhythmBasics.constructionOutcome?_eq_none_iff` | `formal_math/Chan/Proofs/RhythmBasics.lean:124` |
| `Chan.Proofs.SegLand.markFirstAbsorb_le` | `formal_math/Chan/Proofs/SegLandBase.lean:254` |
| `Chan.Proofs.SegmentBasics.fm33_segmentTrace_main_confirmed_iff_has_successor_of_pos` | `formal_math/Chan/Proofs/SegmentBasicsMain.lean:588` |
| `Chan.Proofs.TrendTypeBasics.IsClassifiedChain` | `formal_math/Chan/Proofs/TrendTypeBasics.lean:98` |
| `ChanTest.DivergenceWitnesses.wit_sameHistory_firstSell_not_divergentExit` | `formal_math/ChanTest/DivergenceWitnesses.lean:628` |
| `ChanTest.DivergenceWitnesses.wit_smallToBig_separation_and_premise` | `formal_math/ChanTest/DivergenceWitnesses.lean:860` |
| `ChanTest.HypothesesWitnesses.wit_drop_divNow_separates_divReturnsToCenterHyp` | `formal_math/ChanTest/HypothesesWitnesses.lean:373` |
| `ChanTest.HypothesesWitnesses.wit_efficientPriceMarket_violated` | `formal_math/ChanTest/HypothesesWitnesses.lean:119` |
| `ChanTest.PenBasicsWitnesses.fm32_witness_erasure_not_forced_by_validPenDecomp` | `formal_math/ChanTest/PenBasicsWitnesses.lean:530` |
| `ChanTest.SegmentBasicsMainRefutation.refute_fm33_segmentTrace_main_confirmed_iff_has_successor` | `formal_math/ChanTest/SegmentBasicsMainRefutation.lean:16` |

另核的短标识符（报告里不带命名空间、照抄对账评论）：`parsePens`、`penPivots`、`erasureFull28`、`cand5b`、`fm33RawSettledConfirmedAtRightEnd`、`fm33RawSettledConfirmedCountUpToRightEnd`、`AllExtendInitialCore`、`carryClass`、`requireEntry`、`fm32HasSixOrdered`、`DecompExistsSpec`、`StructuralCompletenessR1`、`StructuralCompletenessR2`、`StageLedger`、`StrengthJudge`、`BreakoutRetest`、`confirmedCase`、`DivFrame`、`TrendEndCase`、`segmentBase`、`Zigzag`、`LevelTower`、`Finished`、`InertiaHyp` 在主干 `formal_math/` 下 `git --no-pager grep -c -w` 均有命中；`zZone.hull` 只在 `formal_lab/`（如 `formal_lab/ChanLab/Proved/Mined2634/AdjacentCenters.lean`）命中，照任务书口径照录。

## 二、数字出处

| 报告里的数字 | 出处 |
|---|---|
| 22 张已关票、各票对账评论链接 | `/home/workspace/fm/tmp-work/w4/exit/closeouts.txt`；`gh issue view <n> --repo Newchanlun/NewChanlun --json state` 逐张为 `CLOSED`，#2730 为 `OPEN` |
| 各批票号、票键、入库 PR 与 squash 短哈希 | #2293 正文第 109 至 114 行（`gh issue view 2293 --repo Newchanlun/NewChanlun --json body -q .body`）；`gh pr view <pr> --json mergeCommit` 逐个对上（2635 `f8464b4779`、2643 `285b25acc9`、2636 `ce46b9dbd5`、2637 `dbb91e0dbb`、2646 `fc426d3098`、2655 `93e86d5585`、2682 `df15b54b2f`、2703 `8852fec33e`、2726 `2663371682`、2734 `be33c71054`） |
| 审计线 PR 的括注（B-1 至 B-14、B-15 至 B-46、台账登记）、批 1 的括注（四票证明、补充陈述） | #2293 正文第 109 行 |
| #2730：入库 PR #2745 | https://github.com/Newchanlun/NewChanlun/issues/2730#issuecomment-7571911809 |
| #2730：squash `1003df70fb` | `gh pr view 2745 --repo Newchanlun/NewChanlun --json mergeCommit`（`1003df70fb14f6b63fd1eb06b862ffc1f16fc607`，即本报告的主干）；票上评论没有写 squash 提交 |
| #2730：27 条、第一轮、三条惯性界、第二级与第三级没有可跑的陈述、22 条见证 | https://github.com/Newchanlun/NewChanlun/issues/2730#issuecomment-7570891529 |
| 波次表 W4 行、W5 行 | `/home/workspace/fm/FM-MASTER-PLAN-v2.md` 第 836、837 行（5.1 波次表） |
| #2633、#2634 不计入 W4 退出条件 | #2293 正文第 107 行 |
| 计划附录批次表第 8 批 | `/home/workspace/fm/w2-2296-plan-appendix.md` 第 27 行 |
| 76 个模块 | `W4Graph.lean` 的 `import Chan.Proofs.*` 行数；`cut -f2 w4graph-final.tsv \| sort -u \| wc -l` 得 76 |
| 1699 条公开定理、99 条 | `python3 -c` 读 `loadbearing-final.json`：长度 1699，`users_other_modules >= 5` 的 99 条；`loadbearing-final.tsv` 99 个数据行 |
| 承重表 20 行的四列 | `loadbearing-final.tsv` 第 2 至 21 行第 1、2、4、5 列，逐字照抄 |
| 第 19 至 25 条被引数同为 13 | `awk -F'\t' 'NR>1 && $4==13' loadbearing-final.tsv` 得 7 行，`$4>=13` 得 25 行 |
| 方法描述 | `W4Graph.lean`（取 `thmInfo` 与 `defnInfo` 的 `value.getUsedConstants`，只留名字以 `Chan.Proofs.` 或 `_private.Chan.Proofs.` 开头的常量）；`graph.py`（`AUX` 正则排除辅助常量；`reach` 只经非公开定理与 `_private` 常量中转，公开定义不中转；按模块不同计「其他模块」） |
| 8 段折线 `[0, 10, 6, 9, 7, 20, 16, 19, 17]`、`carryClass … 0 8 = some 1`、`(5, 0)`、7 段 | #2667 对账评论留给后续第 3 条 |
| 28 根点价列 `erasureFull28` | #2670 对账评论留给后续第 1 条；`fm32HasSixOrdered P` 出自同评论第 7a 项 |
| `z.start + 3 ≤ k`、`z1.stop = z2.start`、`prev.stop < z.start` | #2708 对账评论留给后续第 1 条 |
| `[4015, 4122]` | #2667 对账评论留给后续第 1 条 |
| `t ≤ 160`、`68.84a` | https://github.com/Newchanlun/NewChanlun/issues/2730#issuecomment-7566832518 |
| 35 个顶层声明 | https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7501665518 |
| 七个已否证组、五组、九例中的八例、第 54 课 | https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7508908486 |
| #2598 清单七项 | `gh issue view 2598 --repo Newchanlun/NewChanlun --json body` |
| 第四节第 4 条 | https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7488999637 第四节表第 4 行 |
| 开放障碍清单 35 条（甲 9、乙 16、丙 4、丁 4、戊 2） | 对 REPORT.md 第三节表格数据行计数（`awk`） |
| #2732 标题、PR #2752 为 draft | `gh issue view 2732 --json title,state`（`OPEN`）；`gh pr view 2752 --json state,isDraft`（`OPEN`，`isDraft=true`） |

## 三、拿不准

1. **#2730 的 squash 提交。** 任务书让 #2730 一行照票上已有评论写入库 PR 与阶梯读数；票上评论只写了 PR #2745，没写 squash 提交。报告里写的 `1003df70fb` 来自 `gh pr view 2745`，与本报告所用主干相同。若只许用票上评论，删去这个括注。
2. **「#2296 计划附录批次表」的出处。** 在 #2296 正文与 18 条评论里没有检索到批次表（检索 `FM-60b`）；报告里的第 8 批照本机 `/home/workspace/fm/w2-2296-plan-appendix.md` 第 27 行写。若计划附录另有发布版本，请主控核对第 8 批的写法一致。波次表同理取自本机 `/home/workspace/fm/FM-MASTER-PLAN-v2.md`（#2293 正文第 40 行称之为终版 v2），没有核对 v3 草案。
3. **退出条件是否已满足。** 报告只写「22 张已关；#2730 入库 PR 已合入，票未关，对账评论待发」，没有写 W4 已退出。#2730 关票后才满足波次表 W4 行的条件。
4. **承重表截断处有并列。** 第 19 至 25 条被引数都是 13，前 20 条按 `graph.py` 的排序键（其他模块被引数、引用方模块数、全部被引数、名字，均降序）截取，第 21 至 25 条（`Chan.Proofs.RhythmBasics.inConstruction_iff`、`rhythmAt?_eq_top_iff`、`rhythmAt?_eq_bottom_iff`、`rhythmAt?_origin_top_iff`、`rhythmAt?_origin_bottom_iff`）未列入。
5. **方法描述里「公开定义不作中转」。** 这是我读 `graph.py` 得出的：`reach` 只经过非公开定理和名字以 `_private` 开头的常量中转，`Chan.Proofs` 命名空间里的公开定义不中转，经它们的引用不计。任务书给的方法句里没有这一条，我按代码补上。另外 `W4Graph.lean` 按名字前缀而不是按所在模块筛常量，计数口径里的「模块」取自 `env.getModuleIdxFor?`。
6. **`BaseInterface`「全仓除 `Instance.lean` 外没有引用」。** #2709 对账评论有这句，但主干 `1003df70fb` 上 `formal_math/Chan/Proofs/BaseInstanceBasics.lean` 与 `formal_math/ChanTest/BaseInstanceWitnesses.lean` 都出现 `BaseInterface`（大概是 #2709 自己入库的），这句在报告主干上不再字面成立，所以报告里删去，只保留「没有接口律字段」与 #2293 正文批 5 行的「只在类型层成立」。
7. **#2730 复核记的去惯性反例说明不准。** 复核合稿评论说 `wit_inertia_bounds_fail_without_inertia` 文档串两处说明不准、交文字预审照实改。主干 `formal_math/ChanTest/HypothesesWitnesses.lean` 第 898 至 903 行的文档串已写明 `i = 7` 处第二处违例与空区间失效，我据此没有把它列为开放项；第一级读数评论提到的「零 `sorry`」过程叙述，在主干两个文件里 `git grep` 已检索不到。
8. **#2649 第 10b 项。** 对账评论写「转交 FM-22、FM-23」；#2667 第 8 项与 #2668 第 7a、7b 项已入库三个规则族的移位定理。报告只写转交，未判断是否已全部承接。
9. **甲组标题「均未裁是否改受锁声明」。** #2668 第 6 项、#2669 规格观察写的是「须走声明评审」「等声明评审再定」，#2696 一行写的是「没有写成陈述」而不是声明问题；放在甲组是按主题归类，标题措辞若嫌宽可改为「受锁定义或现行实现上的现象」。
10. **#2623 一条。** #2625 那条出自第 6 项（部分完成）的未承担部分，照收；#2623 那条只在「未决与转出」里记载带来源字段的更强写法未纳入冻结，类别不是部分完成或未决。我按收全的方向列入乙组；若嫌琐碎可删。
11. **篇幅。** REPORT.md 约 2.3 万字节，开放障碍清单 35 行，可能超过三屏。若要压缩，乙组 #2696、#2667、#2669、#2709 四行与 #2718 第 10、11 项一行可并入「其余留给后续」一句加链接。
12. **W5 第 3 条的范围。** 任务书写「FM-25（#2708）的未决项」，我列了乙组第 6、8b、7、11 项与甲组两处现象，没有列第 10a、12 项（它们是夹具与见证的补充，不是定理未决）。若要全收，补上这两项。
