## 结论对账（FM-40b，#2625）

### 待证清单

1. **定理：端点差的望远镜式。** `Chan.Proofs.StructImpulseBasics.impulseIn_endpointDiff`、`Chan.Proofs.StructImpulseBasics.impulsePre_endpointDiff`、`Chan.Proofs.StructImpulseBasics.impulseZero_endpointDiff` 分别把端点差写为同一比较方向上的末段速度减去本窗首速、相邻前驱段速度或给定起速。带前驱的式子要求前驱和本窗首段相接；给定起速不必为零。

2. **定理，附反例：左闭切窗可加。** `Chan.Proofs.StructImpulseBasics.impulseIn_concat`、`Chan.Proofs.StructImpulseBasics.impulsePre_concat`、`Chan.Proofs.StructImpulseBasics.impulseZero_concat` 对 `Chan.Proofs.StructImpulseBasics.IsConcat` 所述的合法拼窗成立，涵盖端点差和正变差。前窗沿用整窗的起算口径，后窗以实际的前窗末段作前驱；原本带前驱的情形还要求该前驱与整窗及前窗首段相接。两片各自按窗内或各自从零重置不满足该可加式，具体反例见下。

3. **定理，附分离见证：端点三难。** `Chan.Proofs.StructImpulseBasics.EndpointReading` 是由来速和合法窗到有理数的读数。`Chan.Proofs.StructImpulseBasics.WindowLocal` 不许读数随来速变，`Chan.Proofs.StructImpulseBasics.CutAdditive` 按前窗末速传递来速，`Chan.Proofs.StructImpulseBasics.SingleZero` 则区分两种并列口径：none 检查单段窗的所有来速，some s 仅检查来速等于 s 对该单段指定的值，两种没有选定其一。`Chan.Proofs.StructImpulseBasics.endpoint_trilemma` 对任意该参数，三条同时满足则读数在所有来速和窗上恒零，即不存在三条同时满足的非零读数。`Chan.Proofs.StructImpulseBasics.cutAdditive_all_singles_zero` 在 none 口径下仅靠可加与单段取零就有同一结论；不能给出可加、单段取零、非局部的见证，因为前两条已推出恒零。`Chan.Proofs.StructImpulseBasics.single_scopes_agree_on_local` 给出局部性成立时两种单段取零口径等价。
   
   在 some s 口径下，`Chan.Proofs.StructImpulseBasics.inside_profile` 给出局部且单段取零但不可加，`Chan.Proofs.StructImpulseBasics.sumSingles_profile` 给出局部且可加但不满足单段取零，`Chan.Proofs.StructImpulseBasics.compensated_profile` 对任意 s 给出可加且该口径单段取零但非局部。此外 `Chan.Proofs.StructImpulseBasics.incoming_profile` 给出按来速读时可加、以该段自己的投影首速检查时取零，但非局部且不满足检查所有来速的口径；`Chan.Proofs.StructImpulseBasics.fixed_rest_profile` 给出每窗从零重置时局部、不可加且任一口径的单段取零均不成立。

4. **部分完成：固定组合型的端价线性。** `Chan.Proofs.StructImpulseBasics.impulseIn_endpointDiff_linear`、`Chan.Proofs.StructImpulseBasics.impulsePre_endpointDiff_linear`、`Chan.Proofs.StructImpulseBasics.impulseZero_endpointDiff_linear` 都要求 `Chan.Proofs.StructImpulseBasics.WindowPriceMix`：段数相同，逐段固定方向与来源跨度、端价按系数组合；带前驱时前驱另满足 `Chan.Proofs.StructImpulseBasics.LegPriceMix` 且各自相接，指定起速时起速也须同系数组合。`Chan.Proofs.StructImpulseBasics.impulseZero_posVar_linear_on_common_branch` 则要求系数非负、起速同系数组合，且两基窗对应速度增量逐项同为非负或同为非正，含来速到首速的增量。未承担只固定组合型即有无条件正变差线性；入库有跨增量符号界的反例。

5. **定理，附反例：从静止起算的正变差与峰速。** `Chan.Proofs.StructImpulseBasics.fromRest_peak_le_positiveVariation` 给出每段沿比较方向的速度都不超过正变差。`Chan.Proofs.StructImpulseBasics.fromRest_positiveVariation_of_unimodal` 要求速度列可分两片，零基速到第一片末端非降，从第一片末端接第二片非升，给出正变差等于第一片末速，第一片为空时用零。`Chan.Proofs.StructImpulseBasics.fromRest_positiveVariation_eq_peak_of_unimodal` 另要求窗内有一段实现非负最大速度，才等于这个实际段峰。裸段速单峰而未从零起检查，不足以推出取等。

6. **部分完成：四组分离判例及跨组合型。** A、B、C、G 分别见 `ChanTest.StructImpulseWitnesses.caseA_predecessor_reverses_comparison`、`ChanTest.StructImpulseWitnesses.caseB_slow_acceleration_reverses_comparison`、`ChanTest.StructImpulseWitnesses.caseC_single_leg_masks_speed`、`ChanTest.StructImpulseWitnesses.caseG_last_leg_slows_but_red_area_rises`；B、C 的同一价格列前驱、红柱对照另见 `ChanTest.StructImpulseWitnesses.caseB_original_comparators`、`ChanTest.StructImpulseWitnesses.caseC_original_comparators`。`ChanTest.StructImpulseWitnesses.readings_jump_across_merge`、`ChanTest.StructImpulseWitnesses.dip_formula_closed`、`ChanTest.StructImpulseWitnesses.uniform_gap_closed` 给的是有限个具体回吐量与合并窗的读数或差距。未承担一般跨组合型不连续或回吐趋零的极限，带参数的两个全称式未入库，见 PR #2635 正文及其 [第一轮原评](https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7505009624)。

### 判例与反例

本票新增公开判例共 23 条（`formal_math/ChanTest/StructImpulseWitnesses.lean`：23 条）。

* `ChanTest.StructImpulseWitnesses.six_readings_on_wBC`：在该两段窗及指定前驱、零基速上，窗内、前驱与零速三口径的端点差与正变差依次为 [3,3,−3,3,2,3]。`ChanTest.StructImpulseWitnesses.impulsePre_depends_on_predecessor`：换成另一相邻前驱，端点差从负 3 改为负 7。`ChanTest.StructImpulseWitnesses.fromRest_two_readings_differ`：三段窗的从静止起算结果为末速 2、正变差 8，单段对照为末速与正变差均为 5。
* `ChanTest.StructImpulseWitnesses.impulseIn_not_additive`、`ChanTest.StructImpulseWitnesses.impulseZero_not_additive`：在指定三段窗及其切分上，两个子窗各自取窗内端点差，或各自从零起算取端点差，所得和均不等于相应整窗读数。`ChanTest.StructImpulseWitnesses.inside_cut_fails_both`、`ChanTest.StructImpulseWitnesses.fixed_rest_fails_both`：给定两段窗里，窗内与每窗零重置在端点差和正变差两种读法下各有切分反例。
* `ChanTest.StructImpulseWitnesses.summed_singles_separate`：该两段窗逐段读数之和保留可加，但样本的单段 C 读 2。`ChanTest.StructImpulseWitnesses.incoming_separates_scopes`：同一单段 C、两个实际前驱读到不同值，以自身速度起算则为零。`ChanTest.StructImpulseWitnesses.compensated_zero_separates`：单段检查选零速时，该单段在来速 0、负 1 下分别读 0、1，样本切分等式是 −4=−5+1；一般归属以上述证明声明为准。
* `ChanTest.StructImpulseWitnesses.fixed_shape_positive_variation_not_additive`：相同单段方向与跨度，端价和起速分别相加，两个读数为 0、1，合成读数为 0。`ChanTest.StructImpulseWitnesses.common_branch_nontrivial`：所列同号分片内两窗读数 2、3，合成窗读 5。
* `ChanTest.StructImpulseWitnesses.negative_single_peak_not_equal_positive_variation`：唯一实际速度为负 1，正变差为零。`ChanTest.StructImpulseWitnesses.raw_unimodal_positive_peak_is_insufficient`：裸速度 [−1,2] 非降，峰为 2，从静止起算的正变差却为 3。
* A 的 `ChanTest.StructImpulseWitnesses.caseA_predecessor_reverses_comparison`：具体两窗中，后窗的窗内端点差较小，带前驱端点差却较大。B 的 `ChanTest.StructImpulseWitnesses.caseB_slow_acceleration_reverses_comparison` 与 C 的 `ChanTest.StructImpulseWitnesses.caseC_single_leg_masks_speed`：具体后窗窗内端点差较大，从静止起算的端点差较小；C 前窗是单段，窗内端点差为零。B、C 的 `ChanTest.StructImpulseWitnesses.caseB_original_comparators`、`ChanTest.StructImpulseWitnesses.caseC_original_comparators` 改用各自同一价格列计算，各例后窗的窗内端点差较大，但带前驱端点差、均速、红柱正和较小；后窗红柱正和仍为正。G 的 `ChanTest.StructImpulseWitnesses.caseG_last_leg_slows_but_red_area_rises` 在一条逐格价格路径上给出后窗窗内端点差较小，但位移、均速和标准 MACD 红柱正和较大。
* `ChanTest.StructImpulseWitnesses.readings_jump_across_merge`：回吐量 1/10、1/1000 两个三段窗的末速和正变差分别为 (11/10,31/5)、(1001/1000,3001/500)，合并后单段为 (2,2)。`ChanTest.StructImpulseWitnesses.dip_formula_closed` 另核 1/100 和 2 的实例。`ChanTest.StructImpulseWitnesses.uniform_gap_closed` 只在 1/10 三段窗与该单段对照上给出末速差 9/10、正变差差至少 4。

### 未决与转出

* 默认力度实例不在本票，按票面留给 FM-42；票面未给对应 issue 编号。若需修改 formalization.yaml 或 HISTORY.md，按票面交同批 decl 收尾。
* 跨组合型的极限未由入库定理承担，PR #2635 只记录两个带参数定理未入库，没有指定转出票。

### 入库与核验记录

#### [PR #2635](https://github.com/Newchanlun/NewChanlun/pull/2635)

Squash 提交：`f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d`。独审各轮原评及结论首段：

* https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7505009624
  > **结论：BLOCK。** 阻断第 4、5 项，即源码说明与 PR 正文。265 条定理与冻结类型一致，未发现需要改定理或重写证明的阻断。
* https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7505800463
  > **结论：BLOCK。** 第二轮仅阻断第 5、6 项，共三句 PR 正文。第一轮要求的十一处源码和七处正文均已替换。新头七步闸门全绿，不需要改 Lean 文件。
* https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7505982674
  > **结论：PASS+NOTES。第二轮的三句阻断均已按原建议订正，六项核验没有阻断。** 第 4 项的声明结论已独立复现；主控在本机实际执行了哪些命令，和本轮复现的结果分开记录。
* https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7506877486
  > **结论：BLOCK。仅第 4 项有一处正文阻断。** 追平未改变本 PR 的八个文件；新头七步全绿，两组模块没有重名或交叉导入。需要改的是第 118 行对本轮核验范围的说明，不需要改 Lean 文件。
* https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7506975931
  > **第五轮结论：PASS。** 第四轮指出的唯一阻断已消除。第 118 行采用了第四轮原评给出的替换文字，正文其余部分逐字节未变。

最终独审绑定，照录末轮原评：

```text
head_sha     12a914d75c67193517c708c9422aee786c8379d6
base_sha     ce46b9dbd552095e368e2dd0253bb966b048b5d2
base_branch  main
patch-id     1b4ebbaa8eeb5c9d70eaab7a8422e3dfa186cb11
```

机械重绑定原评：https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7507508432。照录头、基线和补丁标识：

| 项 | 值 |
|---|---|
| `verified_head` → `new_head` | `12a914d75c67193517c708c9422aee786c8379d6` → `185d85fe01f41d4213bb3652d56b32d09840b69e` |
| `verified_base` → `new_base` | `ce46b9dbd552095e368e2dd0253bb966b048b5d2` → `7506cfb45214bad9f934ad536ef555303d2ba845` |
| `base_branch` | `main` |
| `patch_id` | `1b4ebbaa8eeb5c9d70eaab7a8422e3dfa186cb11` |

[PR #2643](https://github.com/Newchanlun/NewChanlun/pull/2643) 的补充陈述不含本票文件，本票不计该 PR 的入库或证明读数。其 squash 提交 `285b25acc9be0e057989f286ebf264c93dfa3ba5` 是本稿源码复核基线。

### 证明阶梯读数

第一批按冻结陈述计条，同一级重试不重复计。第一级 Mac 请求模型 `gemini-4-neon`，`thought_level` 为 `high`，提供方回报实际运行 `gemini-4-neon-high`。尝试 60 条，证出 60 条，其中第一轮 52 条，第二轮才证出 8 条。第二级与第三级各尝试 0 条、通过 0 条；没有不可证报告。来源：[PR #2635 正文](https://github.com/Newchanlun/NewChanlun/pull/2635)「证明的作者与阶梯读数」。本票的 23 条判例证明随冻结件入库，不计入阶梯。

### 数字一览

源码基线：`285b25acc9be0e057989f286ebf264c93dfa3ba5`。逐文件按行首 `^theorem[[:space:]]` 计，只有公开定理或判例，不计私有引理、辅助定义及引用的旧定理。

| 入库路径 | 公开 theorem 数 |
|---|---:|
| `formal_math/Chan/Proofs/StructImpulseBasics.lean` | 60 |
| `formal_math/ChanTest/StructImpulseWitnesses.lean` | 23 |

### 待主控定

* 第 4 项建议记「部分完成」：端点差按固定结构线性，正变差另限对应增量同号的分片，且系数非负。
* 第 6 项建议记「部分完成」：A、B、C、G 已有内核判例，跨组合型仅给闭例与对照。票面写「不连续」，发布前决定是否把没有入库的全称极限另列后续；若保留本票读数，不把配套脚本机检算成主干定理。
* 票面仅写默认实例留 FM-42，发布时不补未核实的 issue 编号。

### 自查表

以下是本稿逐个读源码确认的声明。行号从 1 起，指声明首行。

| 全限定名 | 文件与行号 |
|---|---|
| `Chan.Proofs.StructImpulseBasics.impulseIn_endpointDiff` | `formal_math/Chan/Proofs/StructImpulseBasics.lean`:360 |
| `Chan.Proofs.StructImpulseBasics.impulsePre_endpointDiff` | `formal_math/Chan/Proofs/StructImpulseBasics.lean`:366 |
| `Chan.Proofs.StructImpulseBasics.impulseZero_endpointDiff` | `formal_math/Chan/Proofs/StructImpulseBasics.lean`:374 |
| `Chan.Proofs.StructImpulseBasics.impulseIn_concat` | `formal_math/Chan/Proofs/StructImpulseBasics.lean`:442 |
| `Chan.Proofs.StructImpulseBasics.impulsePre_concat` | `formal_math/Chan/Proofs/StructImpulseBasics.lean`:463 |
| `Chan.Proofs.StructImpulseBasics.impulseZero_concat` | `formal_math/Chan/Proofs/StructImpulseBasics.lean`:451 |
| `Chan.Proofs.StructImpulseBasics.IsConcat` | `formal_math/Chan/Proofs/StructImpulseBasics.lean`:24 |
| `Chan.Proofs.StructImpulseBasics.EndpointReading` | `formal_math/Chan/Proofs/StructImpulseBasics.lean`:27 |
| `Chan.Proofs.StructImpulseBasics.WindowLocal` | `formal_math/Chan/Proofs/StructImpulseBasics.lean`:29 |
| `Chan.Proofs.StructImpulseBasics.CutAdditive` | `formal_math/Chan/Proofs/StructImpulseBasics.lean`:32 |
| `Chan.Proofs.StructImpulseBasics.SingleZero` | `formal_math/Chan/Proofs/StructImpulseBasics.lean`:37 |
| `Chan.Proofs.StructImpulseBasics.endpoint_trilemma` | `formal_math/Chan/Proofs/StructImpulseBasics.lean`:549 |
| `Chan.Proofs.StructImpulseBasics.cutAdditive_all_singles_zero` | `formal_math/Chan/Proofs/StructImpulseBasics.lean`:532 |
| `Chan.Proofs.StructImpulseBasics.single_scopes_agree_on_local` | `formal_math/Chan/Proofs/StructImpulseBasics.lean`:540 |
| `Chan.Proofs.StructImpulseBasics.inside_profile` | `formal_math/Chan/Proofs/StructImpulseBasics.lean`:590 |
| `Chan.Proofs.StructImpulseBasics.sumSingles_profile` | `formal_math/Chan/Proofs/StructImpulseBasics.lean`:611 |
| `Chan.Proofs.StructImpulseBasics.compensated_profile` | `formal_math/Chan/Proofs/StructImpulseBasics.lean`:690 |
| `Chan.Proofs.StructImpulseBasics.incoming_profile` | `formal_math/Chan/Proofs/StructImpulseBasics.lean`:628 |
| `Chan.Proofs.StructImpulseBasics.fixed_rest_profile` | `formal_math/Chan/Proofs/StructImpulseBasics.lean`:660 |
| `Chan.Proofs.StructImpulseBasics.impulseIn_endpointDiff_linear` | `formal_math/Chan/Proofs/StructImpulseBasics.lean`:899 |
| `Chan.Proofs.StructImpulseBasics.impulsePre_endpointDiff_linear` | `formal_math/Chan/Proofs/StructImpulseBasics.lean`:920 |
| `Chan.Proofs.StructImpulseBasics.impulseZero_endpointDiff_linear` | `formal_math/Chan/Proofs/StructImpulseBasics.lean`:889 |
| `Chan.Proofs.StructImpulseBasics.WindowPriceMix` | `formal_math/Chan/Proofs/StructImpulseBasics.lean`:57 |
| `Chan.Proofs.StructImpulseBasics.LegPriceMix` | `formal_math/Chan/Proofs/StructImpulseBasics.lean`:50 |
| `Chan.Proofs.StructImpulseBasics.impulseZero_posVar_linear_on_common_branch` | `formal_math/Chan/Proofs/StructImpulseBasics.lean`:933 |
| `Chan.Proofs.StructImpulseBasics.fromRest_peak_le_positiveVariation` | `formal_math/Chan/Proofs/StructImpulseBasics.lean`:767 |
| `Chan.Proofs.StructImpulseBasics.fromRest_positiveVariation_of_unimodal` | `formal_math/Chan/Proofs/StructImpulseBasics.lean`:775 |
| `Chan.Proofs.StructImpulseBasics.fromRest_positiveVariation_eq_peak_of_unimodal` | `formal_math/Chan/Proofs/StructImpulseBasics.lean`:784 |
| `ChanTest.StructImpulseWitnesses.caseA_predecessor_reverses_comparison` | `formal_math/ChanTest/StructImpulseWitnesses.lean`:100 |
| `ChanTest.StructImpulseWitnesses.caseB_slow_acceleration_reverses_comparison` | `formal_math/ChanTest/StructImpulseWitnesses.lean`:113 |
| `ChanTest.StructImpulseWitnesses.caseC_single_leg_masks_speed` | `formal_math/ChanTest/StructImpulseWitnesses.lean`:124 |
| `ChanTest.StructImpulseWitnesses.caseG_last_leg_slows_but_red_area_rises` | `formal_math/ChanTest/StructImpulseWitnesses.lean`:134 |
| `ChanTest.StructImpulseWitnesses.caseB_original_comparators` | `formal_math/ChanTest/StructImpulseWitnesses.lean`:267 |
| `ChanTest.StructImpulseWitnesses.caseC_original_comparators` | `formal_math/ChanTest/StructImpulseWitnesses.lean`:272 |
| `ChanTest.StructImpulseWitnesses.readings_jump_across_merge` | `formal_math/ChanTest/StructImpulseWitnesses.lean`:89 |
| `ChanTest.StructImpulseWitnesses.dip_formula_closed` | `formal_math/ChanTest/StructImpulseWitnesses.lean`:225 |
| `ChanTest.StructImpulseWitnesses.uniform_gap_closed` | `formal_math/ChanTest/StructImpulseWitnesses.lean`:229 |
| `ChanTest.StructImpulseWitnesses.six_readings_on_wBC` | `formal_math/ChanTest/StructImpulseWitnesses.lean`:43 |
| `ChanTest.StructImpulseWitnesses.impulsePre_depends_on_predecessor` | `formal_math/ChanTest/StructImpulseWitnesses.lean`:62 |
| `ChanTest.StructImpulseWitnesses.fromRest_two_readings_differ` | `formal_math/ChanTest/StructImpulseWitnesses.lean`:68 |
| `ChanTest.StructImpulseWitnesses.impulseIn_not_additive` | `formal_math/ChanTest/StructImpulseWitnesses.lean`:52 |
| `ChanTest.StructImpulseWitnesses.impulseZero_not_additive` | `formal_math/ChanTest/StructImpulseWitnesses.lean`:56 |
| `ChanTest.StructImpulseWitnesses.inside_cut_fails_both` | `formal_math/ChanTest/StructImpulseWitnesses.lean`:168 |
| `ChanTest.StructImpulseWitnesses.fixed_rest_fails_both` | `formal_math/ChanTest/StructImpulseWitnesses.lean`:189 |
| `ChanTest.StructImpulseWitnesses.summed_singles_separate` | `formal_math/ChanTest/StructImpulseWitnesses.lean`:174 |
| `ChanTest.StructImpulseWitnesses.incoming_separates_scopes` | `formal_math/ChanTest/StructImpulseWitnesses.lean`:180 |
| `ChanTest.StructImpulseWitnesses.compensated_zero_separates` | `formal_math/ChanTest/StructImpulseWitnesses.lean`:196 |
| `ChanTest.StructImpulseWitnesses.fixed_shape_positive_variation_not_additive` | `formal_math/ChanTest/StructImpulseWitnesses.lean`:151 |
| `ChanTest.StructImpulseWitnesses.common_branch_nontrivial` | `formal_math/ChanTest/StructImpulseWitnesses.lean`:206 |
| `ChanTest.StructImpulseWitnesses.negative_single_peak_not_equal_positive_variation` | `formal_math/ChanTest/StructImpulseWitnesses.lean`:158 |
| `ChanTest.StructImpulseWitnesses.raw_unimodal_positive_peak_is_insufficient` | `formal_math/ChanTest/StructImpulseWitnesses.lean`:202 |

数字出处：

* 票号、题目编号及待证清单顺序见[本票票面](https://github.com/Newchanlun/NewChanlun/issues/2625)；两张 PR 的 squash 提交取 PR 记录；独审轮次、结论、绑定及重绑定取上列原评。
* 各公开定理与判例文件的数字，以及本稿判例总数，取本工位 `orb python3 "$PWD/inventory.py" counts` 输出 `counts.log`；总数为对应判例文件的计数和。自查表行号由同脚本 `index` 模式读取指定检出的源码生成。
* 各轮证出数与升档读数出处见「证明阶梯读数」所链评论与 PR 正文。未升档的尝试及通过数均按 0 记。
* 拆窗与端点三难的来速条件逐项取自自查表所列定义与定理，并对照 https://github.com/Newchanlun/NewChanlun/issues/2625#issuecomment-7502753447 及 PR #2635 正文。固定组合型、同号及单峰的条件来自相应定理签名；A、B、C、G 与其他闭判例的量、下标和数值来自自查表的对应声明及该文件的样本定义。两个带参数定理未入库见 PR #2635 正文及 [第一轮原评](https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7505009624)。
* 有理数样本的独立算术复算见本工位 arithmetic.log，由 check-numbers.py 生成。
