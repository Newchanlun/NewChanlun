## 结论对账（FM-40a，#2624）

### 待证清单

1. **定理：EMA 残差。** `Chan.Proofs.ProxyKernel.ema_residual_succ` 对任意合法 EMA 参数和自然数 t，在 t+1 给出残差乘 α 等于均线增量乘 (1−α)；`Chan.Proofs.ProxyKernel.ema_residual_succ_period` 对正整数周期展开为残差等于 `Chan.Proofs.ProxyKernel.lag` 给出的 (N−1)/2 乘均线增量，播种任取。时刻 0 分开处理：`Chan.Proofs.ProxyKernel.ema_residual_zero_firstValue` 在首值播种下给出零残差，`Chan.Proofs.ProxyKernel.ema_residual_zero_priorState` 在前态播种下用播种前态作为增量的起点。本项未把时刻 0 的同一增量式推广到任意直接指定时刻零状态的播种，那里未走递推更新。

2. **定理：四种柱和与四种变差。** `Chan.Proofs.ProxyKernel.macdSeq_hist_succ` 将 t+1 的倍柱写成信号周期减 1 乘 DEA 相邻增量。`Chan.Proofs.ProxyKernel.macd_posSum_eq`、`Chan.Proofs.ProxyKernel.macd_negSum_eq`、`Chan.Proofs.ProxyKernel.macd_absSum_eq`、`Chan.Proofs.ProxyKernel.macd_signedSum_eq` 分别将闭柱窗 [s+1,e] 的红柱正和、绿柱负部取正的和、绝对值和与带号和，写为同一系数乘 DEA 点窗 [s,e] 的正变差、负变差、全变差与端点差。签名不限制三线播种，也不要求信号周期大于 1；柱窗不含时刻 0。`Chan.Proofs.ProxyKernel.macdSeq_hist_zero_firstValue` 只在信号线首值播种时补出时刻 0 的倍柱为零。

3. **定理：零轴回拉界。** 对 `Chan.Proxy.ZeroAxisBoundData` 所述的窗口（最近 n 根至少 9 根，均落在指定闭价带内）及共享播种，`Chan.Proofs.ProxyKernel.abs_dif_le_bound` 在 `Chan.Proxy.ZeroAxisBoundData.SeedWithinDelta` 下给出标准快慢线 DIF 的绝对值界。外给带距非负，须覆盖所有旧价；首值播种无附加状态，前态播种须覆盖前态，直接指定时刻零的播种须覆盖该值且旧价根数为正。`Chan.Proofs.ProxyKernel.difWithinSeedBound_iff` 把带播种的界条件等价为上述带距条件；`Chan.Proofs.ProxyKernel.difWithinBound_holds` 是合法数据上、首值播种及自动计算带距的特例。未承担快慢线独立播种下套用同一尾核系数。

4. **定理：引用原主干的两条均线面积引理。** `Chan.Proofs.DivergenceCloseout.maAvgForce_eq_abs_signed_of_sameSide` 在有序闭窗 s≤e 上、两条均线之差在该窗保持同侧时，无向力度等于带号力度的绝对值；`Chan.Proofs.DivergenceCloseout.maSignedArea_eq_endpointDiff` 对同一价格的两条 EMA，在 1≤s≤e 时把带号面积写成两线按各自残差系数加权作差后的端点差，端点为 e 和 s−1。不另证；倒窗不能套用后一式，见 `ChanTest.Closeout2322Regressions.reversed_interval_endpoint_counterexample`。

5. **定理：卡片另列命题。** 极大同色柱组、二阶差分核与标准核和、首值播种的匀速暂态分别由下列补充陈述承担；均线面积恒等式引用第 4 项。第一批的 `Chan.Proofs.ProxyKernel.macd_dif_linear_steady` 是快慢线取指定前态时的匀速 DIF 定态式，`Chan.Proofs.ProxyKernel.macd_standard_gain` 给出标准参数的标量增益，它们不替代补充陈述的暂态式与核的级数求和。

6. **内核反例：读数分离。** `ChanTest.ProxyKernelWitnesses.red_sum_vs_signed_sum_opposite` 对两条给定柱列见证红柱正和和带号和比较反向；`ChanTest.ProxyKernelWitnesses.price_red_sum_vs_signed_sum_opposite` 把分离落实在通过 MACD 计算的两条价格路径上。`Chan.Proofs.ProxyKernel.fine_paths_agree_on_coarse_samples`、`Chan.Proofs.ProxyKernel.fine_ema_separates` 针对两条指定细价路径：奇数时刻采样相同，但使用同一 α<1 的 EMA 时，细读数在时刻 3 不同。`ChanTest.ProxyKernelWitnesses.fine_macd_hist_separates` 给出这两条路径的小参数 MACD 倍柱对照。未承担任意调参、任意指标或整张粗周期图的结论，063:24 一类说法的登记仍归票面所述审计线 B 组。

### 补充陈述

* **定理：平柱切组。** `Chan.Proofs.ProxyKernel.maximalMacdColorRun_iff_strictDeaLeg` 在 1 < p.signal 下，将 [s+1,e] 的极大同色倍柱组与 [s,e] 的同向严格单调 DEA 腿对应。
* **定理：平柱不切组。** `Chan.Proofs.ProxyKernel.maximalMacdColorRun_iff_weakDeaLeg` 同样要求 1 < p.signal，允许平柱接入，但组内至少有一根严格同色柱；DEA 按方向换号后非递减，末值严格大于首值。两条并列，没有选定其一。两式按 `Chan.Proofs.ProxyKernel.IsMaximalMacdColorRun`、`Chan.Proofs.ProxyKernel.IsMaximalMacdDeaLeg` 定义极大性：要求 s<e，左侧检查在 s=0 时免除，右侧不免除。
* **定理：二阶差分与播种边界项。** `Chan.Proofs.ProxyKernel.macdSeq_hist_eq_secondDiffKernel_add_boundary` 对任意合法 MACD 参数及有理价格路径，把时刻 t 的倍柱写成 `Chan.Proofs.ProxyKernel.macdSecondDiffKernel` 与二阶价差的有限卷积加 `Chan.Proofs.ProxyKernel.macdSeedBoundary`。时刻 0、1 的卷积和为空；时刻 0 的边界项由首价、周期及各自播种计算，从时刻 1 起用首价与首步价差定仿射基线，不需要后续价格。
* **定理：标准核的和。** `Chan.Proofs.ProxyKernel.macdSecondDiffKernel_hasSum_standard` 在周期 12、26、9 下，对任意三线播种，所定义二阶差分核转为实数后 HasSum 为 56；这不是任意一条柱列的和。
* **定理：匀速价格的首播暂态。** `Chan.Proofs.ProxyKernel.macdSeq_linear_firstValue_transient` 要求正整数快、慢、信号周期，快周期小于慢周期，三线都取首值播种。对任意仿射价格 a+vt，给出每个自然数时刻的 DIF、DEA 的几何暂态闭式及倍柱等于二者之差乘 2。没有把它外推给其他播种。
* **内核反例：以价格路径作见证。** `ChanTest.ProxyKernelWitnesses.fine_macd_hist_separates`、`ChanTest.ProxyKernelWitnesses.price_red_sum_vs_signed_sum_opposite` 分别承担跨采样尺度分离与强弱比较反向；具体读数如下。

### 判例与反例

本票新增公开判例共 5 条（`formal_math/ChanTest/ProxyKernelWitnesses.lean`：3 条；`formal_math/ChanTest/ProxyKernelMacdWitnesses.lean`：2 条）。

* `ChanTest.ProxyKernelWitnesses.red_sum_vs_signed_sum_opposite`：同一闭窗内两列红柱正和依次为 6、4，带号和为 1、4。`ChanTest.ProxyKernelWitnesses.variations_on_pathX`：所列路径的正、负、全变差与端点差依次为 6、4、10、2。`ChanTest.ProxyKernelWitnesses.small_macd_hist_is_scaled_dea_step`：小参数路径样本的三个倍柱与 DEA 相邻增量乘 2 逐项相等。
* `ChanTest.ProxyKernelWitnesses.fine_macd_hist_separates`：对文件所用两条价格路径，细尺度时刻 3 的倍柱分别为 0 和负 1/2；奇数时刻取价形成的两条粗路径在时刻 1 都读 0。`ChanTest.ProxyKernelWitnesses.price_red_sum_vs_signed_sum_opposite`：价格 [0,2,0,−2] 与 [0,0,0,1] 经同一小参数 MACD 计算，在闭窗 [1,3] 的红柱正和分别为 1、1/2，带号和分别为负 5/4、1/2。

### 未决与转出

* formal_math/Chan/Proxy/ 三个文件按显式顶层声明计有 35 项，均不在声明锁；本票冻结评论和 PR #2635 正文将此事指向 #2598。本票和两张证明 PR 未改这三个文件，见 https://github.com/Newchanlun/NewChanlun/issues/2624#issuecomment-7501873518 与 PR #2635 正文。
* 063:24 一类跨周期说法的口径登记按票面第 6 项归审计线 B 组；本票给代数判例，票面未给该审计票的编号。若需修改 formalization.yaml 或 HISTORY.md，按票面交同批 decl 收尾。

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

#### [PR #2643](https://github.com/Newchanlun/NewChanlun/pull/2643)

Squash 提交：`285b25acc9be0e057989f286ebf264c93dfa3ba5`。独审各轮原评及结论首段：

* https://github.com/Newchanlun/NewChanlun/pull/2643#issuecomment-7508701453
  > 核验者：gpt-6.2-astra，xhigh，非作者独立进程。结论：**BLOCK**。第 4 项有两处定义说明，第 5 项有两处正文表述须改。四项替换均在本评论内。
* https://github.com/Newchanlun/NewChanlun/pull/2643#issuecomment-7509883246
  > **结论：PASS。** 第一轮的四处文字阻断均已消除。返修未改 Lean 声明或证明，合并追平未改 PR 差分，新头上的七步闸门全绿。

最终独审绑定，照录末轮原评：

```text
head_sha=782315a98fd0f90b1c6ae56d833aaf51a6d9dc4b
base_sha=dbb91e0dbb40e51c31210d7258e54891cb4b56ec
base_branch=main
patch-id=de00ba7c92fce194df63c8a190759d0ba57fa90b
```

机械重绑定原评：https://github.com/Newchanlun/NewChanlun/pull/2643#issuecomment-7510632725。照录头、基线和补丁标识：

| 项 | 值 |
|---|---|
| `verified_head` → `new_head` | `782315a98fd0f90b1c6ae56d833aaf51a6d9dc4b` → `94593fe0c19fd18727c28a22fe9026c25f48fff7` |
| `verified_base` → `new_base` | `dbb91e0dbb40e51c31210d7258e54891cb4b56ec` → `58fc938d3b64fa594bfb9ec24610e4efcb6a9f79` |
| `base_branch` | `main` |
| `patch_id` | `de00ba7c92fce194df63c8a190759d0ba57fa90b` |

### 证明阶梯读数

第一批按冻结陈述计条，同一级重试不重复计。第一级 Mac 请求模型 `gemini-4-neon`，`thought_level` 为 `high`，提供方回报实际运行 `gemini-4-neon-high`。尝试 62 条，证出 62 条，其中第一轮 54 条，第二轮才证出 8 条。第二级与第三级各尝试 0 条、通过 0 条；没有不可证报告。来源：[PR #2635 正文](https://github.com/Newchanlun/NewChanlun/pull/2635)「证明的作者与阶梯读数」与[本票的阶梯读数评论](https://github.com/Newchanlun/NewChanlun/issues/2624#issuecomment-7502532111)。

补充陈述，另计：[PR #2643 正文](https://github.com/Newchanlun/NewChanlun/pull/2643)「来源」记本批全部在第一级证出，第二轮才证出的都是 MACD 文件的 5 条。

* 柱组、核与匀速暂态：第一级尝试 5 条、证出 5 条，其中第一轮 0 条、第二轮才证出 5 条。本组 2 条判例随冻结件入库，不计入阶梯。

由第一级读数，补充陈述第二级、第三级各尝试 0 条、通过 0 条；正文记录没有不可证报告。

### 数字一览

源码基线：`285b25acc9be0e057989f286ebf264c93dfa3ba5`。逐文件按行首 `^theorem[[:space:]]` 计，只有公开定理或判例，不计私有引理、辅助定义及引用的旧定理。

| 入库路径 | 公开 theorem 数 |
|---|---:|
| `formal_math/Chan/Proofs/ProxyKernel.lean` | 62 |
| `formal_math/ChanTest/ProxyKernelWitnesses.lean` | 3 |
| `formal_math/Chan/Proofs/ProxyKernelMacd.lean` | 5 |
| `formal_math/ChanTest/ProxyKernelMacdWitnesses.lean` | 2 |

### 待主控定

* 第 5 项的切平与接平两式保持并列，建议不选默认；零轴界也不扩展到快慢线独立播种。
* 第 6 项的跨周期部分建议保留「固定两条价格路径、固定采样方式」的反例范围；票面只指审计线 B 组，发布时不代填审计票号。声明锁事项由本票冻结评论和 PR #2635 正文指向 #2598；直接读 #2598 的票面与评论未见这条单列。请确认是否只按既有指向表述，或由主控在相应清单另补索引。

### 自查表

以下是本稿逐个读源码确认的声明。行号从 1 起，指声明首行。

| 全限定名 | 文件与行号 |
|---|---|
| `Chan.Proofs.ProxyKernel.ema_residual_succ` | `formal_math/Chan/Proofs/ProxyKernel.lean`:83 |
| `Chan.Proofs.ProxyKernel.ema_residual_succ_period` | `formal_math/Chan/Proofs/ProxyKernel.lean`:89 |
| `Chan.Proofs.ProxyKernel.lag` | `formal_math/Chan/Proofs/ProxyKernel.lean`:23 |
| `Chan.Proofs.ProxyKernel.ema_residual_zero_firstValue` | `formal_math/Chan/Proofs/ProxyKernel.lean`:100 |
| `Chan.Proofs.ProxyKernel.ema_residual_zero_priorState` | `formal_math/Chan/Proofs/ProxyKernel.lean`:104 |
| `Chan.Proofs.ProxyKernel.macdSeq_hist_succ` | `formal_math/Chan/Proofs/ProxyKernel.lean`:419 |
| `Chan.Proofs.ProxyKernel.macd_posSum_eq` | `formal_math/Chan/Proofs/ProxyKernel.lean`:457 |
| `Chan.Proofs.ProxyKernel.macd_negSum_eq` | `formal_math/Chan/Proofs/ProxyKernel.lean`:473 |
| `Chan.Proofs.ProxyKernel.macd_absSum_eq` | `formal_math/Chan/Proofs/ProxyKernel.lean`:494 |
| `Chan.Proofs.ProxyKernel.macd_signedSum_eq` | `formal_math/Chan/Proofs/ProxyKernel.lean`:500 |
| `Chan.Proofs.ProxyKernel.macdSeq_hist_zero_firstValue` | `formal_math/Chan/Proofs/ProxyKernel.lean`:427 |
| `Chan.Proxy.ZeroAxisBoundData` | `formal_math/Chan/Proxy/Ema.lean`:68 |
| `Chan.Proofs.ProxyKernel.abs_dif_le_bound` | `formal_math/Chan/Proofs/ProxyKernel.lean`:898 |
| `Chan.Proxy.ZeroAxisBoundData.SeedWithinDelta` | `formal_math/Chan/Proxy/Ema.lean`:99 |
| `Chan.Proofs.ProxyKernel.difWithinSeedBound_iff` | `formal_math/Chan/Proofs/ProxyKernel.lean`:1028 |
| `Chan.Proofs.ProxyKernel.difWithinBound_holds` | `formal_math/Chan/Proofs/ProxyKernel.lean`:1032 |
| `Chan.Proofs.DivergenceCloseout.maAvgForce_eq_abs_signed_of_sameSide` | `formal_math/Chan/Proofs/DivergenceCloseout.lean`:45 |
| `Chan.Proofs.DivergenceCloseout.maSignedArea_eq_endpointDiff` | `formal_math/Chan/Proofs/DivergenceCloseout.lean`:84 |
| `ChanTest.Closeout2322Regressions.reversed_interval_endpoint_counterexample` | `formal_math/ChanTest/Closeout2322Regressions.lean`:1939 |
| `Chan.Proofs.ProxyKernel.macd_dif_linear_steady` | `formal_math/Chan/Proofs/ProxyKernel.lean`:560 |
| `Chan.Proofs.ProxyKernel.macd_standard_gain` | `formal_math/Chan/Proofs/ProxyKernel.lean`:603 |
| `ChanTest.ProxyKernelWitnesses.red_sum_vs_signed_sum_opposite` | `formal_math/ChanTest/ProxyKernelWitnesses.lean`:20 |
| `ChanTest.ProxyKernelWitnesses.price_red_sum_vs_signed_sum_opposite` | `formal_math/ChanTest/ProxyKernelMacdWitnesses.lean`:22 |
| `Chan.Proofs.ProxyKernel.fine_paths_agree_on_coarse_samples` | `formal_math/Chan/Proofs/ProxyKernel.lean`:1082 |
| `Chan.Proofs.ProxyKernel.fine_ema_separates` | `formal_math/Chan/Proofs/ProxyKernel.lean`:1088 |
| `ChanTest.ProxyKernelWitnesses.fine_macd_hist_separates` | `formal_math/ChanTest/ProxyKernelMacdWitnesses.lean`:14 |
| `Chan.Proofs.ProxyKernel.maximalMacdColorRun_iff_strictDeaLeg` | `formal_math/Chan/Proofs/ProxyKernelMacd.lean`:189 |
| `Chan.Proofs.ProxyKernel.maximalMacdColorRun_iff_weakDeaLeg` | `formal_math/Chan/Proofs/ProxyKernelMacd.lean`:221 |
| `Chan.Proofs.ProxyKernel.IsMaximalMacdColorRun` | `formal_math/Chan/Proofs/ProxyKernelMacd.lean`:27 |
| `Chan.Proofs.ProxyKernel.IsMaximalMacdDeaLeg` | `formal_math/Chan/Proofs/ProxyKernelMacd.lean`:37 |
| `Chan.Proofs.ProxyKernel.macdSeq_hist_eq_secondDiffKernel_add_boundary` | `formal_math/Chan/Proofs/ProxyKernelMacd.lean`:603 |
| `Chan.Proofs.ProxyKernel.macdSecondDiffKernel` | `formal_math/Chan/Proofs/ProxyKernelMacd.lean`:51 |
| `Chan.Proofs.ProxyKernel.macdSeedBoundary` | `formal_math/Chan/Proofs/ProxyKernelMacd.lean`:59 |
| `Chan.Proofs.ProxyKernel.macdSecondDiffKernel_hasSum_standard` | `formal_math/Chan/Proofs/ProxyKernelMacd.lean`:746 |
| `Chan.Proofs.ProxyKernel.macdSeq_linear_firstValue_transient` | `formal_math/Chan/Proofs/ProxyKernelMacd.lean`:787 |
| `ChanTest.ProxyKernelWitnesses.variations_on_pathX` | `formal_math/ChanTest/ProxyKernelWitnesses.lean`:29 |
| `ChanTest.ProxyKernelWitnesses.small_macd_hist_is_scaled_dea_step` | `formal_math/ChanTest/ProxyKernelWitnesses.lean`:40 |

数字出处：

* 票号、题目编号及待证清单顺序见[本票票面](https://github.com/Newchanlun/NewChanlun/issues/2624)；两张 PR 的 squash 提交取 PR 记录；独审轮次、结论、绑定及重绑定取上列原评。
* 各公开定理与判例文件的数字，以及本稿判例总数，取本工位 `orb python3 "$PWD/inventory.py" counts` 输出 `counts.log`；总数为对应判例文件的计数和。自查表行号由同脚本 `index` 模式读取指定检出的源码生成。
* 各轮证出数与升档读数出处见「证明阶梯读数」所链评论与 PR 正文。未升档的尝试及通过数均按 0 记。
* 第 1、2、4 项的系数、时刻与窗口端点取自自查表相应声明；第 3 项的正旧价根数前提来自 `Chan.Proxy.ZeroAxisBoundData.SeedWithinDelta` 与 https://github.com/Newchanlun/NewChanlun/issues/2624#issuecomment-7501873518。第 5 项的范围及补充任务见 https://github.com/Newchanlun/NewChanlun/issues/2624#issuecomment-7503162738；两条平柱式中的周期、边界，标准核的 12、26、9 与 56，以及暂态系数见对应声明，并对照 PR #2643「读结论时要带上的限定」及 [第一轮原评](https://github.com/Newchanlun/NewChanlun/pull/2643#issuecomment-7508701453)。
* 第 6 项与判例节的路径、窗口、下标、比较数值来自自查表中的判例及同文件的样本定义。审计位置沿用票面第 6 项。三个代理文件及 35 个声明的口径见本票冻结评论、PR #2635 正文与本工位的 proxy-count.log；#2598 是两者所指的去向。
* 有理数样本的独立算术复算见本工位 arithmetic.log，由 check-numbers.py 生成。
