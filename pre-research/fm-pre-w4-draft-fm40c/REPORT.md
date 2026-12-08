# FM-40c（#2651）陈述起草报告

主干基线 `10cd29857b1805699638177e05324c6cf152c2e5`。已读 [#2651 票面](https://github.com/Newchanlun/NewChanlun/issues/2651)和 [#2625 关票结论](https://github.com/Newchanlun/NewChanlun/issues/2625#issuecomment-7511565936)，原始读回分别为 `issue-2651.log` 与 `fm40b-background.log`。任务书由指定提交 `43588a51b1d36f714b5042de9632e2996a7955ab` 取出，核得 SHA-256 `69e345bfa3d036ddce2928bb80652eab44ad00b6cd86e8636744ebff0af754e8`。

**决定性结果：** 恒等势在静止零基准下不满足平移不变或正仿射等变；固定时刻表的结构速度势三种起算均满足三条性质。严格保序换价可保留窗口形态而翻转严格力度门，二者不能合称单一的不变性。

## 逐项核对

文件锚点相对于上述提交，省略统一的 `formal_math/` 前缀。表中「缺」指未找到完整覆盖的主干公开定理，非不可证。

| 票项 | 主干全限定声明和覆盖范围 | 起草结论 |
| --- | --- | --- |
| 1a 平移不变 | `Chan.Defs.Dynamics.ReadingShiftInvariant`（`Chan/Defs/Dynamics/ForceSpec.lean:83`）是性质定义。`Chan.Proofs.StructImpulseBasics.readSamples_shift`（`Chan/Proofs/StructImpulseBasics.lean:177`）只平移已取得的完整采样列，没有换价、势、缺前驱或固定零基准。`ChanTest.Closeout2322Regressions.w12`（`ChanTest/Closeout2322Regressions.lean:1625`）只反驳另一个带时间截断的势。 | 缺逐格判定。补恒等势非静止和结构速度两组陈述；恒等势静止与裁剪势交负见证。 |
| 1b 正仿射等变 | `Chan.Defs.Dynamics.PositiveAffineEquiv`（`ForceSpec.lean:90`）定义关系；`Chan.Defs.Dynamics.PosHomogeneous`（`Chan/Defs/Dynamics/Potential.lean:43`）只约束势的正比例性质。`Chan.Proofs.StructImpulseBasics.readSamples_scale`（`StructImpulseBasics.lean:191`）缩放已取得的采样列；`Chan.Proofs.ProxyKernel.emaSeq_add_const`、`emaSeq_mul_const`（同命名空间，`Chan/Proofs/ProxyKernel.lean:150,159`）是 EMA 序列性质，未覆盖接口。 | 缺逐格判定。票面恒等势反例也以比例一否定正仿射等变；两种成功势按表起草。 |
| 1c 镜像对称 | `Chan.Defs.Dynamics.ReadingMirrorSymmetric`（`ForceSpec.lean:97`）接受固定 `ForceSpec`；`Chan.Defs.Dynamics.MirrorAntiSym`（`Potential.lean:48`）约束势，不是读数。`Chan.Proofs.DivergenceLimitsExtremeRef.makesNewExtremeWith_mirror`（`Chan/Proofs/DivergenceLimitsExtremeRef.lean:575`）对四种参照的极值，不对 `evalForce`。`ChanTest.Closeout2322Regressions.w11`（`ChanTest/Closeout2322Regressions.lean:109`）只核裁剪势的原读数和无前驱情形，未直接比较镜像。 | 对配方取任意合法窗。缺逐格判定。恒等势与结构速度均是，裁剪势各格均否。 |
| 2 严格蕴含非严格 | `Chan.Defs.Dynamics.ForceCompareMode` 与 `forceWeaker`（同命名空间，`ForceSpec.lean:103,110`）定义比较；任何一侧无值，两档均为假。`Chan.Proofs.DivergenceCloseout.nestedDivChain_of_strict`（`Chan/Proofs/DivergenceCloseout.lean:131`）是嵌套链定理，不是两种力度模式之间的蕴含。 | 缺一般声明。附严格成立与仅非严格成立两个内核样本。 |
| 3 严格保序非仿射反例 | `Chan.Defs.Dynamics.DivGeometry.passes`（`Chan/Defs/Dynamics/Divergence.lean:200`）合取窗口、创新极值与力度门。`ChanTest.StructImpulseWitnesses.caseA_predecessor_reverses_comparison`（`ChanTest/StructImpulseWitnesses.lean:100`）改变起算方式，并未对固定配方、同一历史换价。 | 缺指定反例。固定方向、窗和配方，原窗门真、换价后假；创新极值仍真。 |
| 4a 净价方向、触核延伸及整段出核 | `Chan.Proofs.RealEndpoints.priceDir?_mapEmb`（`Chan/Proofs/RealEndpoints.lean:106`）完全覆盖 `Seg.priceDir?`。`Chan.Proofs.CenterBasics.extendsWith_mapEmb`、`leavesUp_mapEmb`、`leavesDown_mapEmb`（同命名空间，`Chan/Proofs/CenterBasics.lean:726,731,735`）完整覆盖相应的逐段谓词，不覆盖 `DivGeometry.leaveAt` 的位置、出口和前段核搭接的合取。 | 已有，引用不重写。 |
| 4b 固定窗口的极值、推进、核和匹配 | `Chan.Defs.Dynamics.MakesNewExtreme`（`Divergence.lean:37`）、`Chan.Defs.Dynamics.DivGeometry.bounds?`、`progresses`、`touches`、`trendSide`、`matchesWindow`（同子命名空间，`Divergence.lean:22,86,137,101,193`）是所选形态层。`Chan.Proofs.CenterBasics.zone_mapEmb`（`CenterBasics.lean:707`）保持核与外缘的换价关系；`Chan.Proofs.InterfaceLaws.centerMapEmb_core`（`Chan/Proofs/InterfaceLaws.lean:386`）给核的换价；二者不是触核或趋势判定本身。 | 缺六条当前接口陈述，补固定窗口、逐点换价或逐枢换价的声明。 |
| 4c 重新分析的完整形态层 | `Chan.Defs.Dynamics.DivFrame`、`DivAnalysis`（`Divergence.lean:47,65`）含观察证明与任意分析器；`Chan.Defs.Dynamics.DivGeometry.trendWindow?`、`consolWindowPair`（`Divergence.lean:121,156`）依赖该帧。 | 形状未定。若此项要覆盖换价后重新运行分析器，须给分析器换价律或给一对已变换的帧和账本同构，包括段表、价格实测、核、标记和未完成段坐标。现行函数类型没有这些保证。 |
| 5a 同接口实例相等与不等 | `Chan.Defs.Dynamics.ForceRecipe`（`ForceSpec.lean:33`）是势、读法、起算三元组；`Chan.Defs.Dynamics.ForceSpec`（`ForceSpec.lean:25`）另带窗口。`ChanTest.StructImpulseWitnesses.six_readings_on_wBC`（`ChanTest/StructImpulseWitnesses.lean:43`）只有同一个结构窗的六种读数。 | 把相等定义为任意共同的窗、历史、方向、段侧返回同一个 `Option ℚ`。固定单位速度时刻表的十八个实例对角相等，其余 153 对都在两边有值时分离。 |
| 5b 结构读数的条件等价 | `Chan.Proofs.StructImpulseBasics.impulsePre_eq_impulseZero`（`StructImpulseBasics.lean:356`）精确给出以相邻前驱速度作为指定基速的等价；`Chan.Proofs.StructImpulseBasics.readSamples_posVar_of_monotone`（同文件 273）在定向采样单调时给出正变差与端点差的等价，不是配方无条件等价。`ChanTest.StructImpulseWitnesses.incoming_separates_scopes`（`ChanTest/StructImpulseWitnesses.lean:180`）分离具体前驱、首速和固定零速。 | 这些条件等价与闭分离已覆盖，引用不重写。 |
| 5c 跨接口的代理实例 | `Chan.Proxy.macdSeq`、`posSum`（`Chan/Proxy/Macd.lean:38,61`）和 `Chan.Proxy.maSignedArea`、`maAvgForce`（`Chan/Proxy/MaArea.lean:12,35`）签名不同。`Chan.Proofs.DivergenceCloseout.maAvgForce_eq_abs_signed_of_sameSide`、`maSignedArea_eq_endpointDiff`（`Chan/Proofs/DivergenceCloseout.lean:45,84`）是指定条件下的代理内部恒等式。`ChanTest.StructImpulseWitnesses.caseG_last_leg_slows_but_red_area_rises`（`ChanTest/StructImpulseWitnesses.lean:134`）已有具体交叉分离。 | 若「实例」还指代理或默认业务配方，形状未定。缺从这些指标到 `ForceRecipe` 的适配合同、同窗规则、种子与尺度、以及比较原值还是弱势真值的标准；不代 FM-42 定默认值。 |
| 6a 跨组合型的参数式与跳差 | `ChanTest.StructImpulseWitnesses.readings_jump_across_merge`、`dip_formula_closed`、`uniform_gap_closed`（`ChanTest/StructImpulseWitnesses.lean:89,225,229`）只覆盖闭实例。 | 缺一般式。补所有正回吐量的读数、统一正变差差距和任意正邻域内双读数跳差。 |
| 6b 窗内正变差 | `Chan.Proofs.StructImpulseBasics.impulseIn_endpointDiff_linear`（`StructImpulseBasics.lean:899`）是端点差；`impulseZero_posVar_linear_on_common_branch`（同命名空间，933）是指定基速版，可将基速取窗首速并去掉零增量，未直接陈述 `impulseIn`。 | 缺包装声明。分片从窗首速到窗内后续速度，不含从零起的增量。 |
| 6c 前驱正变差 | `Chan.Proofs.StructImpulseBasics.impulsePre_endpointDiff_linear`（`StructImpulseBasics.lean:920`）是端点差；同文件 356、933 的两条定理组合可推出，但主干没有 `impulsePre` 的一般直接声明。 | 缺包装声明。除窗结构外，前驱端价同权重组合且各自真实相邻，分片包含前驱到首速的一步。 |

检索还读了 `SecondPointCandidatesDefs.lean:382 至 393` 的候选调用接口、`ProxyKernelMacd.lean:189,221,603,787` 的色段及核性质、以及 `ChanTest.ProxyKernelWitnesses.red_sum_vs_signed_sum_opposite`、`variations_on_pathX`、`small_macd_hist_is_scaled_dea_step`（同命名空间，`ChanTest/ProxyKernelWitnesses.lean:20,29,40`）的代理判例。它们没有把代理转成 `ForceRecipe`，也没有证明本票三条配方义务。`Chan.Defs.Dynamics.DivJudgeMirrorEquiv`（`Divergence.lean:240`）是镜像义务定义，不应当作已证结论。

## 第 1 项：逐配方判定表

定义见 `ForceSpec.lean:13,19,25,33,64` 和 `Potential.lean:14,38`。每行只变更一个势、读法或起算。表中「是」引用 `Chan.Proofs.ForceSpecBasics` 名下的待证陈述，「否」引用 `ChanTest.ForceSpecWitnesses` 名下的已核见证；镜像的「是」量化所有合法窗，「否」给出一个合法窗。

| 势 | 读法 | 起算 | 平移不变 | 正仿射等变 | 镜像对称 |
| --- | --- | --- | --- | --- | --- |
| 恒等 | `endpointDiff` | `interiorOnly` | 是 `price_shift_nonrest` | 是 `price_posAffine_nonrest` | 是 `price_mirror` |
| 恒等 | `endpointDiff` | `withPredecessor` | 是 `price_shift_nonrest` | 是 `price_posAffine_nonrest` | 是 `price_mirror` |
| 恒等 | `endpointDiff` | `fromRest` | 否 `price_endpointDiff_fromRest_not_shift` | 否 `price_endpointDiff_fromRest_not_posAffine` | 是 `price_mirror` |
| 恒等 | `posVar` | `interiorOnly` | 是 `price_shift_nonrest` | 是 `price_posAffine_nonrest` | 是 `price_mirror` |
| 恒等 | `posVar` | `withPredecessor` | 是 `price_shift_nonrest` | 是 `price_posAffine_nonrest` | 是 `price_mirror` |
| 恒等 | `posVar` | `fromRest` | 否 `price_posVar_fromRest_not_shift` | 否 `price_posVar_fromRest_not_posAffine` | 是 `price_mirror` |
| 结构速度 | `endpointDiff` | `interiorOnly` | 是 `scheduledSpeed_shift` | 是 `scheduledSpeed_posAffine` | 是 `scheduledSpeed_mirror` |
| 结构速度 | `endpointDiff` | `withPredecessor` | 是 `scheduledSpeed_shift` | 是 `scheduledSpeed_posAffine` | 是 `scheduledSpeed_mirror` |
| 结构速度 | `endpointDiff` | `fromRest` | 是 `scheduledSpeed_shift` | 是 `scheduledSpeed_posAffine` | 是 `scheduledSpeed_mirror` |
| 结构速度 | `posVar` | `interiorOnly` | 是 `scheduledSpeed_shift` | 是 `scheduledSpeed_posAffine` | 是 `scheduledSpeed_mirror` |
| 结构速度 | `posVar` | `withPredecessor` | 是 `scheduledSpeed_shift` | 是 `scheduledSpeed_posAffine` | 是 `scheduledSpeed_mirror` |
| 结构速度 | `posVar` | `fromRest` | 是 `scheduledSpeed_shift` | 是 `scheduledSpeed_posAffine` | 是 `scheduledSpeed_mirror` |
| 裁剪 | `endpointDiff` | `interiorOnly` | 否 `clip_endpointDiff_interiorOnly_not_shift` | 否 `clip_endpointDiff_interiorOnly_not_posAffine` | 否 `clip_endpointDiff_interiorOnly_not_mirror` |
| 裁剪 | `endpointDiff` | `withPredecessor` | 否 `clip_endpointDiff_withPredecessor_not_shift` | 否 `clip_endpointDiff_withPredecessor_not_posAffine` | 否 `clip_endpointDiff_withPredecessor_not_mirror` |
| 裁剪 | `endpointDiff` | `fromRest` | 否 `clip_endpointDiff_fromRest_not_shift` | 否 `clip_endpointDiff_fromRest_not_posAffine` | 否 `clip_endpointDiff_fromRest_not_mirror` |
| 裁剪 | `posVar` | `interiorOnly` | 否 `clip_posVar_interiorOnly_not_shift` | 否 `clip_posVar_interiorOnly_not_posAffine` | 否 `clip_posVar_interiorOnly_not_mirror` |
| 裁剪 | `posVar` | `withPredecessor` | 否 `clip_posVar_withPredecessor_not_shift` | 否 `clip_posVar_withPredecessor_not_posAffine` | 否 `clip_posVar_withPredecessor_not_mirror` |
| 裁剪 | `posVar` | `fromRest` | 否 `clip_posVar_fromRest_not_shift` | 否 `clip_posVar_fromRest_not_posAffine` | 否 `clip_posVar_fromRest_not_mirror` |

结构冲量本身不是三个 `CausalPotential`：`Chan.Defs.Dynamics.impulseIn`、`impulsePre`、`impulseZero`（`Chan/Defs/Dynamics/StructImpulse.lean:43,48,54`）依次以窗首速度、相邻前驱速度、指定基速读结构窗。把三者直接填入 `ForceRecipe.potential` 类型不合。这里选同一个固定结构时刻表势，分别用三种端点约定承接上述三种起算，静止版基速为零。时刻表可在两次收段之间保持最近已完成段的速度；重复读同一个速度不增加差分。前驱版的对应需要实际相邻前驱，不能把势的初始零冒认为真实前驱。

`scheduled_speed_matches_three_structural_origins` 使用原始价格 `[0,2,4,3,6,9]`，从区间 `[0,2]`、`[2,3]`、`[3,5]` 取得实际速度 `[2,负1,3]`。选原始窗 `[3,5]`，两读法各按窗内、真实前驱、静止排列，`evalForce` 和结构读取都给 `[4,1,3,4,4,4]`。实算换价时保持时刻表固定：平移与镜像不改这六值，比例 2 加平移 1 得 `[8,2,6,8,8,8]`。此表的结构速度一行同时涵盖单位历时实例，未主张换价后重跑分段器必得原时刻表。

穷举使用长度 0 至 4、价格为负二至二的历史、升降两方向和下标 0 至 3 的十个闭跨度，共 15,620 组每配方输入。包括历史不足、起点无前驱、单点、负价、平价和回吐。平移检查正负一；正仿射比例取一或二，平移取日志所列五组；镜像同时翻方向。有限未找到反例的格子只交一般陈述。恒等势从静止的票面单点核验为 `some 1` 到 `some 2`；裁剪势窗内或前驱起算的平移反例取 `[−2,0]` 加一，给零到一；静止取 `[0]` 加一。裁剪的镜像，非静止取 `[−2,−1]`，读零与一；静止取 `[1]`，读一与零。

## 第 2 至 6 项：反例、分离与参数读数

**第 2 项。** 恒等势窗内端点差，用两个上行窗 `[0,1]`、`[2,3]`。历史 `[0,3,4,6]` 给 `(3,2)`，严格、非严格均真；历史 `[0,2,4,6]` 给 `(2,2)`，只有非严格为真。后者不可倒推严格档。

**第 3 项与第 4 项。** 取 `f(x)=x+max(x−3,0)`。加项非降，故对所有有理数严格保序。等长步 `1→2`、`4→5` 换价后长度一与二，排除任何仿射函数。原价 `[0,2,4,11/2]` 换成 `[0,2,5,8]`。同一升向闭窗对，先后端点差由 `(2,3/2)` 变成 `(2,3)`；推进和创新极值均为真，`forceWeaker .strict` 和 `DivGeometry.passes .strict` 均由真变假。后窗界由 `[4,11/2]` 映至 `[5,8]`。再用核 `[0,2]` 与 `[4,6]`，核上界仍触核、核外点仍不触核、两枢仍上行严格分离、同锚与异锚的匹配结果均保持。

**第 5 项。** 下列三列是每配方的区分指纹。A 为 `[−2,1,2,−2]`、升、窗 `[1,3]`；B 为 `[−2,1,−1,−2]`、降、窗 `[2,3]`；C 为 `[1]`、升、窗 `[0,0]`。均读取前段。每一对可在至少一列比较到不同的有值读数；没有借用无值差异。相等表的读法：行对自身为等，其余格为不等。这里结构速度固定为单位历时版，不把不同任意时刻表混为同一个实例。

| 势 | 读法 | 起算 | A | B | C |
| --- | --- | --- | --- | --- | --- |
| 恒等 | `endpointDiff` | `interiorOnly` | -3 | 1 | 0 |
| 恒等 | `endpointDiff` | `withPredecessor` | 0 | 3 | 无值 |
| 恒等 | `endpointDiff` | `fromRest` | -2 | 2 | 1 |
| 恒等 | `posVar` | `interiorOnly` | 1 | 1 | 0 |
| 恒等 | `posVar` | `withPredecessor` | 4 | 3 | 无值 |
| 恒等 | `posVar` | `fromRest` | 2 | 2 | 1 |
| 结构速度 | `endpointDiff` | `interiorOnly` | -7 | -1 | 0 |
| 结构速度 | `endpointDiff` | `withPredecessor` | -4 | 4 | 无值 |
| 结构速度 | `endpointDiff` | `fromRest` | -4 | 1 | 0 |
| 结构速度 | `posVar` | `interiorOnly` | 0 | 0 | 0 |
| 结构速度 | `posVar` | `withPredecessor` | 3 | 5 | 无值 |
| 结构速度 | `posVar` | `fromRest` | 3 | 2 | 0 |
| 裁剪 | `endpointDiff` | `interiorOnly` | -1 | 0 | 0 |
| 裁剪 | `endpointDiff` | `withPredecessor` | 0 | 1 | 无值 |
| 裁剪 | `endpointDiff` | `fromRest` | 0 | 0 | 1 |
| 裁剪 | `posVar` | `interiorOnly` | 1 | 0 | 0 |
| 裁剪 | `posVar` | `withPredecessor` | 2 | 1 | 无值 |
| 裁剪 | `posVar` | `fromRest` | 2 | 0 | 1 |

**第 6a 项。** 三段速度为 `5,负 e,1+e`，合并为单段速度 2。从静止出发的正变差有两个正增量 5 与 `1+2e`。回吐 `1/1000,1/100,1/10,1/2,1,2,5` 均在 `probe.log` 实算；在 `e=1` 末速与合并窗相等，正变差仍差 6。因此每个正回吐量只能统一承诺正变差分离，不能承诺末速处处不同。靠近零时取 `0<e<min(δ,1/2)`，末速差大于半单位，正变差差大于四单位。这里的零回吐读数是给定合并窗，不是把 `dipWindow` 的正前提删掉，也不声称某个生产分段器必在该处合并。

**第 6b、6c 项。** 两个权重都取 1；两基窗速度为 `[−1,2]`、`[−2,3]`，前驱速度为 2、4；组合为 `[−3,5]`、前驱 6。窗内增量 `3,5`，带前驱增量分别为 `[−3,3]`、`[−6,5]`，两种正变差均为 `3,5,8`。若窗内跨过零界，两输入读数 `0,2` 的和不是组合读数 1。带前驱版即使窗内同号，若首跳异号，两个读数 `2,5` 的和也不是组合读数 6。后两例的 `Seg.dir` 与端价净方向允许不同；这是现行结构允许的输入，不是跳过邻接或包络证明。

## 构建与交接

起始 `df -h` 见 `disk.log`：Mac 根卷可用 61 GiB、AgentStorage 可用 28 GiB、Orb 原生卷可用 58 GiB；复制独占副本后 Orb 可用 39 GiB。Orb 独占副本复制自指定金源，核对 `packages` 和 `mathlib` 真实路径及副本内链接，未挂载或写入金源。先以稀疏、无 blob 方式从孤立分支取任务书，核验后设置 `formal_math scripts` 稀疏路径并分离检出固定基线。两文件在固定基线上用 Lean 4.36.0 类型检查退出 0；18 条待证声明只有预期的占位证明告警。见证文件含 35 条见证与 1 条严格保序辅助定理，36 条均经公理依赖检查且不依赖 `sorryAx`。编译仅遍历项目内此次导入闭包，外部库只解析预编译对象。未跑七步门。入口为 `probe.py`、`build_local.sh`、`check.sh`，结果见 `probe.log`、`build_local.log`、`build_extra.log`、`check.log` 和 `axioms.log`。见证文件在本次单文件校验中导入 `Fm40cStmts`；若迁入层级化目录，导入名随模块路径改。候选陈述和内核见证是两份投递文件；下一工位是非作者反例先行，不把草稿当冻结结果。

## 新声明签名

命名空间：`Chan.Proofs.ForceSpecBasics`。以下为原样签名，未附占位证明。

**第 1a 项：`price_shift_nonrest`。** 恒等势非静止的四格没有反例。原价 [2,5] 平移至 [3,6]，内起与前驱两示例仍读三。

```lean
theorem price_shift_nonrest (k : ReadingKind) (e : EndpointConv)
    (he : e ≠ .fromRest) : ReadingShiftInvariant ⟨pricePotential, k, e⟩
```

**第 1b 项：`price_posAffine_nonrest`。** 恒等势非静止的四格没有反例。原价 [2,5] 比例二平移一，读数三变六；首窗缺前驱仍无值。

```lean
theorem price_posAffine_nonrest (k : ReadingKind) (e : EndpointConv)
    (he : e ≠ .fromRest) : PositiveAffineEquiv ⟨pricePotential, k, e⟩
```

**第 1c 项：`price_mirror`。** 恒等势六格均无反例；穷举同时将历史反号与方向翻转。

```lean
theorem price_mirror (k : ReadingKind) (e : EndpointConv) (w : ForceWindow) :
    ReadingMirrorSymmetric (ForceRecipe.atWindow ⟨pricePotential, k, e⟩ w)
```

**第 1a 项：`scheduledSpeed_shift`。** 单位历时六格均无反例。非单位历时六读数平移前后均为 [4,1,3,4,4,4]。

```lean
theorem scheduledSpeed_shift (atTime : Nat → Option (Nat × Nat)) (k : ReadingKind)
    (e : EndpointConv) : ReadingShiftInvariant ⟨scheduledSpeedPotential atTime, k, e⟩
```

**第 1b 项：`scheduledSpeed_posAffine`。** 单位历时六格均无反例。非单位历时原六读数比例二平移一后为 [8,2,6,8,8,8]。

```lean
theorem scheduledSpeed_posAffine (atTime : Nat → Option (Nat × Nat)) (k : ReadingKind)
    (e : EndpointConv) : PositiveAffineEquiv ⟨scheduledSpeedPotential atTime, k, e⟩
```

**第 1c 项：`scheduledSpeed_mirror`。** 单位历时六格均无反例。非单位历时镜像反向后仍为 [4,1,3,4,4,4]。

```lean
theorem scheduledSpeed_mirror (atTime : Nat → Option (Nat × Nat)) (k : ReadingKind)
    (e : EndpointConv) (w : ForceWindow) :
    ReadingMirrorSymmetric (ForceRecipe.atWindow ⟨scheduledSpeedPotential atTime, k, e⟩ w)
```

**第 2 项：`forceWeaker_strict_implies_nonStrict`。** 读数 (3,2) 两档均真；(2,2) 只有非严格档真。

```lean
theorem forceWeaker_strict_implies_nonStrict (spec : ForceSpec) (h : List ℚ) (side : Dir)
    (hs : forceWeaker .strict spec h side = true) :
    forceWeaker .nonStrict spec h side = true
```

**第 4b 项：`makesNewExtreme_strictMono`。** 保序换价前后，后窗高分别为 11/2 与 8，均大于前窗高 2。

```lean
theorem makesNewExtreme_strictMono (f : ℚ → ℚ) (hf : StrictMono f) (h : List ℚ)
    (side : Dir) (a c : Span) : MakesNewExtreme (h.map f) side a c = MakesNewExtreme h side a c
```

**第 4b 项：`progresses_strictMono`。** 同一后窗端价由 (4,11/2) 换为 (5,8)，均向上推进。

```lean
theorem progresses_strictMono (f : ℚ → ℚ) (hf : StrictMono f) (h : List ℚ)
    (side : Dir) (w : Span) : DivGeometry.progresses (h.map f) w side = DivGeometry.progresses h w side
```

**第 4b 项：`bounds_strictMono`。** 原窗界 [4,11/2] 换成 [5,8]，恰为两极值分别取像。

```lean
theorem bounds_strictMono (f : ℚ → ℚ) (hf : StrictMono f) (h : List ℚ) (w : Span) :
    DivGeometry.bounds? (h.map f) w = (DivGeometry.bounds? h w).map (fun (x, y) => (f x, f y))
```

**第 4b 项：`touches_mapEmb`。** 核 [0,2] 上界 2 触及、3 不触及，核与探测价换价后同样。

```lean
theorem touches_mapEmb (f : OrderEmb ℚ ℚ) (z : Chan.Defs.Center ℚ) (x : ℚ) :
    DivGeometry.touches (centerMapEmb f z) (f.apply x) = DivGeometry.touches z x
```

**第 4b 项：`trendSide_mapEmb`。** 两枢外缘 [0,2] 与 [4,6] 向上严格分离，换价为 [0,2] 与 [5,9] 也严格分离。

```lean
theorem trendSide_mapEmb (f : OrderEmb ℚ ℚ) (side : Dir) (zs : List (Chan.Defs.Center ℚ)) :
    DivGeometry.trendSide side (zs.map (centerMapEmb f)) = DivGeometry.trendSide side zs
```

**第 4b 项：`matchesWindow_mapEmb`。** 同跨度的同核锚匹配、异核锚失败，换价后这两种结果分别保持。

```lean
theorem matchesWindow_mapEmb (f : OrderEmb ℚ ℚ) (w v : ForceWindow) :
    DivGeometry.matchesWindow (mapWindowPrices f w) (mapWindowPrices f v) =
      DivGeometry.matchesWindow w v
```

**第 6a 项：`dip_readings_all`。** 七个正回吐量实算符合参数式；合并窗是 (2,2)。闭前提见百分之一与一两个内核实例。

```lean
theorem dip_readings_all (e : ℚ) (he : 0 < e) :
    impulseFromRest .up (dipWindow e he) = ⟨1 + e, 6 + 2 * e⟩ ∧
    impulseFromRest .up mergedDipWindow = ⟨2, 2⟩
```

**第 6a 项：`dip_positiveVariation_gap`。** 最小测试量千分之一仍有差 2001/500；七组实算符合 4 加两倍回吐量。

```lean
theorem dip_positiveVariation_gap (e : ℚ) (he : 0 < e) :
    4 < (impulseFromRest .up (dipWindow e he)).positiveVariation -
      (impulseFromRest .up mergedDipWindow).positiveVariation
```

**第 6a 项：`dip_jump_in_every_neighborhood`。** 半径十分之一、回吐百分之一时，两差为 99/100 与 201/50，满足两道严格门。

```lean
theorem dip_jump_in_every_neighborhood (δ : ℚ) (hδ : 0 < δ) :
    ∃ (e : ℚ) (he : 0 < e), e < δ ∧
      (1 / 2 : ℚ) < (impulseFromRest .up mergedDipWindow).terminalSpeed -
        (impulseFromRest .up (dipWindow e he)).terminalSpeed ∧
      4 < (impulseFromRest .up (dipWindow e he)).positiveVariation -
        (impulseFromRest .up mergedDipWindow).positiveVariation
```

**第 6b 项：`impulseIn_posVar_linear_on_common_branch`。** 两个权重一、结构和端价同配比。窗内增量三、五同支，合成八；异号样本为 0、2、1。

```lean
theorem impulseIn_posVar_linear_on_common_branch (side : Dir) (a b : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (w w₁ w₂ : ImpulseWindow)
    (hmix : WindowPriceMix a b w w₁ w₂)
    (hbranch : CommonSpeedBranch (speedIncrements (w₁.first.speedAlong side) (speeds side w₁).tail)
      (speedIncrements (w₂.first.speedAlong side) (speeds side w₂).tail)) :
    impulseIn .posVar side w = a * impulseIn .posVar side w₁ + b * impulseIn .posVar side w₂
```

**第 6c 项：`impulsePre_posVar_linear_on_common_branch`。** 两个权重一且前驱同配比、相邻。增量 [−3,3] 与 [−6,5] 同支，读数 3、5、8；漏首跳样本为 2、5、6。

```lean
theorem impulsePre_posVar_linear_on_common_branch (side : Dir) (a b : ℚ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (w w₁ w₂ : ImpulseWindow)
    (p p₁ p₂ : ImpulseLeg) (hp : LegPriceMix a b p p₁ p₂)
    (adj : p.followedBy w.first) (adj₁ : p₁.followedBy w₁.first) (adj₂ : p₂.followedBy w₂.first)
    (hmix : WindowPriceMix a b w w₁ w₂)
    (hbranch : CommonSpeedBranch (speedIncrements (p₁.speedAlong side) (speeds side w₁))
      (speedIncrements (p₂.speedAlong side) (speeds side w₂))) :
    impulsePre .posVar side p w adj =
      a * impulsePre .posVar side p₁ w₁ adj₁ + b * impulsePre .posVar side p₂ w₂ adj₂
```

## 文件摘要

* `Fm40cStmts.lean` SHA-256：`562394736aaed07e5e3271a712fd1c0e87c6cbedbde5384c2a12a44b10a1eff2`
* `Fm40cWitnesses.lean` SHA-256：`f746672d9dac0e33089a86041320331ad9d0cc642a79373db8dc6eb31f612d76`
