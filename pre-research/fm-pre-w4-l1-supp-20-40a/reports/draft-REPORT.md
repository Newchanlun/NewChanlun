# FM-20 与 FM-40a 补充陈述

两票共补七条一般陈述，按起草要求保留 `sorry`，均通过 Lean 类型检查。两条价格路径判例均由 `decide +kernel` 通过，判例文件零 `sorry`。下一步由非作者对这七条签名做反例核验，再决定冻结。

## 基线与环境

任务书取自提交 `29249d35af573116b17646153b85788fa9f021f5`，与给定 SHA-256 匹配。FM-20 的差额来自初审提交 `d5d3bb79b8b7f872513043b655a7378176330738` 的报告与 `MissingShapes.lean`；FM-40a 来自 `3467efa24f37c5776632586142e5e44d770cdb84` 的报告与 `PriceReadings.lean`。对应项编号取自 [#2622](https://github.com/Newchanlun/NewChanlun/issues/2622) 和 [#2624](https://github.com/Newchanlun/NewChanlun/issues/2624) 的待证清单。

在 OrbStack 原生 `/var/tmp/fm-pre-w4-supp-20-40a/` 做无 blob 稀疏克隆，从基线 `37cb70ab3d02c490e6c244e5d694de530c5bad6b` 依次合入 FM-20 的 `130bb38e6ed8d9d2e506a44f45c12b4ce156a8f5` 和 FM-40a 的 `745259cd300ec6a11c1107604278fb275f2c00fb`，隔离头为 `7afd65ea61941605964099c8d07c134f5085ff11`。受保护的 `Chan/Proxy/`、`Chan/Defs/`、`Chan/Hypotheses/` 逐文件差异为空。共享检出没有写入。

按基线 runner 说明的普通构建，从只读金源以 `cp -a` 向 Orb 原生盘复制任务独占的 `.lake/packages`。`packages` 与 `packages/mathlib` 的真实路径均在该检出内，副本中的符号链接没有回指共享源。通过 `scripts/fm_env.sh` 使用已经安装的 Linux aarch64 Lean 4.36.0，工具链提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。直接用 Lean 编译两证明模块、既有判例模块及必要的仓内依赖，并检查三份新文件。外部依赖只读预编译产物；未运行 Lake、未编译 Mathlib、未运行七步闸门。类型检查只报七个预期的占位符警告。Orb 临时目录已清理，见 `cleanup.log`。

开工 `df -h`：Mac 数据卷大小 926 GiB，可用 38 GiB；AgentStorage 大小 931 GiB，已用 911 GiB，可用 20 GiB；Orb 根卷大小 116 GiB，初看可用 37 GiB，依赖就位后可用 17 GiB。完整读数见 `disk.log` 和 `deps.log`。

## 逐条对账

表中中枢项的命名空间为 `Chan.Proofs.CenterBasics`，一般 MACD 项为 `Chan.Proofs.ProxyKernel`，两条判例为 `ChanTest.ProxyKernelWitnesses`。

| 陈述或判例 | 对应票面项 | 算例 | 满足全部前提的实例 |
|:---|:---|:---|:---|
| `centerMapEmb_dual` | #2622 第 6 项，对偶与换价交换 | 两路结果的核在反序中记作 `[10/3,4/3]`，四段、来源跨度、方向及端价逐项一致；Lean 内核核验完整中枢相等 | 价格为 ℚ，严格保序嵌入 `x ↦ 2x+1/3`；起点 4，前三段值域 `[1/3,5/2]`、`[1/2,2]`、`[−1,3/2]`，第四段 `[1,3]` 触核 |
| `centerMapEmb_undual_dual_dual` | #2622 第 6 项，中枢二次对偶 | 运回后核 `[1/2,3/2]`，起点 4、停止下标 8；Lean 内核核验完整中枢回到原值 | 同一个非空延伸的 ℚ 中枢；运回用 `embUndual`，对价格连续作两次 `OrderDual.ofDual` |
| `maximalMacdColorRun_iff_strictDeaLeg` | #2624 第 5 项，同色柱组，平柱切组 | 首播周期 `(1,3,3)`，价格 `[0,2,2,9/2,3,4,5/2,5]`，时刻一至七的倍柱为 `[1,0,1,−1,0,−1,1]` | 信号周期 3 大于 1；红 DEA 腿 `[0,1]` 与 `[2,3]`，绿腿 `[3,4]` 与 `[5,6]`，组内及两端条件均实测 |
| `maximalMacdColorRun_iff_weakDeaLeg` | #2624 第 5 项，同色柱组，平柱不切组 | 同一路径，红 DEA 腿合为 `[0,3]`，绿腿合为 `[3,6]` | 信号周期 3；两组各有真同色柱、至少一次严格变化，平柱处持平，左右均不能延长 |
| `macdSeq_hist_eq_secondDiffKernel_add_boundary` | #2624 第 5 项，一般路径的核与播种边界 | 小周期 `(1,3,3)` 的前四个滞后系数为 `1/2,1/2,3/8,1/4`；混播例在时刻三，边界 `974/2025` 加卷积 `−2/5` 得 `164/2025`，与递推一致 | 周期 `(2,5,4)`，快线 `atZero (3/2)`、慢线 `priorState (−5/3)`、信号首值播种，价格 `[2,4,1,5,2,9]`；另对 5 组合法周期及 27 种独立播种组合逐时刻对拍 |
| `macdSecondDiffKernel_hasSum_standard` | #2624 第 5 项，标准核总质量 56 | 头项 `224/1755`，三个几何级数的总质量精确给出 `56`，前 120 项低于 56 且距它小于 `1/50` | 标准周期合法；取三条首值播种，核不读取播种字段 |
| `macdSeq_linear_firstValue_transient` | #2624 第 5 项，匀速路径完整暂态 | `a=3/2,v=−2/3,t=3` 时，DIF、DEA、倍柱依次为 `−7/12,−11/24,−1/4` | 周期 `(1,3,3)` 且 `1<3`，三条均首值播种；快线周期一、慢线与信号周期相同都无需排除 |
| `fine_macd_hist_separates` | #2624 第 6 项，跨周期见证 | 细价 `[0,0,0,0]` 与 `[0,0,1,0]`，表外为零，细倍柱在时刻三分别为 `0`、`−1/2`；相同的奇数粗收盘在粗时刻一的倍柱均为 `0` | 周期 `(1,3,3)`，三线首值播种；奇数收盘处处相同由原证明分支的 `fine_paths_agree_on_coarse_samples` 保证 |
| `price_red_sum_vs_signed_sum_opposite` | #2624 第 6 项，次序反转见证 | 价格 `[0,2,0,−2]` 与 `[0,0,0,1]`，闭窗 `[1,3]` 上红柱和 `1 > 1/2`、带号和 `−5/4 < 1/2` | 周期 `(1,3,3)`，三线首值播种，先经 `macdSeq` 生成倍柱再求和 |

`examples.py` 用精确有理数分别运行递推和闭式，完成 810 个一般核对拍与 135 个匀速暂态对拍，含时刻零、时刻一、信号周期一和重复衰减率。`center_examples.sh` 在 Orb 临时生成有理价中枢算例，核验中枢存在、两条完整结构等式，不调用两个待证陈述。

## 平柱与窗口

倍柱时刻 `k+1` 对应 DEA 从 `k` 到 `k+1` 的变化，所以倍柱窗是 `[s+1,e]`，DEA 点窗是 `[s,e]`。定义检查有限的两侧极大组：左侧若已到最早可用步就不检查前柱，否则前柱不能并入；右侧下一根不能并入。显式播种下时刻零的倍柱可能非零，但时刻零没有可比较的前一个 DEA 点，所以两种口径都不以时刻零开柱组。一直同向而没有有限右端的路径不产生这两条签名所定义的有限极大组。

切组版以严格同色为准，平柱使组结束，DEA 严格升或严格降。不切组版容纳前后平柱及组中平柱，但至少有一根真同色柱、DEA 两端必须有严格进展。它刻画各方向自己的极大腿，不自动给出互斥分区：在倍柱 `[1,0,−1,1]` 上，红 DEA 腿 `[0,2]` 与绿 DEA 腿 `[1,3]` 共用时刻二的平柱。若下游要求每根柱只归一组，平柱归属需另由主控裁定。信号周期一时，后继倍柱为零而 DEA 仍可能动，例如首播 `(1,3,1)`、价格 `[0,2]` 的时刻一 DEA 为 1，故两个等价均保留周期大于一的前提。

## 核与边界的读法

令 `qf,qs,qg` 分别为快、慢、信号的 EMA 衰减率。核在滞后 `n` 处对所有 `i+j+k=n` 求和 `qf^i * qs^j * qg^k`，再乘 `2*qg*(qs-qf)`。时刻 `t` 的滞后 `j` 乘以截至 `t-j` 的价格二阶差分，故只取 `0 ≤ j < t-1`。边界先以首价及首段斜率取仿射定态，再按照真实播种计算三条状态在时刻零相对该定态的偏差。快慢偏差各自衰减，经过信号响应后从 DIF 偏差中扣除；信号自己的初态偏差另按 `qg^t` 衰减。时刻零不读取时刻一，卷积为空。

标准核总质量的几何式为 `2*qg*(qs-qf)/((1-qf)*(1-qs)*(1-qg))`，正式陈述用 `HasSum` 绑定到实际核，不再重列常数算式。二次价 `c*t²` 的二阶差分为 `2c`，故定态倍柱为 `112c`；用任意播种时须计入启动边界，不能把定态读数当成时刻零的值。匀速暂态以有限几何式写信号响应，不用两衰减率相减作分母，周期相等时原式仍适用。

## 观察与复用

* 双对偶运回是 `Chan.Proofs.SymmetryBasics.embUndual`，不是只取一次对偶，也不要求另找任意换价函数。主干 `Chan.Proofs.SymmetryBasics.mapBarEmb_dualBar` 与 `Chan.Proofs.SymmetryBasics.dualBar_dualBar` 只管单个区间；`Chan.Proofs.InterfaceLaws.centerMapEmb_core`、`Chan.Proofs.InterfaceLaws.dual_core` 等是中枢投影。两条新陈述比较中枢结构本身。`Chan.Proofs.InterfaceLaws.thirdAt_mapEmb` 设方向为 `.up` 或 `.down` 即分别给换价下的三买、三卖包装，无需另陈述。
* 单步与既有定态式继续引用 `Chan.Proofs.ProxyKernel.macdSeq_hist_succ`、`Chan.Proofs.ProxyKernel.macdSeq_hist_pos_iff`、`Chan.Proofs.ProxyKernel.macdSeq_hist_neg_iff`、`Chan.Proofs.ProxyKernel.emaSeq_kernel`、`Chan.Proofs.ProxyKernel.emaSeq_linear_firstValue`、`Chan.Proofs.ProxyKernel.macd_dif_linear_steady`、`Chan.Proofs.ProxyKernel.macd_hist_quadratic_steady` 和 `Chan.Proofs.ProxyKernel.macd_standard_gain`。它们分别管单步、单条 EMA 核、单条 EMA 暂态或定态，不替代这次的组窗、复合核或三输出暂态。
* 均线面积继续引用主干的 `Chan.Proofs.DivergenceCloseout.maAvgForce_eq_abs_signed_of_sameSide` 与 `Chan.Proofs.DivergenceCloseout.maSignedArea_eq_endpointDiff`。粗收盘一致继续引用 `Chan.Proofs.ProxyKernel.fine_paths_agree_on_coarse_samples`；本次新增的是实际倍柱读数。原 `ChanTest.ProxyKernelWitnesses.red_sum_vs_signed_sum_opposite` 从柱列直接输入，保留其原范围；新判例从价格开始。

## 交付文件 SHA-256

| 文件 | SHA-256 |
|:---|:---|
| `Fm20SuppStmts.lean` | `af9603f736c4f8ccd3611ecb018d3a709d25ea48da24e48e7680134784177c2d` |
| `Fm40aSuppStmts.lean` | `3b8784b85feaca80ce399436e47da61e8fb2b4cfd826abdfbf8de6474c9d0a79` |
| `Fm40aSuppWitnesses.lean` | `db50b4c61433e663518bfb65a5d439ec067f2c23da9322dc3c5232eae4fdc144` |
