# #2593 乙组非作者核验

草稿提交 `60640d4439e9c68c918840f6920332b8f30933b4`，SHA-256 为 `3a019aa8598febb0bae084c0cdfe60d56ec9a91b673efca0a159239b5ea78e4d`。按票面第 4 至 8 项与立项评论核对。指定基线 `c27f31d66244c15e1d5b1242970afff839edd47f` 的 formal_math 来自 GitHub 归档；用于主干比对的提交为 `cbad303db76b8496c8764e51ff1494ce2008c9f9`，十份相关源码逐字相同。`References.lean` 单独用 `#check` 验声明。仅 private 同题不当成公开接口。
 
OrbStack Linux，Lean 4.36.0。依赖金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 只读 bind 到任务内 `build/formal_math/.lake/packages`，见 mount.log。仅编译基线的 Chan/ChanTest 模块与任务草稿；Mathlib 取已编译产物。原文 37 条逐字过类型检查，证明占位警告见 draft.log。六种战术均在原草稿的导入上下文、同一辅助定义下对独立匿名目标试一次，不把候选定理当引理；只计实际消尽所有目标者。

## 逐条结论

列中“输入”是实际计算次数；“有效”是前提满足、实际看了结论的次数；有界检查不是普遍证明。存在命题另列见证数。直接引用、定义化简、私有同题与缺少覆盖分别记录，不混入四类阻断。

|号|陈述|票项|输入|有效|一步关目标|判定及语义|
|---:|---|---|---:|---:|---|---|

|1|`dir_flip_flip`|4|2|2|无|可冻结。两方向均非平凡。直接引用 Chan.Proofs.DirectionReadersStructure.dir_flip_flip。|
|2|`dir_flip_ne`|4|2|2|无|可冻结。两方向无不动点，私有 ChanTest.Fm10bParity.not_flip 为反向不等。|
|3|`dir_ne_iff_eq_flip`|4|4|4|无|可冻结。两方向的四对输入同时覆盖等与不等。私有 ChanTest.Fm10bParity.opposite 给出单向。|
|4|`span_join_comm`|4|9|9|无|可冻结。跨度包络端点取 min、max，对易。|
|5|`span_join_self`|4|3|3|无|可冻结。包络幂等，不是跨度相等的假设。|
|6|`span_join_covers`|4|9|9|无|可冻结。四个有向不等式均取到了等号和严格两种情况。|
|7|`dualSeg_dualSeg`|4|462|462|无|可冻结。对偶两次后经 embUndual 回到原类型，比较整段；Chan.Proofs.InterfaceLaws.dualSeg_inj 仅为单射。|
|8|`dualSeg_priceDir?`|4|462|462|无|可冻结。增、减、平端均有。直接引用 Chan.Proofs.RealEndpoints.priceDir?_dualSeg。|
|9|`seg_mapEmb_priceDir?`|4|1,320|1,320|无|可冻结。增、减、平端均有。直接引用 Chan.Proofs.RealEndpoints.priceDir?_mapEmb。|
|10|`seg_mapEmb_id`|4|462|462|rfl、aesop|可冻结。恒等映射比较全记录，是计算律。|
|11|`seg_mapEmb_comp`|4|2,790|2,790|rfl、aesop|可冻结。复合与依次换价比较全记录，含非恒等换价。|
|12|`seg_mapEmb_dualSeg`|4|1,320|1,320|rfl、aesop|可冻结。比较两条路径的反序段，来源与真实端价也参与相等。|
|13|`dualSeg_zigStart`|4|462|462|无|可冻结。翻转方向与调换区间上下界抵消；几何起点的底层值保留。|
|14|`dualSeg_zigEnd`|4|462|462|无|可冻结。同样保留几何终点，不把入口出口当极值。|
|15|`seg_mapEmb_zigStart`|4|1,320|1,320|无|可冻结。换价后的几何起点为旧起点的像。|
|16|`seg_mapEmb_zigEnd`|4|1,320|1,320|无|可冻结。换价后的几何终点为旧终点的像。|
|24|`withSource_dir`|7|1,386|1,386|rfl、aesop|可冻结。不同跨度的投影也相等；定义性，不空洞。|
|25|`withSource_range`|7|1,386|1,386|rfl、aesop|可冻结。整个值域保持，不只是是否重叠；定义性。|
|26|`withSource_priceDir?`|7|1,386|1,386|rfl、aesop|可冻结。保持真实端价的净方向，含平端 none。|
|27|`withSource_zig`|7|1,386|1,386|aesop|可冻结。同时保持几何起点与终点；不是段记录相等。|
|30|`zigStart_mem_range`|5、6|462|462|无|可冻结。上下界含等号，私有同题 Chan.Proofs.CleanSplit.zigStart_mem_range。|
|31|`zigEnd_mem_range`|5、6|462|462|无|可冻结。上下界含等号，私有同题 Chan.Proofs.CleanSplit.zigEnd_mem_range。|
|17|`altSeq_ext`|4|743,643|495,767|无|可冻结。组成序列的唯一数据为 items，交替证明无关；同表重新构造与不同表对照。|
|18|`dualAltSeq_length`|4|247,881|247,881|无|可冻结。可展开成 List.length_map；非空也可达。ChanTest.Closeout2320Regressions.w4_empty_direction 仅为空表。|
|19|`altSeq_mapEmb_length`|4|2,263,276|2,263,276|无|可冻结。可展开成 List.length_map，且返回值本身携带交替证明。|
|20|`dualAltSeq_dualAltSeq`|4|247,881|247,881|无|可冻结。比较整序列，覆盖空序列和非空两方向；表上逐段对合。|
|21|`altSeq_mapEmb_dualAltSeq`|4|2,263,276|2,263,276|无|可冻结。换价与对偶在整表上交换，返回对象不是长度投影。|
|22|`altSeq_adjacent_dir`|4|1,487,286|727,368|无|可冻结。相邻下标均存在才判，后继方向是前向的反向。List.isChain_iff_getElem 给出邻位关系。|
|23|`altSeq_dir_eq_iff_parity`|4|8,923,716|3,854,532|无|可冻结。两个有效下标可同、可逆序；同向和反向均有。私有 Chan.Proofs.DirectionReadersStructure.altSeq_dir_period 是位移版。|
|32|`zigzag_adjacent_overlaps`|5、6|497,946|241,404|无|可冻结。相邻几何共端给出实际公共价，不要求入口出口相等。|
|33|`zigzag_triple_bounds`|5、6|497,946|158,494|无|可冻结。比较上下界本身；公共交为空时也检验两条等式。|
|34|`zigzag_triple_overlaps_iff`|5、6|497,946|158,494|无|可冻结。有交、无交、只触一个价都出现；没有把同向三段误当输入。|
|35|`zigzag_triple_overlaps_iff_up`|5、6|497,946|79,247|无|可冻结。向上首段，p₀ ≤ p₃；等号属于有交。|
|36|`zigzag_triple_overlaps_iff_down`|5、6|497,946|79,247|无|可冻结。向下首段，p₃ ≤ p₀；不等方向正确。|
|28|`withSource_alternating`|7|1,675,861|1,675,861|无|可冻结。改写保持已交替的列表；原文给单向保持，非交替的列表不是有效前提。|
|29|`withSource_joined`|7|216,961|216,961|无|可冻结。改写保持已共端的列表；没有交替前提，故也检查同向列表。原文为单向保持。|
|37|`nonzigzag_endpoint_criterion_fails`|8|3,596,859|359,478|无|须改。原存在式有见证，但没有真实共端、非极值或实际第四端价的条件，无关跳空亦能过。属 (c)，不是对存在命题的否证。|
