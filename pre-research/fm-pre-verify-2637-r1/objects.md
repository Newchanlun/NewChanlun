## 第 3 项：手构对象逐一核算

下表中的「定尾」是主干 `DeterministicBlocks rule depth steps marks`。它只检查本行，不是整塔的 `IsLocalCanonical`。表内各帧都有 `DivFrame` 的规则、层号、观测、时序及开段边界证书；`StageLedger.legal` 只证明该账本所选块合法，不能推出全称 `InterfaceLaws`。分析器把指定帧配给指定历史和层号，其自身没有「局部规范」这一类型字段。

|手构对象|实算层号、段数、切点、完成块数；定尾|
|:--|:--|
|Consol 单枢分解及 `oneFrame/analysis`|0，4，[0]，0；假。只认同一前缀。|
|Return 的 `stageT []/frameT`、`readerT 0 obsT`、`analyseT`|0，7，[0]，0；假。层 0 前九价匹配时 reader 拼观察段；analyse 只认完整等于 obsT 的层 0 前缀。|
|Return 的 `plainDecomp k xs`|深度恒为参数 k，零完成块、零登记枢，[0]。该行定尾当且仅当从 0 无候选。对相同七段 `bookT []`，k=0 有候选 3 为假，k=1 无候选为真。|
|Nest 的 `crossingFrame/absentLowerFrame/actualLowerFrame`|分别 (2,7)、(0,1)、(0,1)，均 [0]、零完成、定尾假。`missingLower/validLower` 共用上帧，低层唯一步的跨度从 [0,1] 换成 [8,9]。|
|Turn 的 W1、W3 低层帧|前缀 (0,4)，两条延拓各 (0,7)，均 [0]、零完成、定尾假。W2 低层前缀复用 W1 的 stage，将 opened 从 11 改成 none；其余用 W3。|
|Turn 的 W1、W3 大级帧|共用前缀 (1,7)，[0]，0；两份延拓各 (1,11)，[0,8,11]，2；定尾均假。W2/W3/W1 的分析器均只在 0、1 层和各自两条指定历史上返回帧；W1WithoutSmall 只换 W1 的低层前缀帧。|
|NestLiteral 的 `topPre/middlePre/middleFull` 与 `analyse`|分别 (2,7,[0],0)、(1,8,[0],0)、(1,12,[0,9,12],2)，定尾均假；层 0 转给 W1。顶层没有相应延拓帧。源区间认证针对帧中列出的段，不保证每个价样本都落在某个已列段内。|
|Windows 的 `finished false/true`、两种 `stage`|均为层 0、9 段、[0,9]、一个 [0,9) 完成块；定尾均假。两个 B-19 首枢按 window? 分别取 [0,3)、[0,4)，末枢均 [5,8)。用于 B-18 的 `frame/frameExtended` 都取短枢臂，opened 从 9 变 none。|
|Windows 的 W16、`directAnalysis`|前缀 (0,7,[0],0)，延拓 (0,10,[0,9],1)，定尾均假。后继实际扩张末枢；末枢与上涨完成块都止于 9。|
|TrendKind 的 `earlyBlock/lateBlock`|同一八段上手给 [0,6)、[0,8)，内含一个、两个从 window? 计算的枢，均有 Finished 的 inside、ordered、accounted 义务。没有构造 LevelTower，块本身无塔深度与整塔规范值。|
|EmptyTower、TiedCuts、BasesAndRules、Pending|空塔通式按 cuts=[] 代入 ValidDecomp、IsLocalCanonical。具体平局塔、线段空塔、分型塔、向上延拓塔依次为 ([[0,3]],真,假)、([],真,真)、([[0,9]],真,真)、([[0,3,6,9]],真,真)。|
|AuthorCases 三条手构段列|对 segs026、segs026Strict、segs043 分别重算相邻反向及 Zigzag 共端谓词，六个布尔都为真；PR 文件本身未附这三份证书。|

规则另核：`witnessRule` 的 rank 恒为 some 1、confirmed 恒真；`Fm83Nest.rule` 的 rank 恒为 some 0、confirmed 恒假；两者有上文空表反例。对 `anySeededRule` 另以 Lean 证明了全称 `InterfaceLaws`：有分必有界且成核，保序换价及对偶保持成核，恒不确认使延拓义务空真；这不是候选文件内已有的定理。`baseRule` 用基线 `sameLevel_zero_interfaceLaws` 核过。平局规则由候选内 `tieRuleInterfaceLaws` 全称证明。B-26、28、29、32 的 `carry`、`cleanSplitRule` 是主干规则，不是手填分数。

逐行情的观测值没有被自由标签替代：例如 B-20 的两个布尔由主干计算，B-31 的力度由 evalForce 计算、回核由模块内样本谓词计算；B-37 的区间来自实际构造的整数段。B-31 公设推论、B-24 一般存在式、B-37 对计数边界代入 9 与 10 的定理都按各自签名审，不把条件推论当行情见证。
