# FM-21 陈述非作者核验，#2649

可冻结 4 条，须改 0 条，须删 0 条，建议追加 4 条。

四条原陈述均通过类型检查，全部前提可满足，有界搜索未发现反例。四条均保留 `sorry`，这里验的是陈述，不是入库证明。原见证八条均已由内核重验。对照主干后，不能把“四条可冻结”等同于“四条就收完十项”。第 2a 项缺不依赖账本的几何衔接陈述；第 7 项有两种不同的确认语义，已有真正的区间套反例，也已有带右端条件的正定理。本次另发现 **NoCap 可以连续上升两层**，严格交替共端的 24 段折线即足够。

对象：任务书 `1a68a1fdd368ab36eb414405cb80ec505b223417`，摘要 `a5652d169ff7b6a0dac3fb9c8d22d35fe21f8e983c1c44e0461ea6a5ef244c46`；草稿 `29a9825972b92cadf0e53856c40ef88e01e0a573`，陈述与见证的两个指定摘要均相符；对照基线 `10cd29857b1805699638177e05324c6cf152c2e5`。读过 #2649 票面全文、#2293 移位决定和 `7a2ca5eed44e6b3be9a584812fb63d17e4e40208` 的起草报告。下面的计数、样本构造及内核读数来自本核验，不沿用起草方探针。

## 一、主干是否已覆盖

行号相对基线的 `formal_math/`。下表缩写：Base、Existence、History 分别是 `Chan/Proofs/CanonicalTower{Base,Existence,History}.lean`；Cuts 是 `Chan/Proofs/CutChainBasics.lean`。Base、Existence 的命名空间均为 `Chan.Proofs.CanonicalTower`；History 再加 `.History`，Cuts 是 `Chan.Proofs.CutChainBasics`。逐条原签名见 `baseline-signatures.log`。

|票面项|判定|所引声明实际给什么|
|:---|:---|:---|
|1|完整覆盖|Base:555 `validDecomp_emptyTower` 对任意规则、策略、基底成立。:560 的零起点无候选是空塔**规范**的条件，不是合法条件。`Chan.Audit.Math.Fm84EmptyTower.emptyTowerCannotSupplyFirstCut` :34 只排除有首块进展义务时以空塔交差。|
|2a|覆盖但口径不同，需补几何版|`Chan.Proofs.DirectionReadersStructure.tower_seam_alternates` :1086 需 `ofTowerStage? ... cert = some d`、正深度、相邻两段有下标。提取器也能处理顶层，并非必漏顶层；问题是它要求账本成功。几何塔并不承诺评分合法或存在 Finished 等证书。即使调用方永远给不出账本，已实现两段的衔接仍是几何事实。追加 `realized_stage_seam`。:974 是单块首末的奇偶，不是整层相邻起笔。|
|3a|完整覆盖，订正行号|`Chan.Defs.Alt.NestedCuts.nested` 字段实在 `Chan/Defs/Alt/CutChain.lean:26`，:24 是结构头；Cuts:473 `nested_trans` 明确量化任意两行、低层号不大于高层号。|
|3b|完整覆盖|Cuts:481 `nestedCuts_laminar` 对全部半开块给不交或包含；:502 `upper_block_union_of_lower` 的**签名**是任一下块与上块不交或下块包含于上块，不是直接构造“下块列表之并等于上块”。层状性不依赖这个名字作更强解读。|
|3c|带空值地址完整覆盖；逐层实块的读法不成立|`Chan.Defs.Alt.MultiAddress` :37 的值是 `List (Option Nat)`。Cuts:512、518、552 分别给长度、命中、该行存在但未命中，:425 给覆盖块号唯一，:602 给上层命中则下层命中。Cuts:451 给实块存在的确切范围：首标记到末标记，左闭右开。例：12 段、两行分别到 12 和 9，位置 10 的地址为 `[some 3, none]`。位置 0 和 1 则同为 [some 0,some 0]（Address.lean 过内核）：每个位置有确定地址，不代表地址反向唯一标识一个底层段。越出行数是外层 `none`，不是尾段的 `some none`。|
|4 已有部分|覆盖但有几何前提|Base:225 `min3_of_laws` 投影出评分块的三段下界。Cuts:645 给行块数界；:656 给 `3^(r+1) ≤ n`，需 ThreeFold、首行宽、该行存在且块非空。仅有 NestedCuts 可以放单标记行，故不能抹掉非空前件。对于已实现塔，每次成功 ascend 的局部行至少两点，Base:135 `ascend_info` 亦给原始行是局部行的映射，两行同长。原稿第 4 条桥接目标成立后即可接到 :656，空塔深度 0 单列。|
|5|完整覆盖，前提更弱|Base:423 `sameCuts_of_localCanonical` 不需规则级唯一占优，也不额外要合法；:522 `levelTower_eq_of_sameCuts` 在同规则、策略、基底下给对象相等。只说至多一座；不是全局最大塔唯一。|
|6a|旧式成立，现式反转|History:288、335 的基底是 `[1,0,3,2,3]`，不是票面原例。原例须另算；实算及一般引理的实际应用见下节。|
|6b|充分条件完整覆盖，实例有作用域|Base:471 `localCanonical_exists_unique` 需全规则确定性，加**当前价格类型**上的三段下界；:487 的规格包装使用全称 MinThree。Existence:222 的 CarryNine 任意参数；:232 的 NoCap 量化 `Type 0`；:237 的一般 SameLevel 需要委托规则确定且 MinThree；:243 的目标 0 对任意委托不需这些前提。不能将充分条件当必要条件，亦不能从唯一占优单独推存在。|
|8 已有部分|端价对齐覆盖；共端是条件不变量|`Chan.Proofs.RealEndpoints.tower_allStages_base_endpoints` :407 含顶层，给底层端价对齐。`tower_allStages_trueJoined` :444 必须有 `TrueJoined base.items`，未要求塔规范或合法。AltSeq 不保证真实共端；把它写成“全部合法分解都共端”会是错的。原稿第 8 条给的是给定原始块同一区间的全字段相等。|
|9a 已有部分|不覆盖两棵满树，只覆盖所称的较弱分离|`Chan.Audit.Separation.Fm84TiedCuts.tiedFirstCuts` :47 给一塔合法且胜者为 [3,4]；同命名空间 :52 `existsWithoutCanonicalUnique` 是 DecompExistsSpec 与非 CanonicalUniqueSpec。该 rankAt 只许 3 或 4 的块尾，不能拿来证明无统一进位界。两棵满树和无统一界由本次重验的原稿见证提供，无须再起同题声明。|

未发现表中其他所引主干定理全限定名或起始行有误。第 7 项起草方漏掉的主干声明另见第四节。

## 二、唯一、存在与空塔

**五个对象。** `IsLocalCanonical` 先还原塔。对第 k 个非顶层的局部切点行，`DeterministicBlocks` 要求从 0 开始；每个已选起点用此前切点的逆序作 past，取全部有分且有界的候选中最大分的尾，胜者序列必须恰为单元素且就是下一点；行末不许再有候选。顶层只检查空 past、自 0 起无候选。换成旧 `IsLegacyAllStartsCanonical` 才检查顶层**每个**有效起点（每次空 past）。`IsCanonical` 就是现式的别名。`IsGlobalCanonical pref` 要塔合法，且没有合法 other 满足 `pref other.cuts t.cuts`；不要求这个二元关系合法。`IsGlobalCanonicalBy` 使用随基底变化的偏好族，随附保序、镜像等变、反自反、传递四律；不要求全序，故可有多个极大元。`CanonicalUniqueSpec` 是 `InterfaceLaws rule → ∀ h, ∃ a : LocalCanonicalDecomp ... (extractBase h), ∀ b, a.val.sameCuts b.val`；抽取器是参数，不需额外证明其有某种性质。接口律失败时规格空真。子类型把合法与局部规范同时列为条件。

**为什么唯一性不依赖规则级确定性。** 首次分歧处有相同阶段、past 和块首；两个单元素最大尾不可能不同，停也不能与走一步并存。递推确定每一行与整条 Run。遇到可达的并列胜者时会拒绝这条走法，不会在并列中任择其一。不可达上下文上的平局无碍“至多一座”。存在性另需能选出下一步且能有限终止：:471 的三段条件使非空上升严格缩短段列；单段循环见证仅保留确定性，所有有限高度均无法以无候选收顶。

**票面原折线。** `IndependentChecks.lean` 用内核在 5→6→0→2→1 的四个起点得到 `[[],[(4,0)],[],[]]`。原见证 `reported_prices_top_checks` 本身仅排除旧式**这一座空塔**。本核验另外以实算构造 `BadTop ... 1` 调用 `badTop_no_legacy`，排除**任一**旧塔；以 0 的空尾调用 `emptyTower_unique`，再用对象外延性把相同切点提升为子类型相等。两种结论均在任意粗化策略参数下过内核。

**独立穷举。** 第一域逐条取价位 {0,1,2,3}、1 至 7 段、升降严格交替且相邻共端的全部折线，两种首方向均纳入，空段列只算一次。第二域 0 至 5 段，非空时两种交替首方向；各段独立选三种字段组合，允许不共端、方向与端价相反、来源倒序或重叠。两域分别计数，不按行情抽样解释比例。空塔以主干 `ends` 自 0 无尾判定；独立对每个 j 还原单块行 [0,j]，按 ValidDecomp 的逐块公式检查评分。用单块行测试“存在非空合法塔”是充要检验，理由如下。

|规则|实价域空塔 / 2849|其中有非空合法塔|其中非零起点有候选|字段域空塔 / 727|其中有非空合法塔|其中非零起点有候选|
|:---|---:|---:|---:|---:|---:|---:|
|CarryNine 默认|2651（93.05%）|0|16|535（73.59%）|0|4|
|SameLevel 0，委托 NoCap|91（3.19%）|0|48|337（46.35%）|0|152|
|NoCap|2673（93.82%）|0|18|699（96.15%）|0|0|
|SameLevel 1，委托默认 CarryNine|2651（93.05%）|0|16|535（73.59%）|0|4|

**不存在所问的最小并存例。** 任意非空合法塔，其首行锚于 0，成功上升确保至少两个标记；首块 [0,j) 有 0<j≤n，且在空 past 下有评分。因此 j 一定在零起点的 ends 中，空塔必不规范。反方向也可看清：任取该处有评分的候选 j，单行 [0,j] 就是合法塔；合法性不要求尾尽或择优。这个论证不需确定性、成核或进位界。不同的是“稍后能成块而 0 不能”，这与空塔完全相容。因而现式第 5、6 项确实回答附录的至多一个与有条件存在；三种实例按各自定理确有唯一合法局部规范分解。若把卡片读作“只要某处有块就必须交出非空分解”或“每个位置均在已完成块中”，原票四段已经区分了这两个要求。计数不支持“明明有非空合法塔却总选空塔”的解释。`Count.log` 按长度保留全部读数。

## 三、四条原陈述的逐项检验

四个签名来自原件，各自逐一以 rfl、decide、simp、omega、grind、aesop 替换证明体。24 个单步试验均未关目标，原始诊断在 `Probe_*.log`。反例搜索与前件正例在下表。枚举中的“塔”包含空行表，不含不可能成功上升的零块行；数据字段不以行情习惯补约束。

|原陈述|穷举与实算|前提与对应结论|
|:---|:---|:---|
|2b `realized_stage_alternates_iff_odd_nonlast`|独立按嵌套原始边界枚举，第一层 19,723、第二层 197,699 个实例；其中不严格交替分别为 7,863、80,354，奇长等价两侧始终一致。顶层与作为上一层的非顶层均有。|`firstSegment` 继承块首方向，连续两起笔是否反向恰由**原始**宽度奇偶决定，末块不参与。无需规则合法、真实共端或上层自身先假定交替。hreal、hstage、hrow 指定了同一还原结果、层和原始行；存在这些对象由塔几何保证，不能把已命名的参数任意换掉。|
|4 `valid_tower_threefold_and_base_width`|让有分的条件恰为有界且本层宽≥3，对所有上述几何路径实际逐块判；空塔 730、合法一行 1,893、合法两行 5，三倍覆盖、首宽及乘方界均无违例。`Premises.lean` 另以内核验证两行真实规则塔的 ValidDecomp 及其 MinThree。|非空行若允许单段成块，原结论失败；无合法性时几何塔可任意选短块。全称 MinThree 比“仅被选块至少三段”强，是可复用规则级充分条件。该条是接通现有对数界的桥，不是把成核或进位界写成高度定义。|
|8 `stage_segment_eq_direct_coarsen`|独立模型比较底层 3,309、第一层 53,238、第二层 489,273 个段。另一套字段用主干真实 Stage.ascend 和 coarsen 对 131,985 个段比较，含底层及顶层，差异 0。|同区间才断言同段，含方向、价格凸包、来源凸包、入口和出口；证明字段按证明无关性。无需共端、来源连续、合法或规范。hseg 绑定段和下标，左右引用绑定原始边界；非法乱写 raw 的 Stage 不是此谓词的已实现层。|
|10 `local_canonical_restart_cuts_iff`|用主干 realize、DeterministicBlocks、顶层零起点检查作独立 Run 判读，遍历候选而非只比较两次贪心输出。五个规则档合计 103,853 次“候选为 Run”等价“等于 drop”比较，差异 0。9、27 段与两个 NoCap 正例另验。|共享原始坐标，重新从深度 0 运行，真正切出的非空后缀与空后缀均覆盖。输入是 Stage，不要求它能提升成 AltSeq。前提强弱及两个方向见下节。|

几何域：长度 0 至 5 穷尽三种独立字段和两种首方向；另取长度 8、9、10 的三条循环字段长样本。每个样本遍历所有两层以内、已实现、锚零的嵌套行，允许截尾和跨层重复。独立 Python 模型见 `geometry.py`；第二套实际 Lean 字段域为 0 至 5 段的三种字段、固定向上起笔，见 `Fields.lean`。空基底无已实现正深度层或有效段，故不能制造第 2b、8 条的正前提；单段、单块、空塔底层也按实际可成立的前件计。原稿四条的正前提见 `Premises.lean`、`Joined.lean` 和 `Restart.lean`，不是调用带 sorry 原结论来验证样本。

## 四、移位与在线语义

### 规则分类与双向命题

`DepthShiftRank` 比较重起规则 j 与原规则 k+j 在同一段列、局部历史、起止上的 Option 分数；`DepthShiftAgreement` 再比较 confirmed。二者都是自然的**接口相等**，都比“切点走法相同”强。给所有有值分数加 1 不改合法尾、最大尾或并列，Run 全同但 Rank 可不同；单独改确认布尔值根本不被 Run 读取。更弱且足够的是：只沿原后缀，对实际选行保持 DeterministicBlocks 为真，在末阶段保持零起点无尾。若要与单一输入无关，可量化上下文，要求空尾性、唯一胜者的尾相同，或者要求允许的确定行和终止判定相同；无需逐分相等，更不用读所有越界分数。

从 hc 和 hprefix 截得绝对深度 k 的后缀运行，用上述**单向**保持条件移为重起运行，即得到“rows 等于后缀 ⇒ Run”。“Run ⇒ rows 等于后缀”再用 Base:179 `run_unique`，不用反向评分一致，也不用规则级确定性。若已知该后缀是重起 Run，两方向都不再需要 hc、hprefix、hk 或全局 hshift。只知道另有某个重起 Run，无法凭运行唯一性把它指认为这个后缀；没有任何重起 Run 时正向蕴含还会空真。

在原签名中，hc 排除合法但未择优、提前停的塔；hprefix 钉住实际段列和原始坐标；hk 防止 take 饱和后仍用过大的 k 换规则。具体例：三段 [0,1,0,1]、`sameLevelRule 1 silentRule` 的空塔规范；若 k=1 超过塔高 0，则 take 仍是空，移后的目标 0 却有尾 3，两个方向都可错。`Premises.lean` 核对了原规范、评分移位和候选。无移位假设时，下面 9 段的两条不同运行也分别击破两个方向。hshift 不是每个给定输入的必要条件。原稿在 Stage 上重起且保留 raw，对于票面的**切点**移位足够；若使用新编号 [0,1,…]，须逐行经起始 stage.raw 映回，不可比较未转换的整数或把定理说成两个任意账本相等。

小域为 241 个字段组合（空列一次，1 至 4 段，每位置三种字段，两种首方向），穷尽深度 2 以内的所有原始子行及重起候选；另设前两层按单段走、其后静默的测试规则，强制命中非空后缀。

|规则|已验前缀|枚举后缀候选|正深度前缀|正深度原后缀仍有行|不合|
|:---|---:|---:|---:|---:|---:|
|默认 CarryNine|269|14845|28|0|0|
|NoCap|241|14761|0|0|0|
|SameLevel 0 委托 NoCap，随 k 平移|361|15121|120|0|0|
|SameLevel 1 委托默认 CarryNine，随 k 平移|269|14845|28|0|0|
|有限两层测试规则，按绝对深度重置|721|44281|480|240|0|

* 任意 CarryNine 参数，以及主干类型范围内的 NoCap：rank 和 confirmed 都不读深度。两条全称强版在 `IndependentChecks.lean` 用逐点 rfl 过内核。
* SameLevel：k≤d 时把目标改为 d-k，并把委托改为 `sub'(j)=sub(k+j)`；k>d 时重起规则静默。上述规则身份含确认标志，两种分支均以任意 Type 0 子规则过内核。只有委托在用到的层本已一致，才可原封不动地保留它。同一参数的规则不能一般地宣称不读层深。
* 9 段 0、1 交替：原 SameLevel 0 仅一行 [0,3,6,9]。k=1 时原后缀为空，原参数从 0 重起切 [0,9]，改静默后不切。27 段 0、1 交替：SameLevel 1 委托默认 CarryNine 给 [[0,9,18,27],[0,27]]。k=1 时原参数重起为空，目标改 0 后恢复 [0,27]。均用实际原始行和内核检查，不只比较候选数。
* **NoCap 的原后缀会有行。** `Joined.lean` 的 24 段严格交替共端折线，原规范塔是 [[0,4,9,14,18,23],[0,18]]。在第一层从 0 以本地坐标重起，行 [0,4] 以 raw 映回 [0,18]；下一层停止。该塔的规范、合法、非空后缀和重起均以 `decide +kernel` 同验，公理仅标准三项。折线由 `PriceSearch.lean` 固定种子搜索并经 `ShortPrice.lean` 缩短，不主张长度最小。`Lift.lean` 另有按三段一组构造的 21 段非共端字段例，首行 [0,3,6,9,12,15,18]，后缀 [[0,15]]，也过内核。两例说明此前的零是样本覆盖不足。

### 第 7 项应区分“确认了什么”与“右端属于谁”

**切点确认。** `BlockRule.confirmed` 是当前评分接口的标志；InterfaceLaws:56 的 LawStable 约束同层同上下文的前缀延拓。旧见证比较了上层 [0,9) 和下层**首**子块 [0,3)，不是同一个切点，故不能单凭这两次读取反驳“同一切点不早确认”。但改成同一右边界 9 后，反例依然成立：`IndependentChecks.lean` 对 0 至 9 段的共同前缀实算，上层标志前九次假、最后真；下层 [6,9) 在空到九段的所有前缀均未报确认，且整个深度 0 的标志按定义恒假。到九段时是满足接口律的局部规范塔。即使要求两次确认都在有限时刻发生，也有直接反例：TwoTimes.lean 只把低层确认延后到收到第 10 段，评分不变；接口五律已过内核。0 至 10 段的 11 个前缀逐一检查真实切点行均局部规范。对同一原始右边界 9，上层首次报真在第 9 段，下层首次报真在第 10 段。该例直接反驳“接口标志必须等待同端低层确认”。

`Chan.Defs.Path.Confirmed`（Path/History.lean:33）是另一件事：所有未来延拓上读数不变。`Limits.prefixOf` 给共同前缀时钟，`StageReader` 只绑规则和层深，任意两个 Reader 不自动来自同塔。固定每个历史上的同一塔快照、同一原始段序号，取“这一行含切点 j”为布尔读数，则**上层稳定存在推出下层稳定存在**：在每一个未来快照用相同的逐级包含即可。故沿同一原始历史，两级这种“已出现且不可撤销”的首次时刻若讨论，低层不会更晚。这里的“出现”不能去掉：稳定为假的上层不约束低层是否在变化。完整签名为追加二。若要指向同一笔真实交易而非同一原始段序号，还须给跨历史稳定的时间或来源键。这个结果不把规则标志偷换成 Confirmed。

`timing.py` 对深度 2 的完整二叉扩展树穷尽 3^7=2187 种截面标记，每节点容许 (下,上)=(0,0),(1,0),(1,1)，不预设沿时间单调。15309 次节点观察中有 3079 次上层稳定存在，均推出下层稳定存在。删去存在条件，有 1098 次反例。此为有限扩展树模型；全延拓结论的理由是对每个未来快照用同一包含式，而不是把深度 2 当作无限。

**区间套。** “每行各取最后完成块”不是“从一个父块逐次取它的最右孩子”。在草稿 12 段实例，父块 [0,9) 的末个孩子是 [6,9)，下层全行末块 [9,12) 已在父块之外。前者有一般正结论：父块 [a,b) 的右端 b 在每个更低行仍为切点，紧靠 b 左侧的块唯一且不能越过 a。追加三精确表述，489273 个父块和下行比较均成立。个别子块可以等于父块，不需要真包含。

主干**已经有区间套事件**：`Chan.Defs.Dynamics.NestedDivChain`（Divergence.lean:466）检查顶层背驰、内层跨度可观测、级别下降、闭来源跨度嵌套；不要求同右端。:481 的 Strict 版也不强制同尾。`ChanTest.Fm2556NestedAndLimitsWitnesses.wit_n1_true_n23_false_early_end` :181 直接区分“套”与“右端钉在当下”。本核验在该模块的七点历史上独立穷尽 0 至 6 的 28 个闭跨度、两层 784 对，只有外 [4,6] 配内 [4,5] 或 [5,6] 成立，钉当下者只有后一对（`Nested.lean`）。现成正定理 `Chan.Proofs.DivergenceLimitsNestedRightEnd.nested_n2_n3a_n3b_equiv` :447 和 `pinned_contains_now` :520 分别给右端条件等价、每层右端为当下。故不应登记为“没有区间套定义”。若要把这些**闭来源跨度**识别为**某一座 LevelTower 的半开原始块**，仍缺同一分析快照所出的跨度到该塔块的保序边界对应，以及选哪一个父块；observedSpan 还允许开放片段、基底 source 本身也不保证连续。不能凭层号或数字碰巧相等代替这座桥。

## 五、分解不变量与见证

对一座几何塔总成立的还有：每行有序且块内不重叠；覆盖的是从零到其末切点的前缀，允许余尾；各级已覆盖前缀不会向上扩大；有实块的地址向下连续，同一行越靠右的位置其已取到的块号不减（Cuts:577 `multiAddress_mono`）。对同一原始区间，价格和来源分别取凸包，入口、出口按两端，方向按块首，与分组无关。初始真实共端是能逐层传递的条件，不是任意输入的属性。对同一基底的任意两座合法塔，不能要求相同切点、行数、逐行块数、块号、完成前缀或严格交替。原稿的两棵满树中，位置 3 的地址是 [some 1,some 0] 和 [some 0,some 0]；第一层起笔分别为 [上,下,上] 和 [上,上,上]，均用内核复核。空塔与非空合法塔更直接区分高度及覆盖前缀。

八条见证均准确；下表区分每个声明实际证明的范围。

|见证|复核|
|:---|:---|
|`reported_prices_top_checks`|两处起点、现式空塔真、同一旧塔假。文档串没有声称排尽所有旧塔；该更强推论另用 BadTop 实例验过。|
|`confirmation_flag_not_inherited`|接口律、规范、两层首块的 flags 均确。首子块不是同右端，见同端 9 的独立测试。|
|`rightmost_completed_blocks_disjoint`|签名给规范和两对具体坐标；按左闭右开确实不相交，没提在线区间套事件。|
|`distinct_full_legal_trees`|同一个 12 段基底，两棵树的首行是 [0,3,6,12] 或 [0,4,8,12]，第二行都是 [0,12]，逐层满覆盖。接口五律成立，且界 10 在指定输入失败。不是两棵都规范。|
|`free_extension_no_uniform_bound`|固定 freeExtension，任意 bound 都可取长度 bound+4 的同值域段列，核延伸到全长。这里段列不必交替，恰是 CarryBoundedProp 的全称输入类型。freeExtension 只在含种子且界内且长度≥3时评分，序嵌入和镜像保持评分，确认恒假使稳定子句不触发。两条合读才是“同一无统一界规则有两棵满树”。不是“有界即排除合法多树”。|
|`fixed_singleton_unbounded`|规则和一段基底都固定，高度 n 的有限塔任意 n 都合法。rank 只许有界单段，违反 MinThree 和接口成核律（两条否定已独立过内核），其余边界、保序、镜像、稳定均不要求三段；确认恒假。不是一座无限塔。|
|`deterministic_without_local_existence`|上例每步唯一但可无限续行，在固定一段上不存在任何有限局部规范塔；不声称该规则满足全接口律。|
|`samelevel_unshifted_restart_changes_cuts`|9 段例上给原规范塔切点和塔顶两个深度的 ends，原签名只列首尾候选。完整重起行及 27 段的相反方向均已另算。|

`CheckWitness.log` 是同一份原文件追加八个 `#print axioms` 命令所得。八条均无 sorryAx 或自定义公理；三条仅 propext、Quot.sound，其余另有 Classical.choice。七步闸门未运行，本任务不作入库验收。

## 六、追加签名、环境与复现

四条原陈述无阻断，无替换或删除。建议按以下次序追加：无账本的几何衔接、稳定存在的跨层传递、锁定父块的最右后代唯一、空规范塔与所有合法塔均为空的等价。前三条分别回答第 2a、7a、7b 项；第四条记录此次核验最关键的“并存数为何必为零”。这四条是新的陈述草案，下一轮主控按冻结程序处理。修订文件 `Fm21StmtsRevised.lean` 保留原四条并追加四条，SHA-256：`c2d8c08eab6e3eed9cf5a5c4d31eb22b5d109707fa4951b889ae02e71df52998`。Lean 退出 0，仅八条预期 sorry 警告。原始八见证文件未改。以下抄出追加签名及辅助读数，与文件同一命名空间：

```lean
/-- 已实现层的块按原始坐标衔接，无须先构造分解账本。 -/
theorem realized_stage_seam
    {r : BlockRule.{u}} {base : AltSeq P} (t : LevelTower r .firstSegment base)
    {levels : List (Stage P × List Nat)} {top upper : Stage P} {k i : Nat}
    (hr : t.stages? = some (levels, top))
    (hs : (levels.map Prod.fst ++ [top])[k+1]? = some upper)
    (hi : i+1 < upper.items.length) :
    t.closingDir? (k+1) i = (upper.items[i+1]?).map (fun s => s.dir.flip) := by
  sorry

/-- 同一原始切点在某层存在，按所给快照读取；另一层不存在时返回假。 -/
def cutPresent {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    {baseOf : List P → AltSeq P} (snap : (h : List P) → LevelTower r dir (baseOf h))
    (k j : Nat) (h : List P) : Bool :=
  ((snap h).cuts[k]?).any (fun row => row.contains j)

/-- 就同一原始序号，若高层切点已经出现并在全部延拓中保持，低层也已出现且保持。 -/
theorem confirmed_present_cut_descends {r : BlockRule.{u}} {dir : CoarseDirPolicy}
    {baseOf : List P → AltSeq P} (snap : (h : List P) → LevelTower r dir (baseOf h))
    {lo hi j : Nat} (hle : lo ≤ hi) (h : List P)
    (hpos : cutPresent snap hi j h = true)
    (hstable : Chan.Defs.Path.Confirmed (cutPresent snap hi j) h) :
    cutPresent snap lo j h = true ∧ Chan.Defs.Path.Confirmed (cutPresent snap lo j) h := by
  sorry

/-- 锁定父块后，任一下层中恰有一个包含于父块且与之共享右边界的块。 -/
theorem parent_has_unique_rightmost_descendant {n : Nat} (part : NestedCuts n)
    {i k : Nat} {low high : CutChain n} (hlt : i < k)
    (hl : part.rows[i]? = some low) (hh : part.rows[k]? = some high)
    {b : Nat × Nat} (hb : b ∈ blocksOf high) :
    ∃! c : Nat × Nat, c ∈ blocksOf low ∧ b.1 ≤ c.1 ∧ c.2 = b.2 := by
  sorry

/-- 在固定的锚零塔语义中，空塔规范当且仅当同一输入没有非空合法塔。 -/
theorem empty_canonical_iff_all_valid_empty
    (r : BlockRule.{u}) (dir : CoarseDirPolicy) (base : AltSeq P) :
    IsLocalCanonical (emptyTower r dir base) = true ↔
      ∀ t : LevelTower r dir base, ValidDecomp t = true → t.cuts = [] := by
  sorry
```

开工 `df -h`：外置 AgentStorage 931 GiB、已用 903 GiB、可用 28 GiB；macOS 数据卷 926 GiB、已用 835 GiB、可用 46 GiB；Orb 根卷 116 G、已用 72 G、可用 45 G。工作目录为 Orb 原生 `/var/tmp/fm-pre-w4-cex-fm21`，仓库用 blob:none、no-checkout 克隆，在稀疏选择 formal_math 和 scripts 后检出钉选的 detached 基线。依赖从指定只读金源用 cp -a 复制到本检出 .lake/packages；packages 与 mathlib 的 realpath 均落在本任务内。用 fm_env.sh 找到 Lean 4.36.0 aarch64。普通构建只新增所需 Chan 模块，无 Mathlib 重编译。共享主检出没有写入、fetch 或新建工作树。

复现时把原两份 Lean 输入放在任务目录，先以本目录 `build.sh`、`extra-build.sh` 构建，`modules.sh` 为独立实例提供原件导入路径。`run.sh` 从任务的 formal_math 调用 lake env lean，传入探针的绝对路径。计数用 Count.lean、geometry.py、Fields.lean、Restart.lean、Nested.lean、timing.py；具体内核见证用 IndependentChecks.lean、Premises.lean、TwoTimes.lean、Address.lean、Lift.lean、Joined.lean。make-probes.py 按顺序生成战术和见证审计输入，checks.sh 记录返回码。完整候选行、源声明摘录及诊断均在同目录。
