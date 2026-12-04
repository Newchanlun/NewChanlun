# #2296：规范塔存在性与无上限上层扫描

## 结论

默认九段规则在任意层、任意段列、任意逆序历史上确实有唯一占优块尾（有尾时）。`noCapRule` 同样成立；`sameLevelRule` 继承子规则的这一性质。但三者都有**没有局部规范塔**的交替共端输入：最短见证分别为 7、7、4 段。失败发生在塔顶：零起点无尾，非零起点有尾；不是并列。

**G1、修正后的 G2、G3 均已由 Lean 内核证明。** 已有塔的切点唯一不需规则级确定性；固定输入的充要条件是存在一条有限、逐层可还原、最终全起点穷尽的贪心轨迹。对所有输入的充分条件是规则级确定性、零起点穷尽蕴含全起点穷尽，以及合法块至少三段。没有用全局偏好、在线确认或价格极值在块两端的假设。

第 7 项三处全是 NEW4 **非第三类、由扩展单独闭合**的分支问题。该分支在交替共端层不可达，但一般段列上三处都有最短反例（9、7、7 段），且会改变真正的在线块尾。建议把“有塔时唯一”与“哪些输入有塔”分开登记；保留原顶层检查作为基准，三个扩展修法分别审，不因其中一项成立便一起改。

## 1．把三个猜想写成与 NEW4 相同的命题

**陈述。** 固定 `base : AltSeq P`、规则和粗化方向。每层从局部位置 0 开始。在局部切点表 `c` 的第 `p` 个位置 `i`，用 `(c.take p).reverse` 作为 `past`；不含当前位置，不是原始坐标，不跨层。对 `r.ends k xs past i` 过滤 `preferred` 后投影块尾：恰为 `[j]` 才能走一步，原始 `ends=[]` 才能停。最后切点后的未覆盖尾部允许存在。未能唯一占优时不选一个代表，也不当成停机。

- **G1：** 每座局部规范塔还原出的每一行都是这条路径；两座这样的塔必 `sameCuts`。即使不可达上下文有并列也不妨碍本结论。
- **G2：** 对给定原坐标行表 `cuts`，有局部规范塔恰取这些行，当且仅当存在一条**有限**的上述轨迹。每个非顶层须有至少一条边（至少两个局部切点）；用 `stage.raw[local]` 提升到原坐标后才能调用 `Stage.ascend`。仅有 `[0]` 时不保存行、不升层；顶层用已保存行数 `k`、空 `past`，对所有 `i < top.items.length` 查无尾。界外起点因 `ends` 的定义恒空。不能只要求每层内都停：若任意规则一律准许单段分块，单段输入可原样升层无穷次。
- **G3：** `DeterministicRule r`，加对该价格类型所有层和一般段列的 `ends k xs [] 0=[] → ∀ i, ends k xs [] i=[]`，加 `rank ... i j=some sc → i+3≤j`，足以对每个底层输入给出一座有唯一切点的局部规范塔。`ends` 本身已过滤出界或空边，合法块边界律不必另作假设；三段下界是这里使用的充分条件，不声称必要。塔里保留的行非空、严格递增、有界、锚定零、逐级嵌套，实际粗化取得原块凸包并使用原方向策略。

**证据。** `Greedy.lean` 的 `Walk`、`Trace`、`lift_row`、`pack_trace` 与 `g2` 顺着 `DeterministicBlocks`、`Stage.ascend`、`realize` 构造真实 `LevelTower`。这里的“贪心”是可能失败的选择关系，不是预设对任意规则都终止的总函数。`ValidDecomp` 只检查已选边有 rank；`rank_valid` 从规范行推出该检查。`DecompExistsSpec` 要求的是合法塔及零起点有边时的非空首块，不要求唯一占优、逐层走尽或顶层全空。`CanonicalUniqueSpec` 接受调用者的规范、以 `InterfaceLaws` 为前件；这里仅取局部规范。单个无塔反例若要否定某个具体 `CanonicalUniqueSpec`，仍须证明该规则的接口前件，且 `extractBase` 的像包含反例。

**未完成。** 不涉及任意全局偏好或交易确认的唯一性。

## 2．Lean 原型与反例

**陈述及证据。** 以下都是内核定理，不是计数外推。

- `PreTower.sameCuts_of_local`（Greedy:196）证明 G1：给定相同历史，下一尾列表不可能同时等于两个不同单元素表；原坐标行由同一 Stage 的局部位置唯一反解；顶层不能与非空首行同时成立。
- `PreTower.g2`（Greedy:454）对**每个**候选行表证明双向等价。反向从轨迹构造 `CutChain`、`NestedCuts`、`anchored`、`realized`、合法性和局部规范性，不假设“已经有塔”。
- `PreTower.g3`（Greedy:384）、`PreTower.localSpec`（:476）证明 G3。层内以 `xs.length-i` 递减；若该行有 m 条边，`walk_size` 给出 `3m≤xs.length`，上层恰有 m 段，故纵向也终止。顶层穷尽只在零起点无可走边时使用。`min3_of_laws` 从原接口律提取三段界。
- `PreTower.carry_det`（Rules:218）确证默认九段满足**规则级**唯一占优。普通零分尾不能有两个：同一首核若能延伸到较晚边界，就不能在更早边界因下一段不触核而停；九段封顶同理。只要有升级，最早升级独得 2 分，后续 1 分均非最大。`nocap_det`（:62）由单值在线事件给出；`sameLevel_det`（:250）对任意目标深度从子规则确定性推出组合规则确定性。
- `missing_C`、`missing_N`、`missing_S`（Rules:272–277）分别证明下表三个底层反例上 `¬ Nonempty (LocalCanonicalDecomp …)`，不限粗化方向。默认规则和无上限规则虽都搜索首核，也都不满足 G3 的全称顶层蕴含。前导搜索不会跳过一个**已成核但不闭块**的早期核。

**未完成。** 没有尝试证明三条规则的完整五项 `InterfaceLaws`。本节定理不依赖这些实例；无条件的“任意输入总有塔”已有反例。

## 3．交替共端底层：两份完整普查

**陈述。** Z4、Z5 分别是价位 0..4、0..5 的全部 3..10 段严格方向交替、端点相接折线。相邻价必须不同；两个初始方向均计。按有序输入计数，不除镜像。S0、S1 表示目标深度 0、1；括号内为子规则。下表把第 4 节的一般段列 U 并列，便于直接比较。

| 规则 | Z4 有塔／无塔 | Z5 有塔／无塔 | U 有塔／无塔 |
|---|---:|---:|---:|
| C 默认九段 | 427,924／960 | 3,515,694／7,200 | 348,316／1,188 |
| N 无上限 | 407,744／21,140 | 3,303,440／219,454 | 335,085／14,419 |
| S0(C) | 414,246／14,638 | 3,354,708／168,186 | 173,908／175,596 |
| S0(N) | 414,246／14,638 | 3,354,708／168,186 | 173,908／175,596 |
| S1(C) | 427,924／960 | 3,515,694／7,200 | 348,316／1,188 |
| S1(N) | 407,744／21,140 | 3,303,440／219,454 | 335,085／14,419 |
| 每行总输入 | **428,884** | **3,522,894** | **349,504** |

每个“无塔”数都等于“顶层非零起点有尾”数；每个格子的“占优并列”和“其他”均为 0。对初始段列另扫全部起点：C、N、S 目标层的并列仍全为 0；零起点无尾而别处有尾的条数正好是表中 C、N、S0 对应的无塔数。

**证据：最短见证。** U 的字母见第 4 节；`ends` 输出为（局部尾，分数）。

- Z4、Z5 最短：C／S1(C) 为 `0→2→0→3→2→3→0→1`，N／S1(N) 为 `0→1→0→3→2→3→0→1`，S0(C/N) 为 `1→0→3→2→3`。全是 `k=0, rows=[], 局部尝试=[0], ends(0)=[]`；依次 `ends(1)=[(6,0)]、[(6,0)]、[(4,0)]`。
- U 最短：C／S1(C) 为 `WWWLM`，N／S1(N) 为 `WWWMWL`，S0(C/N) 为 `LWMW`。同样 `rows=[], 局部尝试=[0], ends(0)=[]`；依次 `ends(1)=[(4,0)]、[(5,0)]、[(4,0)]`。U 从一般 Stage 起算，所列“行”是该 Stage 之后的原坐标行，不把非交替列表冒充底层 AltSeq。

C 的七段例中，零起点首核 [0,2] 一直触核至末，未满九段；换起点 1，首核 [2,2] 在位置 6 首次不再延伸。N 的七段例中，从 0 先找出的核没有正式闭合；从 1 搜出的首核在 2，位置 5 向下越核，6 回试，得到尾 6。较小价域也足以否掉全称命题。

**未完成。** 域外的无塔频率不作估计；穷举最短的称谓限于所列域，另有结构下界时单列。

## 4．一般上层段列：不先假定能由交替底层产生

**陈述。** U 是四字母表上全部长 3..9 的段列，共 349,504。W=↓[0,2]，L=↑[0,0]，M=↑[1,1]，H=↑[2,2]；方向是 `Seg.dir`，不按区间宽度倒推。每个位置独立选择任一字母，来源跨度 [i,i+1]。不筛交替、不筛共端，也不以“能否从某个底层粗化得到”删输入。从给定 Stage 与基准深度 0 开始，普查后继轨迹；若给定 Stage 直接放在目标深度 1，则应用 S0 的目标层读数，而非先走一次子规则。

**证据。** 见第 3 节 U 栏。并列不会因放宽方向而增加（已证）。顶层失穷尽的比例并不统一上升：对比 Z4 与 U，C 为 0.22% 与 0.34%，N 为 4.93% 与 4.13%，S0 为 3.41% 与 50.24%。这些是两个不同有限域的占比，不是方向的因果效应。所列 U 最短反例均以 NEW4 的段结构求值；第 6 节还对三例作了全非零宽区间复核。

**未完成。** U 不是所有价格及方向的穷举，也不是某一市场的可达分布；第 5 节另给了经真实底层粗化的目标层反例。

## 5．同级别规则：吸收前导段和放宽顶层是两种修改

**陈述。** 基准目标层只接受 `i→i+3`，且三段窗须从 i 起成核。修法一选 `s=firstSeedFrom xs i`，有核就把从 i 到 `s+3` 整块接入，含前导段；若生产采用，需要同步 `sameLevelRule` 的 rank、confirmed，检验改后的接口。修法二保持所有块不动，只改 `IsLocalCanonical` 顶层最后一项：顶层尚未保存任何行，局部尝试表只有 `[0]`，“最后切点”就是**该层位置 0**，不是下层最后一个原始坐标。已完成行的末端依旧按完整逆序历史检查。若只对目标层作修法二，以下 S1 在基准域的恢复数会是 0，不是表中全局放宽的结果。

| 规则及修法 | Z4 改塔／恢复 | Z5 改塔／恢复 | U 改塔／恢复 |
|---|---:|---:|---:|
| S0(C/N)，搜索前导段 | 24,396／14,638 | 282,582／168,186 | 213,876／175,596 |
| S0(C/N)，只查顶层零起点 | 14,638／14,638 | 168,186／168,186 | 175,596／175,596 |
| S1(C)，搜索前导段 | 0／0 | 0／0 | 0／0 |
| S1(N)，搜索前导段 | 0／0 | 0／0 | 0／0 |
| S1(C)，只查顶层零起点 | 960／960 | 7,200／7,200 | 1,188／1,188 |
| S1(N)，只查顶层零起点 | 21,140／21,140 | 219,454／219,454 | 14,419／14,419 |

这里“改塔”比较规范塔的可选切点表：无塔→有塔、有塔→无塔、两座有塔而切点不同都计；两侧都无塔不计。“恢复”仅指无塔→有塔。本表没有有塔→无塔。搜索前导段在目标层任一起点改变 `ends` 的输入数，Z4／Z5／U 为 **52,000／601,538／235,788**；只改顶层检查在三个域改变块尾的条数全为 **0**。

**证据：两种修改在同一条价格链上给出不同塔。** 四段最短例 `1→0→3→2→3` 原来无塔；搜前导段给出 `[[0,4]]`，只改顶层则给出空塔 `[]`。S1 的基准普查里，原层最多生出三段，而首个非零起点成三段窗至少要四段；所以 S1(C/N) 的失败均在委托层，不是目标层侥幸没有被采到。扩展见证不混入普查：

- 真正到达深度 1 的 C 见证（13 段）：`13→17→14→27→18→20→0→1→0→10→6→15→1→2`；底行 `[0,3,6,9,12]`，目标层 `ends(0)=[], ends(1)=[(4,0)]`。搜前导段会加原坐标行 `[0,12]`；只改顶层检查则保留底行，不加行。
- 真正到达深度 1 的 N 见证（17 段）：`40→50→42→48→32→36→33→35→24→29→25→28→16→20→17→27→8→12`；底行 `[0,4,8,12,16]`，目标层 `ends(0)=[], ends(1)=[(4,0)]`。两修法分别加 `[0,16]` 或不加行。

这两例的底行已由 NEW4 的 `DeterministicBlocks`、`Stage.ascend` 核对。下界：目标层至少四个底块；C 若总长仅 12，只能四块各 3 段，而最后一个普通三段块没有下一段供脱核（九段、双枢两条也不能在三段时闭合）。N 在交替共端底层只有第三类闭合；跳空段若上离且与上离同向，前一段必向下，其终值是最低点但该段还触核，不可能衔接到整段高于核的跳空上离；下离对偶。故只能在最后触核的离开段后切：离开至少是成核后第四段，每块至少四段，最后一块还需一段回试，所以至少 17 段。13、17 均达到对应下界。这两条长度下界是几何推导，见证是 Lean 求值。

**未完成／取舍。** 不改定义。如果要保留“塔顶任何位置均不能再成块”，我倾向只把前导搜索作为同级别规则的**新语义候选**；它也会改变原本已有塔的切点。只查零起点会令存在性更容易，但允许仍有三段枢的输入以空塔收尾，不能再把这样的塔顶称作全层穷尽。

## 6．无上限的三处失配：几何命中与在线块尾分开计

**陈述。** 严格沿旧证据 Prop1、3、7 的域：只计 NEW4 F 档 `.viaExpand`，不把第三类分支返回值的布尔扩展标志当成扩展单独闭合。对每个起点 i 用 `firstSeedFrom xs i`；离线取完整输入的首个命中，在线取最早成功前缀的首个命中。每条输入每类只记一次，“任一 i”包括不可由该行零起点到达的起点；发生数不是命中位置数，三类可能重叠。

- A 严版指 `k=z.stop` 且错过**完整、与后枢不重叠**的 `[k,k+3)`，即该窗存在且 `k+3≤n`，其中 `n=firstSeedFrom xs (k+1)`。仅把搜索起点加一，有重叠窗被掠过，不自动算作跳过一座完整中间枢。
- B 对同一最大延伸前枢，比较扩展闭合的 k 和 `z.departureIndex? .up xs <|> z.departureIndex? .down xs`。默认途径二还要在截止 j 的前缀试多个前枢长度；同锚问题不是两条规则整体 rank 应相同。
- C 以 `back.dir.flip` 定离开侧，以 `relPos z.zZone next.zZone` 定后枢侧。遍历首后枢的合法延伸后仍没有同侧扩展才算。

| 问题／单独候选 | Z4、Z5 次数及差分 | U 离线／在线命中 | U 改块尾／改塔 | U 恢复／失塔 |
|---|---:|---:|---:|---:|
| A 拒绝跳过完整中间枢 | 全 0 | 48／48 | 48／48 | 0／14 |
| B 要求与途径二同锚 | 全 0 | 12,794／12,794 | 12,794／11,985 | 1,171／1,567 |
| C 要求后枢与离开同侧 | 全 0 | 3,300／3,300 | 3,207／2,856 | 497／459 |

**证据：最短见证及两种口径。**

- A：`WWLMWMHWW`，9 段。原 `seed=0, k=stop=3`，`window[3,6)` 成枢，`firstSeedFrom(4)=6`。原离线输出 `some(3,true)`，在线块尾 `3`；拒绝跨过该完整中间枢后在线为 `none`。
- B：`WWLMWWM`，7 段。原 `k=stop=3`，后枢起点 `4`，离线 `some(3,true)`，在线块尾 `3`；同一前枢的上下两个 `departureIndex?` 都为 `none`，默认路径不能给出锚 `3`；要求同锚后在线为 `none`。
- C：`WWMWHWW`，7 段。`stop=4, k=3`，回试起笔推出离开向下，后枢自 `4` 起却是 `expansionUp`。不限侧的离线输出 `some(4,true)`，在线块尾 `4`；要求同侧后在线为 `none`。

三例以原 `earlyTimingPullback` 试所有 j 的命中列表均为 `[]`。把所有价格区间 `[l,h]` 换成 `[2l,2h+1]`（四个字母都变成正宽段，方向不变），三例的上述输出逐项相同，见 `witnesses.log`。一般长度下界：扩展离开要求 `k≥seed+3`，后枢至少三段且 `n≥k+1`，所以 B、C 至少 7 段；A 还要求 `n≥k+3`，故至少 9 段。底层不可达的全称依据是已有 Lean 定理 `expandB_unreachable_on_zigzag` 与 NEW4=乙的定义核对（原摘录在附录），两个底层域又独立得到全零。

**未完成。** 没有把上面三个一般段列见证都声称为由某条底层价格链和生产规则实际到达的上层；这比一般段列上的问题更强。

## 7．只读测算候选修法与锁影响

**陈述。** 三个候选各自只给 `firstBreakOrExpand?` 的非第三类扩展分支添一道门，分别否决第 6 节的 A、B、C；保留首核、首命中、逐前缀在线扫描、第三类分支及其扩展标志。这不是把 `firstSeedFrom(k+1)` 一概改为 `firstSeedFrom(k)`，也不是把 `hasExpansionAfter` 的所有调用都改成同侧。选这三项是为单独测量问题本身。

**证据。** 差分见第 6 节表。改块尾比较原输入上所有起点的在线 `ends`，改塔比较从起点 0 递归升层的可选切点表。只收紧一条闭合分支也可能**恢复**规范塔：原来只在非零起点的孤立边若被消掉，空塔又符合原顶层全查。反过来，删掉零起点边而别处仍能闭合，就会失塔。三修法不触 G1/G2/G3 的判据或证明，候选的 N 仍用单值在线事件定尾；N 的七段底层反例不变，故哪项都不能给 N 带来无条件存在性。

**受锁声明。** A：在 `firstBreakOrExpand?` 内检查完整中间枢；B：同一定义内调用既有 `departureIndex?` 检查相等；C：同一定义内按侧筛选后枢关系。按这种具体改法，三者直接改的现有受锁业务声明都只是 `Chan.Defs.Level.firstBreakOrExpand?`（Level/CarryNine:85，含其编译生成辅助项可能的变化）。若 C 抽出新具名谓词，该新增 `Chan.Defs` 声明也进锁；不需要修改既有 `hasExpansionAfter`，否则会同时改动第三类分支的布尔标志，已不是本次读数的候选。共同的行为传播为 `firstOnlineBreakOrExpand? → completesUncapped → noCapRule.rank/confirmed → ends/规范塔`，不是声称调用方的源码锁摘要都改变。默认 C 的 `earlyTimingPullback`、`carryClass`、`carryScore` 不走这条调用链。S0 不委托，S1(N) 委托时受影响。第 5 节的两种修改则分别直接改 `sameLevelRule` 与 `IsLocalCanonical`。

**未完成／取舍。** 以上都是独立候选，没有改锁、导出新锁、组合实施或作教义裁定。若要先裁一项，我建议先审 B：它在 U 上改变 12,794 条输入的在线块尾，且要求已能定位正式第三类离开，与“允许仅由扩展闭合”的用途有直接冲突；不是一个无代价的索引修补。

## 复现、对拍和摘要

开工 `df -h /Volumes/AgentStorage`：16 GiB 可用。复制原件为本目录的 NEW4；只读使用与其 `Chan/Defs` 按文件无差异的 `2296-source-review-new4/work_NEW4` 的预编译业务模块与原 .lake/packages 指向的 Mathlib。使用 Lean 4.36.0 原工具链，私有编译输出只在 `private-lib/`。没有调用 Lake 更新或重建依赖。运行：

```sh
cd /Volumes/AgentStorage/fm/tmp/fm-pre-canonical-tower
bash verify.sh
shasum -a 256 -c SHA256SUMS
```

`verify.sh` 为从源重建入口；第二条可单独用来检查交付快照。完整日志 `build.log`、`oracle.log`、`witnesses.log`、`zig4.log`、`zig5.log`、`upper.log`。无自定义公理、占位证明或 native_decide；公理输出仅含 propext、Quot.sound、Classical.choice 的子集。

C++ 普查独立实现原窗口、固定核延伸、Z 段外缘、两个允许的离开位、先定几何再过时序门、逐前缀首命中、九段与途径二打分。coarsen 保留起笔方向及整块凸包；压缩掉来源字段仅因这三条规则都不读来源。以固定种子向另一侧喂入 1,006 条去重输入（交替共端、独立方向/区间、U、最短见证，含至 12 段的样例）。`Oracle.lean` **直接调用 NEW4** 的原 `ends/rank/preferred`、`Stage.ascend`、`DeterministicBlocks`，逐输入比较全部起点的九段完整分数行、N 和目标层块尾、三候选在线块尾、离线/在线分支掩码及六种组合的塔状态和逐行原坐标。N 的诊断扫描器还和原 N 在线块尾逐起点对拍。两侧输出逐字段相等；不是仅比一个总数。该样本对拍是引用大域 C++ 读数的依据，不当成两个实现的全称等价证明。

NEW4 原件及副本两份 `Chan/Defs` 的 **27 个文件**分别按 `shasum -a 256` 排序，`defs-original.sha256` 和 `defs-copy.sha256` 的 diff 为空（`defs-diff.log`）。新增文件的逐文件 SHA-256 见同目录 `SHA256SUMS`（含本报告，清单自身除外）。

## 已有证据逐字摘录（原路径、原行号）

指定的 FINDINGS 和 NEW4 REVIEW 均未直接断言“两条全称结论”。FINDINGS 报告实例、目标层边形和覆盖；NEW4 REVIEW 核对扫描器与旧证明的关系。指出同级别的**具体无塔反例**、区分它与“首窗不成核必无塔”的，是另两份旧材料；默认九段规则级确定性在 s7:272 明写未裁。本报告把直接来源和邻近证据分开列，保留旧材料当时的措辞，条件更正见第 1 节。

**`/Volumes/AgentStorage/fm/tmp/2296-expand-branch-proof/REPORT.md:98–104`**

~~~~text
## 五、结论

1. **三者均不满足一般 `List (Seg P)` 上的全部命题。** 在无限制段列上，即使最严的乙仍在三处失败：`Prop1_ConsecutiveCenters` 严版（`k = z.stop` 时 `firstSeedFrom xs (k + 1)` 跳过以离开段起步的中枢 `[z.stop, z.stop + 3)`）、`Prop3_SameAnchor`（非交替折线或非共端 `AltSeq` 上存在非三类越核扩展，`departureIndex? = none`）、`Prop7_SameSideExpansion`（`hasExpansionAfter` 未限同侧）。
2. **三者优劣清晰分层：乙严格优于甲，甲严格优于现状。**
   - **区分「甲、乙」与「现状」的命题**：命题 2（`Prop2_FirstDeparture`）与命题 1 离段后版（`Prop1b_NoMidStrictlyAfterStop`）。现状因不限 `k ≤ z.stop` 会扫越回核中枢，导致上一轮全部 92 例切点后移及 `D1_strictAlt`；甲、乙均彻底消除切点后移。
   - **区分「乙」与「甲」的命题**：命题 6（`Prop6_FiveSegBound`）及塔底 `Zigzag` 上的命题 1/3/7。在塔底 `Zigzag` 上，定理 `expandB_unreachable_on_zigzag` 证明乙的 `.viaExpand` 分支完全不可达，从而乙满足全部七条命题（F 档退化为 T 档，封死 R1 禁掉的四段旁路，域 A 共 768 例），而甲在 `k = z.stop - 1 = 2` 仍对四段旁路放行（域 A 与现状零差异），且在域 B 有 700 例（如 `0→2→3→1→0→1→0`）被乙从 `k = 2` 伪扩展还原为 `k = 3` 跳空三卖。
   - **无法区分三者的命题**：命题 4（`Prop4_OnlineMonotone`）与命题 5（`Prop5_TwoTierOrder`），三者均为一般定理；一般段列上的命题 1 严版、命题 3、命题 7，三者皆假。
~~~~

**`/Volumes/AgentStorage/fm/tmp/w2-math-explore/FINDINGS.md:27–29`**

~~~~text
| L2 更高一级 | 两者均可达 | 各 831 根，两种报价解析成完全相同的底列。完整默认 `CarryNine` 塔同时通过 `ValidDecomp` 和 `IsLocalCanonical`，L2 出现分歧。另有双层三段规则下各块均已确认的见证 |

831 根的[默认塔构造](work/DefaultTower.lean)以 **0,3,…,66** 为第一行，**0,9,18,45,54,63** 为第二行，**0,45** 为第三行。L2 五段上的 F0 为真、F1 为假。逐层占优、尾部穷尽、最高层不能再成块，均由原 `IsLocalCanonical` 检查；这不是任选一组合法切点的结果。[两份原始输入、逐项底列等式和完整规范塔证书](work/RealDefault.lean)。规范性与“所有边已在线确认”在 NEW2 里仍是两件事。另一个 759 根的实例只证明默认语言的合法可达；双层三段见证则检查每条边已确认，不把第 38 课的横向操作政策改成纵向规则。[其他默认见证](work/MainTower.lean)；[三段参数化见证](work/TowerCheck.lean)。
~~~~

**`/Volumes/AgentStorage/fm/tmp/w2-math-explore/FINDINGS.md:39–39`**

~~~~text
[Related](work/Reassoc.lean)把两种读法放在同一底层段列上，要求各自满足原 `ValidDecomp` 并覆盖到同一个底层右边界。它允许显式比较两种规则，不宣称同一固定同级规则不唯一。二叉括号树则只改变结合顺序，不改变叶子的取值、顺序或区间。两类变化必须分开。
~~~~

**`/Volumes/AgentStorage/fm/tmp/w2-math-explore/FINDINGS.md:77–80`**

~~~~text
| SameLevel 目标层 | 合法边只能从 i 到 i+3。固定零起点后，任意其他合法链都是穷尽链的前缀；在**自己的块语言**中没有中途选错造成的覆盖损失。但例如 [0,1,0,1,0,1]，同级规则只能覆盖到 3，离线宽松完美块可覆盖到 5。 |
| 默认 CarryNine | “合法”不等于“已确认”。[0,4,1,6,5] 从 0 只有普通边 0 到 3，rank 为 0；从 3 无后继。从 0 可离线覆盖 3，但此时没有一条从 0 出发的已确认边。该例说明具体偏差，并不把它推广成默认九段规则的最坏比率。 |

[接口定理及两组实例](work/Contracts.lean)直接从给定的 `InterfaceLaws` 提取“已确认的同一块在前缀延拓后仍确认、分数不变、仍占优”。`IsGlobalCanonicalBy` 本身接受任意满足律的偏好，并不自带“覆盖”含义。本实验取合法的严格偏好：**首层末切点越晚越优，空首层记 0**。已证明这时全局规范恰是合法且覆盖不短于任何合法塔。在一个具体的共端输入上，[actualGlobal 与 notGlobalShort](work/CanonicalExample.lean)直接构造真实的 `LevelTower`：整段塔满足 `IsGlobalCanonicalBy`，短切塔合法却不满足；该输入的全部 64 对候选边都与原 `perfectKind` 对拍相同。未假设 SameLevel 或 CarryNine 已有包揽全部参数的五条接口律证明。
~~~~

**`/Volumes/AgentStorage/fm/tmp/2296-source-review-new4/REVIEW.md:125–130`**

~~~~text
1. **第 1 项（架构不改）**：一致。塔底仍为 `AltSeq`（`Level/Tower.lean:43`），上层为 `List (Seg P)`（`Level/Tower.lean:15`、`Level/Rule.lean:38,106`），级别规则为 `BlockRule` 参数，基底 `Base/Instance.lean` 保持既有四项且字节未动。
2. **第 2 项（正式第三类事件取 `Center.thirdAt`，固定首对另名作对照）**：一致。`Center/Center.lean:134-139` 的 `firstShapeIndex?` 与 `thirdAt` 与裁定原文逐字相同；全包 grep 证实 `thirdShapeAt` 仅被 `firstShapeIndex?` 调用，无失败接手链；`F1` 暂不在业务模块内按题面不计问题。
3. **第 3 项（在线确认与离线全局偏好分离）**：一致。在线确认仍由 `BlockRule.confirmed` 承载；`Level/Canonical.lean:71-90` 写明全局偏好不产生确认也不修订已确认切点；`[099:26]` 结合律最完美形态一句已从 `IsLocalCanonical`、`BlockRule.ends`、`BlockRule.preferred` 删除，全包其余模块零残留。
4. **第 4 项（不设重组后极值在两端的公理）**：一致。`BlockRule.coarsen`（`Level/Rule.lean:46-54`）保持取整块凸包，全包无要求块极值在两端的公理或约束。
5. **第 5 项（原文中枢破坏点由同侧结构事件承载）**：一致。`Center.lean:137` 明确 `thirdAt` 为正式第三类事件与中枢破坏判据；`isThirdBuy`、`isThirdSell` 定义体不变；`thirdGeometry` 与 `thirdPoint` 与裁定第五项定理所绑定的版本一致。
6. **文档串与定义体一致性**：`NEW4` 已将 `Level/TrendType.lean:40` 与 `Dynamics/Divergence.lean:97` 的「整个波动区间」改为「教义外缘」，并在 `Level/CarryNine.lean:84` 补注扩展分支 `k ≤ z.stop` 与 `z.start + 3 ≤ k`。逐条核对全部 8 个改动文件的声明文档串，未发现与定义体相抵触之处。
~~~~

**`/Volumes/AgentStorage/fm/tmp/2296-source-review-new4/REVIEW.md:139–144`**

~~~~text
   - 直接在 `work_NEW4` 上编译原文件时，唯一报错即 `firstBreakOrExpand_eq_scanHit`（第 297 行）与依赖它的 `prop5_S0`，原因正是 `NEW4` 的 `firstBreakOrExpand?` 已升级为方案乙而非 `S0`。
   - 在 `work_NEW4` 上已用 Lean 内核以 `rfl` 证明 `@Chan.Defs.Level.firstBreakOrExpand? P _ = @proofB P _`（`CarryNine.lean:85-105` 与 `ExpandBranchProof.lean:35-53` 除去名称与注释逐字相同），证实 `NEW4` 扫描器与证明文件里的乙是同一个定义。
2. **六条目标定理陈述审读**：
   - **`prop2_B`（`Prop2_FirstDeparture scanHitB?`，行 144 至 148、619 至 624）**：断言扩展分支命中时 `hit.k ≤ hit.z.stop ∧ ∀ j s, hit.z.stop ≤ j → j < hit.k → xs[j]? = some s → ¬ hit.z.extendsWith s`。确实表达了扩展分支不越过最大延伸中枢首次脱核位置 `z.stop`、不会扫越后续回核再离。须附注两点限定：一是前半句 `hit.k ≤ hit.z.stop` 已使后半句量词区间为空（该后半句是为统一对比 `S0` 而设）；二是在非交替或非共端上层段列上，它不排除 `k = z.stop - 1` 曾越核未成扩展而由 `k = z.stop` 触发扩展的情形（交替共端折线上由 `expandB_unreachable_on_zigzag` 已不可能发生）。
   - **`prop6_B`（`Prop6_FiveSegBound scanHitB?`，行 174 至 176、627 至 631）**：断言扩展分支命中时 `hit.z.start + 3 ≤ hit.k`。与 `thirdAt` 的五段时序门相同，结合 `scanStep` 必读取 `xs[k]?` 与 `xs[k+1]?`，确实表达离开段至少为成核后第四段、离开加回试至少五段。
   - **`expandB_unreachable_on_zigzag`（行 634 至 755）**：在 `Alternating xs`（相邻段方向严格交替）与 `Joined xs`（相邻段满足 `a.zigEnd = b.zigStart`，与 `Alt/Zigzag.lean` 一致）前提下，证明 `scanHitB? xs seed false = some hit → hit.branch ≠ .viaExpand`。前提无退化，准确表达「交替且共端的段列上扩展分支不可达」。
~~~~

**`/Volumes/AgentStorage/fm/tmp/2296-ruling-review-r2/REVIEW.md:83–83`**

~~~~text
§10 第 455 行「`sameLevelRule` 在首段不成核输入上没有规范塔」被 X7 反驳。`5,6,0,2` 的零起点无尾，后面也无尾，空塔合法且局部规范；V7-4 多接一个 1，后面才首次有尾，空塔不规范。后一具体反例、规范塔存在需要什么条件、是否改变规则，可以留 W4，与 R8 不矛盾。第 454 行 `noCapRule` 在指定四段突破上不闭块也可留 W4，它是独立对照规则，且 F 档仍可能在后续由扩展闭合。第 458 行「B-17 的三个前件」按第 5 项为四个。第 456、457、459 至 462 行其余事项有相应的模型选择、旧理由、样例或既定去向，没有发现仅因后置就使声明不成立的另一项。
~~~~

**`/Volumes/AgentStorage/fm/tmp/2296-ruling-review-r2/repo/evidence/2296-ruling-r2/w2-2296-ruling-r2.md:186–190`**

~~~~text
**裁定。** `DecompExistsSpec` 改为：仍要求 `ValidDecomp`；当 `rule.ends 0 xs [] 0` 非空时，塔的首行必须以 0 起、给出一个合法首块，且 `rank` 有值；起点不可成块时仍允许空塔。`InterfaceLaws rule` 这个前件拿掉，因为从非空的 `ends` 可以直接构造首行，用不到接口律（独审：本项 PASS，并确认 `rank` 有值一项是冗余合取）。`CanonicalUniqueSpec` 不改。

求值：底层三段 `[0,2]`、同级别规则下，空塔不再合格，首行 `[0,3]` 的单层塔合格；同一输入在默认九段规则下首块不可成，空塔仍合格。

**不推出的事。** 新式不推出规范塔存在。同级别规则 `sameLevelRule 0 noCapRule` 在折线 5→6→0→2→1 上，起点 0 没有合法块尾，起点 1 有，于是非空塔无法从 0 起步，空塔又因最高层在起点 1 尚可成块而不规范，没有任何规范塔（独审；`ends` 两个读数经求值复现，不存在性沿用独审的论证，没有另立 Lean 证书）。这说明 `CanonicalUniqueSpec` 对这条规则为假。它是规则参数化的谓词，#2296 不改它，登记为 FM-21 与 FM-23 的已知负面结果。
~~~~

**`/Volumes/AgentStorage/fm/tmp/2296-ruling-review-r2/repo/evidence/2296-ruling-r2/w2-2296-plan-appendix.md:48–50`**

~~~~text
| FM-21 | `Level/Rule`、`Tower`、`Canonical` | 空塔恒合法；衔接交替律与严格交替当且仅当非末块含奇数段；切点逐级嵌套成层状族；成核律推出级别数的对数界；规范塔的唯一性：在规则级唯一占优之下，任两座规范塔切点相同 | 全图最难。**存在性不能由唯一占优推出**（独审）：`sameLevelRule 0 noCapRule` 满足唯一占优，在 5→6→0→2→1 上没有任何规范塔。存在性须另找前提，例如要求规则在任一切点都能吸收前导段；这只是猜想，须先过反例搜索。#2318 已查明进位有界对唯一性既不充分也不必要 |
| FM-22 | `Level/CarryNine` | 默认规则满足五条接口律；块内连续延伸界；扫描器与 `departureIndex?` 同输入同输出（裁定书已给 109,225 条的对拍基准，这里证成定理）；途径二成立蕴含存在正式第三类事件且两枢按 `zZone` 为扩展关系；标准上涨折线不判升级；057:42 的十段区间作内核判例 | 稳定律；默认规则是否满足唯一占优未知，证不出就交歧义见证 |
| FM-23 | `Level/SameLevel`、`NoCap` | 同级别规则满足接口律；它的规范塔若存在则唯一；不设上限规则满足除延伸界以外的接口律；永久震荡在不设上限时永不升级；三个实例在同一输入上分块不同的最小例 | 已知负面结果两条须入库：同级别规则在首段不成核输入上没有规范塔；不设上限规则在四段突破输入上不闭块。是否改这两条规则的定义须走声明评审 |
~~~~

**`/Volumes/AgentStorage/fm/tmp/2296-semantic-review-s7/s7/w2-2296-semantic.md:109–151`**

~~~~text
### 第 3 项：在线确认与离线全局偏好分离

**裁定。**

- 在线确认只由规则的 `BlockRule.confirmed` 给出。
- 由全局偏好 `GlobalPref` 选出的分解不产生确认，也不修订已确认的切点。
- 【正文 099:26】「必须保证中枢的确立，在这前提下，可以根据结合律，使得连接中枢的走势保持最完美的形态」在本包里只进 `GlobalPref`。这是本包的保守选择，不是下列定理的结论。

**依据（探索）。**

```lean
theorem confirmedPersists {P : Type u} [LinearOrder P] {r : BlockRule} (h : InterfaceLaws r)
    {xs ys : List (Seg P)} {k past i j} (pre : xs <+: ys) (hc : r.confirmed k xs past i j = true) :
    r.rank k ys past i j = r.rank k xs past i j ∧
      r.preferred k ys past i j = true ∧ r.confirmed k ys past i j = true

inductive Cuts (E : Nat → Nat → Prop) : Nat → List Nat → Prop
| nil (i) : Cuts E i []
| step {i j js} (edge : E i j) (tail : Cuts E j js) : Cuts E i (j::js)
def Best (n m : Nat) (cs : List Nat) := Cuts (edge n m) 0 cs ∧
  ∀ other, Cuts (edge n m) 0 other → other.getLastD 0 ≤ cs.getLastD 0

theorem beforeBest (n : Nat) (cs : List Nat) : Best n (2*n+6) cs ↔ cs=[3]

theorem afterBest (n : Nat) (cs : List Nat) : Best n (2*n+7) cs ↔ cs=[2*n+7]

theorem noFixedDelay (k : Nat) :
    ¬ ∃ commit : List Nat → List Nat,
      (∀ x y, x <+: y → ∀ i ∈ commit x, i ∈ commit y) ∧
      (∀ n m cs, Best n m cs → ∀ i ∈ cs, i+k ≤ m → i ∈ commit (listAt n m)) ∧
      (∀ n m, ∃ cs, Best n m cs ∧ ∀ i ∈ commit (listAt n m), i ∈ cs)

theorem fullSwitch (n : Nat) :
    Cuts (E n (N n)) 0 [3,N n] ∧ Cuts (E n (N n+1)) 0 [N n+1] ∧
    (∀ cs, Cuts (E n (N n)) 0 cs → cs.getLastD 0=N n → cs=[3,N n]) ∧
    (∀ cs, Cuts (E n (N n+1)) 0 cs → cs.getLastD 0=N n+1 → cs=[N n+1])
```

**不蕴含（独审 s1）。**

- `Best` 的对象是从固定起点 0 沿合法边连续覆盖、只比较末切点远近的切法。这里的合法边是至少三段、含成核窗、端点为允许并列的极值的块，没有单块长度上限。它不是给切法的形态打分。
- 两族定理没有在默认九段规则上建立任何下界，没有证明默认九段规则必须把形态准则排除在在线确认之外，也没有排除在线使用局部的形态信息。探索里另有一条关于稳定的局部最短完美边的定理 `shortestConfirmed`（`Locality.lean`）。
- 探索里那座真实的 `LevelTower` 对照例把 `confirmed` 写死为假，只用于离线比较。
~~~~

**`/Volumes/AgentStorage/fm/tmp/2296-semantic-review-s7/s7/w2-2296-semantic.md:153–215`**

~~~~text
### 第 4 项：不设重组后极值在两端的公理

**裁定。**

- 上一级把一个块当成一段时，这一段的值域取整块的凸包。NEW2 的 `BlockRule.coarsen` 已是如此，不改。
- 本包不设块的最高最低点必在其两端这样的公理，也不对任何固定的切法作这个要求。

**原文。**

- 【正文 053:18】「这线段的高低点就是对应5分钟走势的高低点」
- 二级旁证，转述，非逐字：同一行第 91 至 191 个字符处，作者说〈站在 5 分钟的次级别 1 分钟上看，每段 5 分钟的高低点不绝对在 5 分钟走势的结束或开始位置；按 1 分钟的级别用结合律重新组合，总能让高低点分别在开始或结束的位置；但站在分笔的级别上这又不行〉。这一段不在正文区准入表内，本文不以它为硬依据。它说的是 5 分钟走势、1 分钟重组、分笔视角这三者，本文不把它推广到本包的任意基底或任意层。

**依据（求值）。**

```lean
structure CutRow (xs : List (Seg P)) (m : Nat) where
  cut : Nat → Nat
  anchored : cut 0 = 0
  strict : ∀ i < m, cut i < cut (i+1)
  bounded : ∀ i ≤ m, cut i ≤ xs.length
  upper : Fin m → Seg P
  coarsened : ∀ i : Fin m, BlockRule.coarsen xs (cut i) (cut (i+1)) .firstSegment = some (upper i)

def OddNonfinal (r : CutRow xs m) : Prop :=
  ∀ i, i + 1 < m → (r.cut (i+1) - r.cut i) % 2 = 1

def HullAtEnds (r : CutRow xs m) : Prop :=
  ∀ i : Fin m, (r.upper i).zigStart = (r.first i).zigStart ∧
    (r.upper i).zigEnd = (r.last i).zigEnd

def AllOdd (r : CutRow xs m) : Prop :=
  ∀ i < m, (r.cut (i+1) - r.cut i) % 2 = 1

theorem O1 (r : CutRow xs m) (ha : Alternating xs) :
    Alternating r.items ↔ OddNonfinal r

theorem O4Witness : Alternating counterXs ∧ Joined counterXs ∧
    AllOdd counterRow ∧ ¬ Joined counterRow.items

theorem O5 (r : CutRow xs m) (ha : Alternating xs) (hj : Joined xs)
    (ho : OddNonfinal r) (he : HullAtEnds r) : Alternating r.items ∧ Joined r.items
```

`O4Witness` 的输入是端点链 0、3、1、2、0，切点 0、3、4。`CutRow.items`、`first`、`last` 的定义见 `Parity.lean`。

**依据（探索）。**

```lean
theorem hullInvariant {s t : Tree P} (eq : s.flat = t.flat) : s.value = t.value

theorem noRepair147 : ¬ Walk (fitRule target 0 sig147 prices147) 3 [] 0
```

`noRepair147` 的对象是指定规则、锁定区间 0 到 3 的重切（独审 s1 的表述）。

**读数（求值；最后一列由独审 s1 独立枚举）。** 块取至少三段、含成核窗、端点为允许并列的极值的块。卡住指最大覆盖之后的尾巴不少于三段且其中仍有成核窗；未到末端指最大覆盖小于全长。前者比后者严格。

| 价位 | 总折线 | 固定起点卡住 | 固定起点未到末端 | 自由起点卡住 | 自由起点未到末端 |
|---|---:|---:|---:|---:|---:|
| 0 至 4 | 428,884 | 215,588 | 318,370 | 8,154 | 190,682 |
| 0 至 5 | 3,522,894 | 1,992,730 | 2,790,104 | 112,284 | 1,733,840 |

折线是三到十段、方向交替、端点相接的价格链。
~~~~

**`/Volumes/AgentStorage/fm/tmp/2296-semantic-review-s7/s7/w2-2296-semantic.md:272–272`**

~~~~text
- 默认九段规则是否满足规则级唯一占优，规范塔存在性需要什么前提。
~~~~

