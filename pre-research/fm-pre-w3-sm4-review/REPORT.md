# #2596，w3-sm4，非作者核验
揭示镜像 12b612d8475c24e9f845a1beb42c3f252ea45a6b。四个对象及甲的第二个来源均通过指定 SHA-256 核对；两份基线 formal_math 树对象均为 1bbcfd433405168e0e75740bff0a38ccd597fd22。实际构建取 ed7c3de40132e1849169253e815ece6bcf7fbf2a 对应归档。

## 一、对撞
六项全称等价，零分离，零未定。Collision.lean 在同一文件中放入甲、乙的定义并区分命名空间。互逆映射将选择函数 f 原样映到 active f。defaultMap 是 rfl，reset 是 rfl，point 对换起点的 Option 分支，anchors 用 List.getLast?_filter 及分支相消（含选择函数原样收到同一份归零分解），stages 经相同锚两次拆 Option。文件已生成内核接受的 olean。
甲 19 至 21、26；乙 18 至 20、26 至 27：相同的两个构造子及恒无值的最近活动。甲 30 至 33、38 至 39；乙 31 至 35、39 至 43：含段表末端，越界分别 none、false。甲 53 至 63、乙 56 至 66：越界先出，含 cut 的有限表，单侧命中足够，新点优先于选择函数。甲 65 至 70、乙 68 至 79：仅有活点且非新点时调用 choose，甲由 reorigin? 0，乙直接设置 origin 为 0 并给界证；所给 k 必须不晚且仍活动，否则取最晚活动。甲 66、乙 80 至 81：全无活动取最近点，无点无值。阶段甲 79 至 80 双 bind，乙 89 至 94 嵌套 match。甲倒序 find?，乙正序 filter 再 getLast?。参数次序、可选值类型、手写公开名单一致，无额外公开辅助。无稿间分离路径。27,972 个策略输入的有限稿间比较也没有不同，18 条分歧记录全是 A、U、V 间的读法分歧，不是稿间分离。
## 二、封闸：取甲，BLOCK
绑定 3be4ae1ea95bfbd070e981e827c6a4a32a0083194074917cd3a5232b34619798。保留甲作为定义体，不能原样过闸。
1. 出处通过。甲 17、25、29、37、49、75 逐字等于 108:14；18、50、76 等于 108:36。作者署名在 12，正文界在 44，均无编者行首或行内注。
2. 实现与包第二节一致；两段原文不裁定多起点的优先级。
3. 阻断。15 至 16 原句：「`active choose`（活动策略）在所开启的构造于观察切点仍在进行的第一类买卖点里选一个，选哪一个由调用方传入的 `choose` 决定；`choose` 收到的是观察起点归零后的分解、力度判定与观察切点。」替换：「活动策略先取观察切点自身的一类点。若不是新点且有仍在进行的构造，才在归零后的分解上调用 `choose`，并传入力度判定与观察切点；建议有效就照选，否则取最晚的活动起点。没有活动起点时按最近点策略读取。」具体规则的交叉引用可保留。新点 19 时，8 仍活动且恒建议 8，返回 19；非新点 29 时建议 24 已结，返回 16；无活动时仍可返回已结起点。故不能把主语无条件写成 choose。其余句：13、14 对应 19 至 21、59 至 61；23、24 对应 26 及 63 至 70（新点在自身处活动）；28 对应 30 至 33；35、36 对应 38、39 与主干；41 至 48 对应 51 至 70；72 至 74 对应 77 至 80 及全称换起点不变性。
4. 阻断。清单原句「有仍在进行的切点时选出的起点却不在进行」在「存在策略」的量词下包含最近点。extended，cut=24，已结 19 仍被最近点选中，8 正在进行。Gate.lean 用 decide +kernel 证实。这是两个稿均须遵守的包与闸门冲突，不是稿间分离。建议将清单该分句替换为「对任何活动策略，有仍在进行的切点时，选出的起点却不在进行」。若坚持原闸门，则必须改包，不能靠修甲稿同时满足两者。其余垃圾项按包中有效观察域解释均排除：越界、晚锚、假点、有效首点后缺阶段、依赖预设观察起点均有全称定理。包的首点之前和界外当然允许无值。
第 4 项另一个省略时域的原分句是「有第一类买卖点却读不出阶段」。若「有」量化整条段表而不要求点已出现，或允许观察切点越界，则 buyDone 的 8 是一买，观察 7 或 15 均无值，是同项的另一个字面反例。建议完整替换为「观察切点在界内且不晚于它已有第一类买卖点，阶段却无值」。这个时域已由包第二节及第 22 条定理写定，并非新的实现要求。
5. 通过。buyDone，7 无、8 底、14 中间，sellDone，8 顶；锚 7 无、8 有、越界 15 无。W17 的恒选 8 与最近活动读数不同。
6. 通过。文件首命令、public import、expose、纯可计算定义与禁用构造静查均过，冻结原件在指定路径用 Linux Lean 4.36.0 的 lake build --wfail 成功。
7. 通过。只新增候选文件，直接调用主干 firstPoint、inConstruction、rhythmAt?。
8. 取甲。两稿均用有限表上的结构运算，均可计算，合法性域等价；甲复用换起点，不另写归零账本，find? 可在首个命中停止，乙的 filter 必须查看全部候选。并未测运行时间，也不以不存在的总复杂度优势裁稿。乙的策略文档更准确。两项阻断独立：切换乙不能修复第 4 项。

## 三、口径：满足整段阶段读数的参数化要求
用第二轮 AuditPolicy.choose，将其 (下标,方向) 的可选结果映射 Prod.fst。U 取 unionLatest，V 取 unionOldCenter。KernelUV.lean 对 34 份持证分解、三力度、0 至段数加一的 1998 个三元组分别内核求值，两个候选的锚、阶段均与旧稿相同。17 段切点 17：L=16顶，A=16顶，U=16顶，V=8底。29 段切点 29：L=24中间，A=16顶，U=8底，V=16顶。
(a) Q1/Q5 新点读本侧：L、A、U、V 通过，E 在 19 失败。它是将 108:14 的起点兑现到单一阶段读数的选择，不是原文给出的重叠优先序；排除了旧点优先的 E。Q1 固定侧并不要求可观测锚本身一定是 cut。
(b) Q2 是端点读数有实构造，四个旧候选与 A 均满足；Q2、Q4 单独不足以排除双活读中间。还须 Q3、有效域覆盖及从锚读固定构造。Q3/Q4 对 A、E、U、V 成立，L 在 24 失败。这里禁止舍活取已结是活动族的约束，L 仍作为另一族保留。若要表达双活时悬置/不交易，那不是这项三阶段活动读法。
(c) 无活且有历史点时，覆盖及 Q2 强制阶段为中间，但不强制最近锚。L、A、E、U、V 都用最近点兜底。这是锚的规范化，不是从 Q6 或原文推出；会排除回溯到其他已结旧锚的解释，不排除不同的合法阶段读数。
表示定理已经按原签名证明。固定 d,j 时，它与 faithful_active、两个新点定理及 dual-active 二选一定理合给像的充要刻画。构造性实现：按 r cut 选侧，在 [0,cut] 找仍活动的该侧起点；非双活由忠实值唯一，新点由本侧定理。量词是每对 d,j 各有一个 choose，不是一个 choose 同时实现任意依赖原起点的读数族，也没有证明锚、choose 唯一。三组前提依次排除 L 的 24，E 的 19，以及双活读 none 或 middle；前两项各覆盖的非歧义及新点条件、第三项覆盖两端之一，均是本包已经作出的建模取舍。17、29 都能兑现稳定分歧；非双活在活动族内一致，无重叠时包括 L 锚和阶段都一致。L 单列保留加强 Q5 的不回旧锚。故口径满足，不据此放宽封闸。任意选择函数不必保持前缀因果性，Edges 给出了固定几何、一类点前缀相同但不同力度影响 choose 的内核反例；两条前缀定理正确地只量化 L 和 A。


## 四、41/41 原签名可冻结
34 份持证分解，三力度（恒真、恒假、传入力度判定的末段终价不超过 25），每个切点从 0 到段数加一，共 1998 个三元组。最近点加 13 个活动选择函数共 27972 个策略输入：恒 none；固定 0、1、8、16、19、24、1000；按预设起点、非事件力度查询、切点奇偶；以及 U、V。41 列逐列计数为零。比较涉及分解等式时有限检查抽查可计算投影，核验证明给出原等式；NoOverlap 以有序点对检查，FaithfulAt 枚举四种值；两条前缀定理在样本里比较匹配的分解、力度对；表示定理的有限检查在各切点枚举所有可接受的目标值并按值找见证，整列量词由内核证明。被证书约束的价格和中枢不任意，适配正深度自由收笔恒 none、奇下标 up 等合法异常输入。通用证明只使用 Decomposition 类型本身的约束，含任意秩、判定、收笔和选择函数。
每一行从 rfl、decide、simp、omega、grind、aesop 单独尝试，各 41 次，共 246 次，独自闭合数均为 0。送审原件类型检查成功，只有其 41 个占位警告；4 个辅助定义与文档串逐字一致，Verified.lean 的 41 个原签名逐字核对，全部获内核证明，Dependencies.lean 所列只有 Lean 标准公理，无 sorryAx。下表各行都是反例零、一步闭合零、前提可满足、文名相符、无漏前提、无须替换。
|号|原签名名称|证明和前提|
|---:|---|---|
|1|reorigin?_isSome_iff|旧证，合法末端与越界皆可取。|
|2|reorigin?_fields|旧证，含规则及收笔函数整体等式，有值见切点 8。|
|3|reorigin?_reorigin?|旧证，两次合法重设以后一次为准。|
|4|reorigin?_origin|旧证，恢复整个原分解，不只比较 origin。|
|5|firstPointAt_reorigin|旧证，逐侧逐点换起点不变。|
|6|firstPointAt_origin|旧证，自身处重设后调用同一主干。|
|7|firstPointAt_sides_exclusive|旧证，买与卖要求相反收笔。|
|8|firstPointAt_le_length|旧证，越界不能是真点。|
|9|rhythmAnchor?_spec|新证，自选有效活点用 liveInfo，否则接回旧最近活动的证书；L 用最近点证书。|
|10|rhythmAnchor?_latestPoint_eq_some_iff|L 原证，最大已见真点，含当前切点。|
|11|rhythmAnchor?_latestActive_eq_some_iff|defaultEq 把本轮 A 接回旧 A，再移植最大活点或无活回退的原证。|
|12|originActive_imp_firstPointAt|原证，同侧起点与时界从单次活动推出。|
|13|rhythmAnchor?_active_originActive|新证，对任意 choose；给出活动见证就排除无活动回退，若照选则已验证活动。|
|14|rhythmAnchor?_active_of_choose|新证，非新点时有效建议必被采纳；W17 的恒选 8 实现非默认分支。hcut、ho 已由活动蕴含。|
|15|rhythmAnchor?_eq_none_iff|新证，合法建议不可能在没有任何一类点时制造有值结果；其余用旧无值刻画。|
|16|rhythmAnchor?_self|新证，L 用旧证；active 的新点分支不调用 choose。|
|17|rhythmAnchor?_latestPoint_mono|L 原证，不推广到活动族。|
|18|rhythmAnchor?_reorigin|旧重设证明平移；任意函数收到定义相等的归零分解。|
|19|rhythmTimeline?_reorigin|旧重设证明平移，两次 bind 同样不读原起点。|
|20|rhythmTimeline?_eq_rhythmAt?|旧 bind 证明直接对任意策略成立。|
|21|rhythmTimeline?_isSome_iff|重证锚合法性后沿用主干非空刻画。|
|22|rhythmTimeline?_isSome_of_le|由 15、21 与已有真点排除无值。|
|23|rhythmTimeline?_at_firstBuy|通用新点锚加主干起点读底；buyDone 8。|
|24|rhythmTimeline?_at_firstSell|通用新点锚加主干起点读顶；sellDone 8。|
|25|rhythmTimeline?_single|唯一点推出无重叠，与 L 同锚；Premises.one 钉住 buyDone 的唯一点。|
|26|rhythmTimeline?_latestPoint_congr_prefix|固定几何下移植 R.causal 的 L 分支；不声称只需价格前缀。|
|27|rhythmTimeline?_latestActive_congr_prefix|defaultEq、lineDefault 后移植 R.causal 的 A 分支。不能泛化到任意 choose（见 Edges）。|
|28|rhythmTimeline_step_of_anchor_eq|同锚条件允许直接转用主干 rhythm_step；可真变：buyDone 13 底到 14 中间。hc 由后锚推出。|
|29|rhythmTimeline_latestPoint_step|L 原证，无新点时锚不动。|
|30|bottom_imp_active|通用锚合法性加固定起点的底部刻画，给实际买侧见证。|
|31|top_imp_active|同上，给实际卖侧见证。|
|32|active_eq_middle_iff|新证，两侧任一活动则选活锚，反向由有锚和两侧无活动排除其余阶段。|
|33|faithful_active|新证，按单侧、两侧均无、无锚验证 FaithfulAt；双活在该关系中自由。|
|34|active_bottom_or_top_of_both_active|新证，任一侧活动已足以取活锚并读底或顶。双活前提可由 W17 的 17 达到。|
|35|faithfulAt_of_both_active|新证，双活意味着有真实一类点，最后一个无锚蕴涵也空前件；四种 r 均可满足，正是所要刻画的自由。|
|36|faithful_unique_of_not_both_active|新证，用两份忠实性在非双活的三种侧组合及有无锚上逐支比较。|
|37|active_representation|新构造证明，按目标阶段找该侧活动起点；新点强制及非双活唯一覆盖其余支路。W17 的 U、V 都能作整列前提实例。|
|38|not_both_active_of_noOverlap|旧证，无重叠且双活将迫使同一个最近点同时是买、卖点。Premises.separated 非平凡两点前缀。|
|39|rhythmAnchor?_policy_eq_of_noOverlap|新证，若活动起点之后另有一类点，用 inConstruction_of_le 将旧活动拉回该点，即违反 NoOverlap。|
|40|rhythmTimeline?_policy_eq_of_noOverlap|由 39 和两次 bind 直接得到；任意选择函数。|
|41|faithful_latestPoint_of_noOverlap|旧 L 证，域有非平凡两点前缀。|

辅助定义：constructionActive 按不晚于 cut 的真一类点找同侧活动；originActive 是按指定起点重设后查两侧活动，越界起点为 false。NoOverlap 对每对有序真点检查早构造在晚点出现时是否仍活动，含同侧点；单次构造一旦结束不能复活。FaithfulAt 第四项通过最近点无值强制界外或无历史点时 none，双活时该项前提也不成立，因此四种取值均可忠实，活动读取器则只取底或顶。
基线查重：RhythmBasics 的 rhythm_step、rhythmAt?_isSome_of_le、rhythmAt?_origin_bottom_iff、rhythmAt?_origin_top_iff、constructionOutcome?_sides_exclusive 是固定起点的命题。RhythmBlindDraft 的逐点等价也是单次构造层，RealEndpoints 构造价格证书，不声明本批换起点或全段阶段性质。未发现同陈述的公开定理。五项陈述阻断均未触发，没有替换签名。
建议加两条可直接复用的结论：失效建议（含 none、太晚、已结或非点）与最近活动选锚相等，及表示定理的 iff 版本；Extra.fallback、Extra.range_iff 均已获内核证明。第 14 项的 hcut、ho 可由 hact 推出，第 28 项的 hc 可由后锚推出，第 34 项的双活条件可减为任一侧活动，这些都不阻断原陈述。
正式建议测试文件为 formal_math/ChanTest/RhythmTimelineWitnesses.lean，完整源码自含，保留第二轮的测试，补恒选 8 分离及 17、29 段两组 U/V。已在冻结甲稿基线上单独 lake build --wfail 成功。PublicUV 另用内核核验该测试文件的两个具体选择函数在全样本与旧选择器的投影一致。
复核入口 bash recheck.sh；审查用手册来源 FM-MASTER-PLAN-v2 第 608 至 669 行，判据依本次委托的封闭清单。构建产物 69 MiB；没有运行七步闸门。
只读金源挂载已卸载，findmnt -M 已确认任务挂载点无挂载。
