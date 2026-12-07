# #2596，w3-sm3，非作者独审
揭示镜像 563deeb550df5f3ae1632024e59ebb6e24703b65。四个输入均与委托指定的 SHA-256 相符，基线 d57c5b1a75fd9c688ab190a99a02995319bc9077。

## 一、对撞：5 等价，0 分离，0 未定
甲、乙分别位于 Chan.Defs.Signal 与 Chan.Defs.Signal.N，一起导入 Compare.lean。invF、invN 双向互逆，reset、point、anchors、stages 逐点等价，全称按内核核验。两稿同名五项、参数次序相同、无附加手写公开名。换起点返回 Option (Decomposition P)，点返回 Bool，锚返回 Option Nat，阶段返回 Option Rhythm。甲 45 至 54、乙 46 至 61 都含末端、拒绝越界且无点无值。甲逆序 find?，乙升序 filter 后 getLast?；乙先筛点再筛活动，甲直接检查单次构造。活动蕴含该侧真实一类点（R.liveInfo），故这不是分离；均在无活动时回到最近点。阶段甲 63 至 64 的两次 bind，乙 69 至 74 的两次 match 均转主干 rhythmAt?。甲乙之间没有分离片段，也没有需分类的分离路径。新判例 Four.path 有四点，在 35 已出现三点，最近构造已结且旧买旧卖同时活动。


## 二、取甲，PASS+NOTES
绑定 a549449302b662dcb6d8d87372653536b9ac4ae5adfdc51ba1b0fd2a70e8dd60。
1. 甲稿 108:14 五处（17、24、32、41、59 行）、108:36 三处（18、42、60 行）与第 108 课正本 14、36 整行逐字相等。两行在作者标记 12 与正文界 44 之间，无行首或行内编者注。
2. 候选包括当前点，越界排除，活动即相应真实一类点的活动，回退最晚已见点。阶段调用主干。两段正文都不裁定同时活动的择侧次序。
3. 逐句：13 至 16 与 45 至 54 同义；23 对应 26 至 28，只重设 origin 与界证；30、31 对应 33、34；36 至 40 对应 45 至 54；56、57 对应 63、64，58 的不依赖原起点由原签名的全称换起点定理证明。引文另核，无替换句。
4. R.spec、R.noneAcross、R.has 与覆盖定理排除所有列举垃圾值，含自由收笔和任意力度。越界即使有历史点也无值，合法末端有历史点则有值。
5. Selected.lean 的内核见证：两策略在 buyDone 7 无、8 底、14 中间，sellDone 8 顶；锚在 buyDone 7 无、8 有、15 越界无。extended 24 两策略分离。
6. 文件首命令 module，公开导入 Rhythm，@[expose] public section，策略 DecidableEq，三种读数形态 Bool 或 Option。无禁用构造；冻结原件在指定路径以 lake build --wfail 成功，ChanTest.RhythmTimelineWitnesses 同时构建成功。
7. 新增该文件即通过；firstPoint、inConstruction、rhythmAt? 均委托主干，无复制受锁判据。
8. 取甲。两稿公开无值域同一，均用结构有界的 List 运算，不能说乙不结构递归。甲反向 find? 能在命中处结束，不制造两份过滤列表；乙先留住所有点，再过滤活点。甲的简化凭活动蕴含该侧起点，不靠校验缺失；无需声称实测更快。
观察：双活属于原文未消歧处，忠实关系在那里连 none 和 middle 都接受，它不是全部合法选锚策略的定义。封闸针对包内两个指定读法，与下一项参数是否保留所有尚未排除的分歧分开。


## 三、A 与幸存读法
Q1、Q2、Q3、Q4、Q5、Q6、P1、P2、P3、P4、P7 全称已证；Q5 加强版有内核反例：extended 的锚在 23 为 19、24 为 8。Q6 比较 L、E、U、V，R.lineAgree 与移植的 AuditPolicy.agreeDomain 合成。P3 是固定段表、深度、中枢表、端点读取及切点以内各侧一类点；R.causal 允许两份分解与不同力度。
两侧不同时活动：U、V 全域忠实（R.oldFaith），由 R.oldUnique 等于 A；L 在切点 24 不满足此前提中的忠实性。
Short.W17.path 17 段在 17，A/U/V = 顶/顶/底。Short.W29.path 29 段在 29，A/U/V = 顶/底/顶；此时 24 买已失败，16 卖与 8 买均未结。最短按切点与段数：每个一类点须为独立完成块的末端；两座各至少 3 段的枢、严格为正的枢间和收尾各一段，每块至少 8。V 与 A/U 分歧至少两点且非新点，至少 17。A 与 U 分歧要求最近点已结且两侧各有另一个活动起点，至少三点；最近构造的离开段下标至少是构造起点加 3，回试读在离开下标加 2，故至少 29。下界是源码推导；达到下界的实例取自持证 Decomposition，已过内核。
保留 A 作为第二个具名策略合理，但要保留已经找到且未排除的分歧，当前封闭枚举不满足。17 处两个构造子都选不出 V，29 处都选不出 U（Selected.lean）。两条一致域定理成立，但不能在域外执行 U 或 V。建议保留 L、A 两个具名默认，开放双活择锚；若坚持封闭枚举，将两种已分离的候选各加一项，或须先有独立裁定排除它们。此结论不计入封闭的定义阻断清单或陈述阻断清单。


## 四、35/35 可冻结
冻结的仅是这 35 个签名对 L/A 的数学含义，不是对封闭策略选择空间的独立认可。逐条按原签名的无占位证明在 formal_math/ExactReview.lean，不导入含占位的 Stmts.lean。独立证明的四个辅助定义来自送审原文。Dependencies.lean 检查依赖，35 条均不依赖 sorryAx 或本地假设公理。

34 份分解（原有 31，加 Four.path、Short.W17.path、Short.W29.path），三力度（恒真、恒假、所传离开段终价 ≤25）。每份切点 0 到长度加一，1998 个三元组，3996 个含策略的四元组。每条 3996 行反例计数均为 0，稿间差异计数亦为 0。按各签名另外枚举相应下标、两侧、四种 Option Rhythm、力度对、换起点。函数或含函数的分解等式只有限抽查可读投影，原等式由内核全称证明。自由收笔含正深度全 none 和奇下标 up；全称证明不约束力度函数、秩规则、合法构造来源或其他自由字段。正深度自由收笔仍为一个 Option Dir，不能同时返回相反方向。端点被证书固定，不可当自由字段另填。

逐条分别独立试 rfl、decide、simp、omega、grind、aesop，210 次，单战术闭合 0 次。原稿类型检查通过，只报预期的 35 个占位警告。没有与基线同陈述的公开定理。最近的 Chan.Proofs.RhythmBasics.rhythm_step、rhythmAt?_isSome_of_le、rhythmAt?_origin_bottom_iff、rhythmAt?_origin_top_iff、constructionOutcome?_sides_exclusive 都是主干固定起点层，不是整段的同一量化命题。

|号|陈述|核验依据及平移情况|
|---:|---|---|
|1|reorigin?_isSome_iff|原证，末端可取，越界不可取|
|2|reorigin?_fields|移植已修旧证，规则和收笔函数均为整体等式|
|3|reorigin?_reorigin?|原证，第二次重设覆盖第一次|
|4|reorigin?_origin|原证，恢复整个分解|
|5|firstPointAt_reorigin|原证，判方向之前重设起点|
|6|firstPointAt_origin|原证，在自身处重设|
|7|firstPointAt_sides_exclusive|原证，同一收笔不能同时取反向|
|8|firstPointAt_le_length|原证，由越界分支排除|
|9|rhythmAnchor?_spec|L 复用，A 的活动起点由 liveInfo 给出资格|
|10|rhythmAnchor?_latestPoint_eq_some_iff|原 L 证，最大可见一类点|
|11|rhythmAnchor?_latestActive_eq_some_iff|新增，两分支是最晚活动或全无活动后取 L|
|12|originActive_imp_firstPointAt|新增，下界与同侧一类点来自主干构造的非空前提|
|13|rhythmAnchor?_eq_none_iff|L 原证，A 靠活动必有点|
|14|rhythmAnchor?_self|A 新点在自身处活动，故也是最晚活动点|
|15|rhythmAnchor?_latestPoint_mono|原 L 证；A 在 23 到 24 反例|
|16|rhythmAnchor?_reorigin|原结构证明直接适用于任意策略|
|17|rhythmTimeline?_reorigin|同上，阶段读取再次重设|
|18|rhythmTimeline?_eq_rhythmAt?|原两次 bind 证明直接平移|
|19|rhythmTimeline?_isSome_iff|由所选真点到切点的界和主干非空刻画泛化|
|20|rhythmTimeline?_isSome_of_le|由 13、19，历史点排除无锚|
|21|rhythmTimeline?_at_firstBuy|A 用 14 加原起点底定理|
|22|rhythmTimeline?_at_firstSell|A 用 14 加原起点顶定理|
|23|rhythmTimeline?_single|唯一点推出 NoOverlap，转 L 原证|
|24|rhythmTimeline?_congr_judge|L 原证，A 还须从固定几何与同起点事件推出活动候选相同|
|25|rhythmTimeline_step_of_anchor_eq|共有锚后转主干 rhythm_step；长度前提可由后锚推出，非阻断|
|26|rhythmTimeline_latestPoint_step|原 L 证，无新点故锚不变|
|27|bottom_imp_active|将旧证的锚合法性换为通用 9，提供实际买侧活动见证|
|28|top_imp_active|同上，卖侧见证|
|29|latestActive_eq_middle_iff|双向。任一活动会产出端点阶段；两侧无活动且有锚时只剩中间|
|30|faithful_latestActive|无条件。单侧由活动选锚、无侧由 29、无锚由 13；双活时关系无约束|
|31|faithful_unique_of_not_both_active|任意忠实值与 A 比；非双活三种组合的读数各自唯一|
|32|not_both_active_of_noOverlap|旧证；早构造在晚点时若已结，不能在本切点再活动|
|33|rhythmAnchor?_policy_eq_of_noOverlap|非重叠前缀中仍活动的起点后不能有另一个一类点|
|34|rhythmTimeline?_policy_eq_of_noOverlap|经 33 在同一个锚上读取|
|35|faithful_latestPoint_of_noOverlap|原 L 忠实性证明|

上述每行无反例、无一步闭合、原签名已证、前提可满足且无须更换签名。Premises.one 的 buyDone 只有 8 一个点；Premises.separated 的 apart 有 8、19 两点且前缀 19 确实 NoOverlap；Premises.sameAnchor 在 13、14 用同一锚且阶段真的改变，非空洞转移。21、22、27、28 的实点、29 的两方向、无锚与双活等见 Selected、Four、Short。

辅助定义：constructionActive 在前缀中逐点求真实的同侧活动见证；originActive 检查同一重设起点的两侧，不需再查一次点；NoOverlap 量化任意有序点对（含同侧），早构造的活动可向前传递，故足以排除在较晚点之后的重叠；FaithfulAt 配合越界没有活动且锚为空，精确实现界外无值、界内仅一侧及均无活动的四种要求，双活时任意 r 都满足，不能用于两侧择锚。

建议补能被使用者独立援引的固定几何前缀定理 R.causal（比只换力度的 24 强）及双活处所有 r 均忠实的反向范围说明。以 ChanTest 的 split24 与 Four.split35 固定已失效推广的反例，不把 A 的单调或无新点转移列入正向定理。封闭清单 (a) 至 (e) 均未触发，无替换签名。可入测试文件原文在 formal_math/ChanTest/RhythmTimelineWitnesses.lean。独立单文件对撞另有 formal_math/Collision.lean，其中实际包含两份稿的定义和五项证明。


复核时用送审对象和镜像中现成的 Lean 文件，勿将审查文件拷入业务分支。OrbStack 只读挂载金源后，先按 build.log 的三个目标构建；独审封存的 Collision 可直接 lake env lean Collision.lean 查。其他独审草稿的本地模块先后次序为 Legacy、SealFixtures、SealProperties、SealCausal、SealAux、CoreProof、DomainProof、Policy、PolicyLaws、MorePolicy、LivePolicy、Active、ReadLaws、Causal、ExactReview；Compare、Short、Selected、Nonvacuous、Sweep 的依赖按其 imports。脚本 compile.sh 以模块名列表为参数。
收尾构建产物 67 MiB。只读挂载已卸载，findmnt -M 查无挂载。未运行七步闸门。

