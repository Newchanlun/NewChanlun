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
