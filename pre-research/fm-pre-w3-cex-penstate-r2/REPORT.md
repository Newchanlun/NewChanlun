# #2596 笔状态第二轮核验

对象 a1a3f76d8e81aa976000fbabbbcd142c3aaf92b3，实取 SHA-256 为 29b3a7cec613dff7cc9d1c0fcbf60db293d488b532b5a30903149c77dcf71630，与指定值相符。基线 cf482eae3b411769f6e7de4813453fdbf59e94ec。接手时任务目录不存在。Mac 根卷余 6.7 GiB，Orb /var/tmp 余 6.9 GiB，两端均低于阈值，故使用只读金源挂载，不拷依赖。
指定镜像原文件在本基线 Lean 4.36.0 编译退出 0，无诊断；四条 cex 和四条 disproof 均通过。原文件的 forming 见证为 12 加 1 根，extending 为 34 加 1 根。第二轮草稿也退出 0，仅四处占位警告，故无 (d) 型阻断。
四条各自独立试 rfl、decide、simp、omega、grind、aesop，24 次皆未闭合。rfl 不匹配目标，decide 有自由变量，simp 留目标，omega 无算术矛盾，grind 失败，aesop 搜尽仍留目标。三字母表的原始列到长度 10、四字母表到长度 8，Lean 直接枚举均未命中；三字母域有 128 个“原始列与初策”组合确实达到合并长度 10。
原始时钟与合并时钟已分离。基线源码检索只找到具体 w1 等回归，#check ChanTest.Fm10dBaseRegressions.w1_klineNormalize_inclusionFree 的类型仅含固定 w1 和两种初策。草稿 NormalizeFree.lean 已独立证明一般的 R2.normalized_free，故 hnorm 不漏无包含。Prefix.lean 已证 R2.normalized_dropLast_prefix：任意 raw 的输出去掉末项，总等于同初策下某个原始前缀的输出，但一般不是 raw.dropLast 的输出。RawStep.lean 的两个八根原始 K 线反例均经 decide 编译：含分型区间条件的 disjointFractalPenRule newPenRule 在只更新末根时，能把上延伸改成下构造，对偶也成立。此非票面的追加合并根事件。
Locality.lean 的 R2.local_no_flip_to_forming 已在内核通过。若追加后尾端保留分型仍是原分型，或其中心位于旧序列末根，则新态一旦是构造就与旧态同方向。前三种常用规则、三个分型区间严格版和自定义跨度参与搜索，但该辅助定理本身不限制规则或价格类型。真正待证的是从规范化几何与选笔算法推出这种尾端局部性，或者排除有害的历史分型替换。
第一轮短见证 Witnesses.lean 已编译：两条构造态从 13 根缩为 12 根（含新增根），两条延伸态从 35 根缩为 25 根，四条仍否定全称命题，不只报告四个计算值。
