# #2596 笔状态第二轮核验

对象 a1a3f76d8e81aa976000fbabbbcd142c3aaf92b3，实取 SHA-256 为 29b3a7cec613dff7cc9d1c0fcbf60db293d488b532b5a30903149c77dcf71630，与指定值相符。基线 cf482eae3b411769f6e7de4813453fdbf59e94ec。接手时任务目录不存在。Mac 根卷余 6.7 GiB，Orb /var/tmp 余 6.9 GiB，两端均低于阈值，故使用只读金源挂载，不拷依赖。
指定镜像原文件在本基线 Lean 4.36.0 编译退出 0，无诊断；四条 cex 和四条 disproof 均通过。原文件的 forming 见证为 12 加 1 根，extending 为 34 加 1 根。第二轮草稿也退出 0，仅四处占位警告，故无 (d) 型阻断。
四条各自独立试 rfl、decide、simp、omega、grind、aesop，24 次皆未闭合。rfl 不匹配目标，decide 有自由变量，simp 留目标，omega 无算术矛盾，grind 失败，aesop 搜尽仍留目标。三字母表的原始列到长度 10、四字母表到长度 8，Lean 直接枚举均未命中；三字母域有 128 个“原始列与初策”组合确实达到合并长度 10。
原始时钟与合并时钟已分离。基线源码检索只找到具体 w1 等回归，#check ChanTest.Fm10dBaseRegressions.w1_klineNormalize_inclusionFree 的类型仅含固定 w1 和两种初策。草稿 NormalizeFree.lean 已独立证明一般的 R2.normalized_free，故 hnorm 不漏无包含。Prefix.lean 已证 R2.normalized_dropLast_prefix：任意 raw 的输出去掉末项，总等于同初策下某个原始前缀的输出，但一般不是 raw.dropLast 的输出。RawStep.lean 的两个八根原始 K 线反例均经 decide 编译：含分型区间条件的 disjointFractalPenRule newPenRule 在只更新末根时，能把上延伸改成下构造，对偶也成立。此非票面的追加合并根事件。
Locality.lean 的 R2.local_no_flip_to_forming 已在内核通过。若追加后尾端保留分型仍是原分型，或其中心位于旧序列末根，则新态一旦是构造就与旧态同方向。前三种常用规则、三个分型区间严格版和自定义跨度参与搜索，但该辅助定理本身不限制规则或价格类型。真正待证的是从规范化几何与选笔算法推出这种尾端局部性，或者排除有害的历史分型替换。
第一轮短见证 Witnesses.lean 已编译：两条构造态从 13 根缩为 12 根（含新增根），两条延伸态从 35 根缩为 25 根，四条仍否定全称命题，不只报告四个计算值。
长列检索完成。20,000 加 400,000 条随机或第一轮两条价格骨架的变异，180,000 条设计间距的交替波段，140,000 条高低端独立取值的宽区间波段，共 740,000 次原始列生成；原始长度 7 至 72，合并最长 64。每条取两初策、两破平，三常规规则、三种对应的 requireDisjointFractal=true 严格版及 ⟨3,8,false⟩、⟨3,7,true⟩，共 23,680,000 次前后比较，四个禁格均为零。1,480,000 个“列与初策”中有 1,453,910 个实际合并，1,114,299 个至少有一根 lowAt ≠ highAt。针对性搜索对折栈、修补与规范化使用 C 转写；取同种子首 1,024 列在 Lean 主干逐一对拍区间、两极下标、前后尾端及状态，65,536 组尾端与状态完全相等。首批 20,000 列中有 53,162 个配置确由末根新增分型触发折栈回溯；1,044,612 次价格几何合格的候选边检查，其真实极值间隔与代用合并中心差的跨度判断不同。以上均为访问次数，未去重。所有长列中，尾端改指另一旧中心计数零。固定第一轮各自的中心位置、同侧极值顺序和完整连边图，令高低价、严格递增的极值时间、两跨度阈值与严格分型开关自由，Z3 对两份原样本和两份缩短样本均报 unsat；不排除不同图。
最终短见证：对保持禁格的等长变体继续删除，延伸态又从 25 根缩到 21 根（20 加 1），构造态为 12 根（11 加 1）；归并等序价格，并以差分约束缩小所有原始极值下标。最终 Witnesses.lean 四条重新通过 decide。Satisfiable.lean 的 R2.all_four 证明四种起态各自可和 hnorm、有效的后态同时出现。Provenance.lean 内核证明所有输出根的两个极值位置均在自身来源跨度内，相邻来源首尾相接；这解释了第一轮中中心 1 与 9 的极值下标同取 10 的挡边手法为何在本域不可重放。

## 最终判定

票面对象为追加一根合并 K 线后的转移。四条全部可冻结进入证明，完整签名保持原样。本次没有完成四条全称证明。若目标改成每次原始输入更新，应改写时钟；两个 extending 版本在该时钟下已被内核否定。

| 第二轮声明 | 穷举禁格 | 长列禁格 | 六种探针 | 判断 |
|:---|---:|---:|:---|:---|
| transition_from_up_forming_normalized | 0 | 0 | 0/6 | 可冻结 |
| transition_from_down_forming_normalized | 0 | 0 | 0/6 | 可冻结 |
| transition_from_up_extending_not_down_forming_normalized | 0 | 0 | 0/6 | 可冻结，仅合并根时钟 |
| transition_from_down_extending_not_up_forming_normalized | 0 | 0 | 0/6 | 可冻结，仅合并根时钟 |

直接用 Lean 基线的 klineNormalize 和 penOnlineState 穷举：字母表 [0,0]、[1,2]、[2,2]、[3,3]，全体非空原始列长度 1 至 10，共 1,398,100 条不同原始列，2 初策 × 3 常规规则 × 2 破平，共 16,777,200 次比较；37,412 个“列与初策”达到合并长度 10。早期两次子域运行包含在这个域内，不重复累计。targeted.log、targeted2.log、legs.log、skew.log 为长列搜索记录；full4_10.log 是主干穷举记录，mechanics.log 是对首批定向样本的计数，不是另一批输入。

可选的两个事件签名见 Clocks.lean，均过类型检查。按真实原始更新复查：同一四字母域中 1,048,572 次更新并入末根，1,747,628 次新增根，八规则两破平均未命中四个禁格；另取含宽区间的 140,000 条原始列扫描，三常规规则未命中，但对 disjointFractalPenRule newPenRule，上延伸转下构造 104 次，下延伸转上构造 162 次（配置数）。RawStep.lean 给出各自八根的内核证据，tick-trace.log 保存前后真实来源跨度、区间、分型链。建议保留原票的合并根表述，不将原始更新条件默认为等价替换。

复用：Witnesses.lean 为第一轮四条否定的完整入库候选；RawStep.lean 为原始时钟的两条反例。Locality.lean、NormalizeFree.lean、Prefix.lean、Provenance.lean、Satisfiable.lean 均为本次工作目录下的内核检查，不是仓库已入库定理。
