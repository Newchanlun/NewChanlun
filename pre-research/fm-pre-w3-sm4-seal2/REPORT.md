# #2596，w3-sm4，封闸第二轮独审

结论：PASS+NOTES。绑定 RhythmTimelineF4.lean 的 SHA-256：90782c8fba040786d199a1fd5535a2885d735deadd301d1a008d7acedbbd2cf9。陈述可冻结 43/43。第一轮两处阻断均已解除。

1. **订正范围。** 从 4f82f0cae6de96866c9fad6a4d76fb91062998f4 下载四个原件，四个指定 SHA-256 全部匹配。F4 为 8635 字节，陈述 4 为 22121 字节。F3 第 15、16 行至 F4 第 15 行是唯一区别。compare.py 从首轮镜像 894f38f8e4068461947aa7d81d44d27a53542eb9 的报告取替换句，以其替换原句后整份文件逐字节等于 F4。「具体规则见 `rhythmAnchor?`。」原样保留。剥去全部块注释后，两份各余 1904 字节，逐字节相同。
2. **第 3 项，策略文档串。** 第 13 行说明在多个候选间按策略确定起点，对应第 18 至 20 行的两个构造子。第 14 行最近点策略对应第 54、55、58、60 行，在界内倒序取不晚于观察切点的最近一类点。第 15 行所述活动策略对应第 61 至 69 行：新点先选自身；非新点且有活动起点时，在归零分解上传入力度与切点，有效建议须不晚且仍活动，无效或无建议取最晚活动起点；无活动起点则取最近点。第 52 行在两种策略之前统一排除越界，第 40 至 47 行交叉引用给出完整定义域和优先顺序。第 16、17 行沿用第一轮已核的两条阶段引文，没有把选锚优先序归给原文。全部相符。第 15 行未重拼构造子名 `active` 仅影响检索，第 20 行声明以及第 43、61 行均明确，不须改稿。
3. **第 4 项，垃圾值。** 因定义及原 41 项均未改变，沿用首轮 Verified.lean 的全称证明。rhythmAnchor?_active_originActive 排除任何活动策略在已有活动切点时选出已结起点；rhythmTimeline?_isSome_of_le 的前提恰为已有一侧一类点且 k ≤ cut ≤ 段数，保证阶段有值。rhythmAnchor?_spec 保证有值锚不晚、非假点、观察切点在界内；rhythmAnchor?_eq_none_iff 与 rhythmTimeline?_isSome_iff 保证越界无锚也无阶段。rhythmAnchor?_reorigin、rhythmTimeline?_reorigin 保证重设预设观察起点不改变锚和读数。改后的五个分句全部排除。
4. **构建与判例。** 直接从 dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7 提取 formal_math（树 1bbcfd433405168e0e75740bff0a38ccd597fd22），在任务目录放入 F4 和与首轮镜像逐字节一致的判例。OrbStack Linux aarch64，Lean 4.36.0，依赖只读。lake build --wfail Chan.Defs.Signal.RhythmTimeline 实际重新构建通过（build.log）；lake build --wfail ChanTest.RhythmTimelineWitnesses 通过，另将该判例源码交给 lean -DwarningAsError=true 通过（witnesses-kernel.log）。已卸载只读挂载，findmnt -M 无条目。未跑七步闸门。
5. **新增陈述。** 只有两处插入，去掉新增陈述及其文档串后，整份文件与 41 条版本逐字节相同，含四个辅助定义。43 条原稿按原样类型检查成功，仅有 43 个证明占位警告。SealTwo.lean 从送审稿逐字抽出两条签名，未导入占位稿，两条均由内核接受，所依赖公理只有 propext、Classical.choice、Quot.sound。
   * rhythmAnchor?_active_fallback（送审稿第 139 行）：零总在界内，故总有 d.reorigin? 0 = some (T.zero d)。用 some 的单射性将 he 中的 e 识别为 T.zero d，直接应用 Extra.fallback。bad 对无建议为空真，有建议则恰为过晚或已不活动，与文档串一致。SealCases.lean 同时给出无值与过晚见证，以及有建议但已结的非空实例：extended 的切点 24，建议已结的 19，两种策略都选仍活动的 8。
   * active_representation_iff（送审稿第 305 行）：固定分解与力度，存在一个选择函数使整列读数相等，当且仅当逐点忠实、新买读底、新卖读顶、双活读底或顶。与文档串一致，原签名直接由 Extra.range_iff 闭合。取最近活动策略的整列读数即得左右两侧的共同见证，对任意分解和力度均成立。
   * 基线的 RhythmBasics 讨论固定起点的构造与阶段，RhythmBlindDraft 的三个对应定理比较固定起点的两套定义；RhythmWitnesses 是固定起点判例。基线 formal_math 的 Lean 源码无本轮的策略、选锚、读数及忠实性接口，也无同题的公开定理。Extra 中的两条属于首轮独审草稿，不属于基线。

无需替换文档句或签名。独审证明仅供复核，留在本任务目录。
