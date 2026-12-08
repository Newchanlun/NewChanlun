# FM-80（#2626）结构主线审计见证

基线 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`。任务书来自 `40e6da81f92c85a2a50eeb6f013a04b766a1529a`，指定 SHA-256 已核；清点来自 `42349b247f9c67d510421ed94202e91dc9cdefb7`。已读 #2626、#2598、#2557 的票面和评论。

执行前 `df -h`：Mac 根卷可用 38 GiB，AgentStorage 可用 20 GiB；Orb 原生盘可用 37 GiB。完整读数见 `logs/df-mac.log`、`logs/clone.log`。Orb 原生盘稀疏浅检出；Lean 4.36.0 由 `scripts/fm_env.sh` 选取。首次复制尚未完成时误启动了 Lake，其在任务副本中试图物化依赖，未编译 Mathlib；已终止该尝试。最终将金源以只读 bind 挂到本任务 `formal_math/.lake/packages`，实际挂载标志 `ro`。用 `lake env lean` 仅编译需要的主干模块和草稿；Mathlib 使用既有产物。未运行七步闸门。

## 逐组结论

下表路径相对于 `draft/formal_math/`。建议值在相应证据经非作者核对及入库后生效；起草本身不改台账。

| 组 | 结论及定位 | 输入和检查 | audit_status 建议 |
|---|---|---|---|
| B-1 | 起草：`Chan.Audit.Separation.Fm80LevelRules.threeMainlineRules`、`Chan.Audit.Separation.Fm80LevelRules.threeLiteralReadouts`，见 `Chan/Audit/Separation/Fm80LevelRules.lean`。不限、九段和固定层三段首尾分别为 10、9、3。 | 同一组点 K 线经 `klineOverlapBase`、`Center.window?` 与三条 `BlockRule` 计算，字面段数来自九段覆盖。两条已过类型检查。另在 `Chan/Audit/Math/Fm80LevelLiteral.lean` 证明 `Chan.Audit.Math.Fm80LevelLiteral.refuteLiteralLevelAgreement` 和 `Chan.Audit.Math.Fm80LevelLiteral.literalThreeSeparate`，均已过类型检查。 | 入库后建议 `已分离`，主证据为 `Chan.Audit.Separation.Fm80LevelRules.threeMainlineRules`。 |
| B-2 | 基线已有，维持：`Chan.Audit.Math.LiteralRefutations.refute_b2_reply019ConnectedThreeAlwaysOverlapLiteral`、`Chan.Audit.Math.LiteralRefutations.refute_b2_reply019NoBoundaryOnlyOverlapLiteral`、`Chan.Audit.Math.LiteralRefutations.refute_b2_lesson67SameUpSegAlwaysOverlapsLiteral`。 | 已在基线复核签名与构造，依次为无闭交三段、仅触边三段、七笔上线段中相邻向上笔不交。使用独立字面组件，未接主干成段；不当成新增见证。该基线模块已类型检查。 | 维持 `已否证`。 |
| B-3 | 基线已有，维持：`Chan.Audit.Math.LiteralRefutations.refute_b3_literalThirdDisjointFromOscillation`。 | 已在基线复核，从核 `[10, 20]` 与 `15, 30, 20` 两段得含等号的第三类买点与触核同真。仅否证该互斥命题，不覆盖组题名所列其他等号谓词。该基线模块已类型检查。 | 维持 `已否证`。 |
| B-4 | 起草：`Chan.Audit.Separation.Fm80Decomp.sameRawThirdSellSeparates`，见 `Chan/Audit/Separation/Fm80Decomp.lean`。同规则下两个塔都合法，只有合并首九段的塔通过局部规范检查；原始切点 15 在拆分塔是真三卖，在合并塔不是。 | 十五段由点 K 线生成；两组切点经 `LevelTower.stages?`、`ValidDecomp` 与 `Decomposition.ofTowerStage?` 检查。两个账本都从各自塔顶段表取实际端点和首个最大延伸枢；观察起点都是 0。切点 15 对应上层切点 5 和 3。已过类型检查。 | 一般分离证据入库后建议 `已分离`；与附录第 5 项的历史判例状态分别登记。 |
| B-5 | 起草：`Chan.Audit.Separation.Fm80Base.firstCentersFromOneFeed`，见 `Chan/Audit/Separation/Fm80Base.lean`。线段基底无首核，分型直连首核为 `[4, 9]`，K 线重叠为 `[2, 9]`，逐成交为 `[0, 1]`。 | 24 笔构造成交，同源分成六组，每四笔取高低聚合成一根 K 线。四个主干适配器输出的裸段表通过 `firstSeedFrom` 与 `Center.window?` 求首核。已过类型检查。 | 入库后建议 `已分离`，证据限于主干四个适配器。不把 K 线段适配器当成原始三根 K 线直接求交，也不把逐成交适配器当成三笔同价字面判据。 |

## 计划附录第七节

| 条目 | 结论及定位 | 输入和类型检查 |
|---|---|---|
| 1：全包络和 Z 段包络 | 起草：`Chan.Audit.Separation.Fm80Centers.fullHullVsZ`，见 `Chan/Audit/Separation/Fm80Centers.lean`。同两枢按全包络判向下扩展、按 Z 段包络判向下分离，分歧在是否扩展，不在涨跌方向。 | 8 个点价经 K 线重叠基底得 7 段，取 `[0, 4)` 与 `[4, 7)`；没有手填核或外缘。已过类型检查。 |
| 2：上级方向与奇偶 | 起草：`Chan.Audit.Separation.Fm80Centers.directionVsParity`。按方向取来源首下标 `[0, 4, 8]`，按相对成核首段的偶数下标取 `[0, 8]`。 | 十二段可有跳空的交替底层段表，经默认九段规则检查切点 `[0, 4, 8, 11]` 合法，再粗化和成核。已过类型检查。 |
| 3：上级旧扫描和正式三类事件 | 起草：`Chan.Audit.Separation.Fm80UpperScan.oldScannerOutsideCandidates`，见 `Chan/Audit/Separation/Fm80UpperScan.lean`。旧 S0 在上层 `stop = 3` 的中枢上从 `k = 6` 走扩展分支，`thirdAt` 为假，现行扫描未命中。 | 从既有底层反例的价位形状构造 32 个底层段，再经合规块切点粗化成 10 段。四段块含可验的前导缺口，保持上层区间和起笔方向。已过类型检查。 |
| 4：固定分解下双条件 | 起草：`Chan.Audit.Math.Fm80FixedExpansion.fixedWindowsSeparate`、`Chan.Audit.Math.Fm80FixedExpansion.refuteFixedCutEquivalence`，见 `Chan/Audit/Math/Fm80FixedExpansion.lean`。取固定九段三分，上层成核而无离开后的两枢扩展；固定七段整块，前后枢 Z 段波动相交且命中扩展，但只产出一个上层段。 | 两条点 K 线折线来自 #2476 的同核九段与七段扩展样本，分别验证固定塔合法性。上层成核读真实粗化段；扩展用主干 `departureIndex?`、`firstSeedFrom`、`expandsWith`，同时在七段样本复算 `earlyTimingPullback` 与两外缘闭交。已过类型检查。 |
| 5：第 54 课的同图双分解 | 未决。已读博文正本两幅原图及两种写出的括号分法。未取得能区分成枢与首次回试所需的原始分钟 K 线、逐段端点表及末段内部三段资料。 | 仓内 `FM60A-026`、`FM60A-027`、`FM60A-028` 均标「仓内没有」。第一种三个括号段从 `d1` 起，第二种从 `d2` 起；把这两段局部观察窗直接当全图塔，违反 `LevelTower.anchored`；把第一种 `g0d1` 填成一个已完成块又碰到九段规则的至少三段约束。宜取得可核数据后，先在同一全图地址表中明确前导次级段的保留和两个局部观察窗，再比较同一 `g7`。 |

第 20 课和第 54 课均回核仓内博文正本的作者区段及行内注，草稿文档串未新添逐课逐行引文。附录第 4 项的普遍否证有明确两侧：固定塔实际成核，对比同底层段表中前枢正式离开的两枢波动扩展。把「波动相交」放宽到任意两枚重叠窗口，会成为另一个命题。第 54 课两图可核转折标签和两值相等关系，但不能将像素估价、特别是末段内部走势，当作原始输入。

## 既有见证如何归档

按 #2557 最后一条补记，B-1 等见证的全限定名已由 #2574 登记，原有文件继续在 `ChanTest/`。推荐保留原入口，只把真正承担审计分离且没有完整基线证明的陈述独立写进 `Chan/Audit/Separation/`，由现有 `Chan/Defs/` 或允许依赖的 `Chan/Proofs/` 重新求值。直接从审计模块引用 `ChanTest` 的名字会被 runner 的 `IMPORT_EDGE` 拒绝；若搬走原定理而不留回归入口，会破坏原全限定名及其引用；若把同一断言无差别重述两遍，会增加漂移点。基线 `precheck.py` 允许 `audit` 角色添加本次采用的 Math 和 Separation 路径，审计分层规则允许这两层导入主干定义、字面声明、证明层及审计层。此处仅核规则源码，未执行闸门。

复核所得差别：

1. `ChanTest.Closeout2320Regressions.w10a_even_block_before_another` 只证两段几何粗化同方向，注释明说不保证 `noCapRule` 合法。附录第 2 项另证合法三段塔上的两种筛选结果。
2. `ChanTest.Closeout2320Regressions.w10b_legal_nonpreferred_seed_split` 只有九段的块语言，不读信号。`ChanTest.Fm2597SmallToBigWitnesses.eval_T6_strongest_and_third_relation` 直接给两个账本，不是两座合法塔。本次 B-4 计算至同一原始切点。
3. B-5 的 W14/W15 联合回归在基线中的真实全名是 `ChanTest.Closeout2321Regressions.w14_15_fractalDirect_and_klineOverlap`，清点把它误作 `w14_w15_base_builders`，票评论的转录也不是源码名。它对两套基底用了不同输入。
4. `ChanTest.Fm2555CasesWitnesses.case054_d0_all_agree`、`ChanTest.Fm2555CasesWitnesses.case054_d1_all_agree` 以及 `ChanTest.Fm2597CasesAndReachWitnesses.eval_T7_054_depth0_no_prior_center` 不是历史 `g7` 的双分解，不迁作该证据。
5. `Chan.Proofs.ScanLoopTight.scanHitS0_tight_ne` 对底层十段判例给出 `k = 6`，本次重新在经塔生成的上级层验证。附录第 4 项沿用 #2476 样本，不依赖 `ChanExplore` 的接口；调查没有发现这两条具体见证已在基线的审计层。

## 受锁声明建议与待证项

现有 B-1 字面函数只吃 `baseLevel` 与 `segCount`，不能表达不重切、波动包络或升层后真的成核。建议保留其锁定签名与标签级名分，给台账分开登记字面否证及主干分离。当前见证都可在审计层表达，不需新增 `Chan/Audit/Literal` 声明。若后续要冻结附录第 4 项的普遍命题，应另走 `decl` 角色，显式带固定切点与实际粗化段输入，并明确波动侧是否要求核分离、正式首次离开及后枢；不能复用只吃自然数的 B-1 字面函数。历史第 54 课的缺口先是数据和局部视图的接法，不是缺一个标签命题。

没有留 `sorry` 的陈述。基线类型检查记录见 `logs/baseline-build.log`，交付检查记录见 `logs/round2.log`、`logs/round5.log` 的中枢文件行、`logs/round6.log`、`logs/upper-scan-final.log` 与 `logs/fixed-expansion-final.log`。该两条终检日志对应最终文件；其他轮次只用于定位改稿。

Orb 只读挂载及本任务临时目录已清理，日志见 `logs/cleanup.log`。

## 起草文件 SHA-256

```text
95b74470575a3d5c5e3297bdb1ddb05e1d3990a3078b41f0be5dad565fbe210d  draft/formal_math/Chan/Audit/Math/Fm80FixedExpansion.lean
d83764665713673e2df14bdaa20c5c20c758a1030c857c71ba730e0cdcd64f46  draft/formal_math/Chan/Audit/Math/Fm80LevelLiteral.lean
603117df3fcdffa8e1882570e095ec902b49cbec0840ffa27bffc6bb217e9625  draft/formal_math/Chan/Audit/Separation/Fm80Base.lean
bb9450d78d4e5cd4e8c3fd62cf4337e6feb089bfeafcc81cc406a9350732c913  draft/formal_math/Chan/Audit/Separation/Fm80Centers.lean
8594ec620aaa1c7271ceddb11d62e73766453c56ed7cc266f973196252603609  draft/formal_math/Chan/Audit/Separation/Fm80Decomp.lean
4cc08f98c8fd80cc69050eaa72d75bcfb2e826dfa899d0aa07cb900da935fc41  draft/formal_math/Chan/Audit/Separation/Fm80LevelRules.lean
ebaa6b87413a7b68204566a5a6a4b52bb278608f6e869c84706848de742e5c21  draft/formal_math/Chan/Audit/Separation/Fm80UpperScan.lean
```
