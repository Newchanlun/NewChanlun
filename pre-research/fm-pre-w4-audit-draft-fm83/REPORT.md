# FM-83（#2629）审计见证起草报告

基线：`37cb70ab3d02c490e6c244e5d694de530c5bad6b`。工作目录：`/var/tmp/fm-pre-w4-audit-draft-fm83/`。任务书与清点报告的 SHA-256 均与给定值一致。仅起草，不改受锁模块及台账，不跑七步闸门。

## 起始磁盘情况

```text
Filesystem      Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s5   926Gi   858Gi    24Gi    98%     16M  249M    6%   /System/Volumes/Data
/dev/disk7s1   931Gi   912Gi    19Gi    98%     12M  201M    6%   /Volumes/AgentStorage
Filesystem      Size  Used Avail Use% Mounted on
/dev/vdb1       116G   93G   23G  81% /
```

## 逐组复核与起草

| 条目 | 结论、输入和范围 | 证据、检查、台账建议 |
|---|---|---|
| B-15 | 起草。W13a 同一有理价前缀、同一有观测证明的四段帧及同一力度窗，单枢盘背为真且趋势背驰为假。旧 `ChanTest.Closeout2322Regressions.w13` 和 `w13_combined` 分别确认两类盘背成立，未作本项同帧对照。 | `Chan.Audit.Separation.Fm83Consol.b15_singleCenterConsolNotTrend`，通过。合入后建议 `已分离`。 |
| B-16 | 起草。W13a 同一前缀在线为真：追加 `[8]` 确认；追加 `[12,8]` 虽落核但先刷新高点而不确认；追加 `[10]` 未刷新却仍未越沿。另证用事后谓词推出其已检查的越沿是取回前提，以及该真值不能仅由前缀产生。 | `Chan.Audit.Separation.Fm83Consol.b16_samePrefixDifferentConfirmation`、`Chan.Audit.Separation.Fm83Consol.b16_postHocCannotBePrefixSignal`、`Chan.Audit.Separation.Fm83Consol.b16_confirmationUsesOwnReturnGuard`，通过。合入后建议 `已分离`，将 `DivergenceObs` 原有两条声明明记为标签级，不用作行情证据。 |
| B-17 | 部分起草，原典两种强弱保证的直接对照仍未决。趋势反模型用九点前缀和无限延拓：核上沿 7，价格此后在 9 和 8 间交替。主干趋势背驰、活性、惯性、两种回复约束及最近枢配准成立，经验越沿假设不成立。另在同一单枢样本上证明跳穿核不等于落核。两证既不比较早期三种后继结局，也不复述带预算的 D2 命题。 | `Chan.Audit.Math.Fm83Return.b17_trendNeedNotReturn`、`Chan.Audit.Separation.Fm83Consol.b17_crossingNeedNotTouch`，通过。整体保留 `null`，先登记两条证据；不因越沿反模型填写 `已分离` 或 `已否证` 来覆盖强弱保证缺口。 |
| B-18 | 起草。第一个构造段表的末枢在原始坐标 8 结束，独立离开窗为 `[8,9]`，追加 11 接受 `.divergentExit`。W16 延拓的上涨完成块在末枢覆盖结束处切断，原候选离开被计入末枢，接 `.reverseThird`。另用 W1 大级实际选出的窗，证相邻上涨和盘整在时点 12 衔接，但三标签全假。 | `Chan.Audit.Separation.Fm83Windows.b18_independentDivergentExit`、`Chan.Audit.Separation.Fm83Windows.b18_directReversalWithoutIndependentExit`、`Chan.Audit.Separation.Fm83Turn.b18_finishedTurnWithoutThreeLabels`，通过。合入后建议 `已分离`，限现行分类器，不补写 c 必须含次级枢的全称规格。 |
| B-19 | 起草。同一原始价格和同一逐段表、同一由成核三段决定块合法性的规则、两种合法的末枢之前覆盖。第一枢不纳入或纳入触核桥段，前窗分别 `[3,5]`、`[4,5]`；后窗均 `[8,9]`。端点差分别为 8、2 对 7；同一势、同一侧别的 `divJudge` 由真变假。不推算实际回拉幅度，不声称规范算法会同时选两种分法。 | `Chan.Audit.Separation.Fm83Windows.b19_twoLegalDecompositions`，通过。合入后建议 `已分离`。 |
| B-20 | 起草两份。W17a 同源跳层等跨度在下层存在时获主档接纳、被严格档拒绝。另一组三层 W1 段表逐级收缩到 0 层，记录均从主干计算。第 1 层实际转折且没有本级背驰，整体合法，因此直接否定全称加强式。 | `Chan.Audit.Separation.Fm83Nest.b20_mainAndStrictSeparate`、`Chan.Audit.Math.Fm83NestLiteral.b20_marketTraceChecks`、`Chan.Audit.Math.Fm83NestLiteral.refute_b20_everyValidNestChainHasAllSameLevelDivProposal`，通过。合入后建议 `已分离`，同时单列全称已否证。 |
| B-21 | 起草归档。#2479 重述 W1、W3、W2 三例，小级背驰触发与大级反向三类标签分别为真/假、真/真、假/真。另对 W1 算出 `TurnWithoutSameLevelDiv`，低层闭去待定段后小级触发是假而本级无背驰转折仍真。双层帧按真实前缀构造，不冒称规范塔；也不把大级末枢标签直接等同于文献所说第二中枢。 | `Chan.Audit.Separation.Fm83Turn.wit_C3_smallDiv_not_implies_reverseThird`、`Chan.Audit.Separation.Fm83Turn.wit_C3_smallDiv_and_reverseThird_both_true`、`Chan.Audit.Separation.Fm83Turn.wit_C3_reverseThird_not_implies_smallDiv`、`Chan.Audit.Separation.Fm83Turn.b21_smallTriggerWithoutBigDivergence`、`Chan.Audit.Separation.Fm83Turn.b21_bigTurnWithoutSmallTrigger`，通过。合入后建议 `已分离`，证据限帧接口，同源规范两层塔另核。 |
| B-22 | 起草主干分离，字面存在命题仍未决。同一八段表在 6 段边界上形成前景为真，选定的单枢完成块只分类为盘整；覆盖两枢的八段完成块分类为上涨，已不走单枢前景接口。该接口算的是实际顺向推进，不算非背驰力度。 | `Chan.Audit.Separation.Fm83TrendKind.b22_formingAndFinishedSeparate`，通过。若按主干阶段分离登记，合入后建议 `已分离`，须写清字面债；若保留当前台账对字面命题的硬义务，建议暂留 `null`。优先保留 `null`，直到硬义务被拆分或补证。 |
| B-23 | 已有。有限的初始向上走势接无缺口下降连接，再接无限阶梯下移的实三段成核序列。该证书只否定不带活性的无条件高一级震荡；不是主干带活性正向定理。 | `Chan.Audit.Math.LiteralRefutations.refute_b23_unconditionalHigherCenterWithoutLivenessLiteral`，基线模块构建成功。保留现值 `已否证`。 |

## 附录第七节

| 条目 | 结论 | 可用证据及其边界 |
|---|---|---|
| 1. 事后确认下的循环性 | 起草并通过 | `Chan.Audit.Separation.Fm83Consol.b16_confirmationUsesOwnReturnGuard` 机检从 `DivConfirmed` 的前件取出它已测试的返回事件；`Chan.Audit.Separation.Fm83Consol.b16_postHocCannotBePrefixSignal` 另以相同前缀、不同后缀否定前缀函数能同时给出两个确认值。这是定义包含结果与信息时序，不是对市场动力学的循环因果解释。 |
| 2. 区间套字面档与主档 | 两种读法分别完成起草并通过 | 主干 `StrictNestedDivChain` 对 `NestedDivChain`：`Chan.Audit.Separation.Fm83Nest.b20_mainAndStrictSeparate`。锁定全称式：`Chan.Audit.Math.Fm83NestLiteral.refute_b20_everyValidNestChainHasAllSameLevelDivProposal`。不裁定附录指哪一项。 |
| 3. 终结三分不穷尽 | 起草并通过 | `Chan.Audit.Separation.Fm83Turn.b18_finishedTurnWithoutThreeLabels`。上涨块与相邻盘整块由 `Finished` 提供独立完成证据；时点 12 的大级真实比较窗已提供，不是不给分析器或故意错配窗导致三个标签都假。结论针对端点差配方与该组帧。 |
| 4. B-23 证书 | 主干已有，未重述 | `Chan.Audit.Math.LiteralRefutations.refute_b23_unconditionalHigherCenterWithoutLivenessLiteral`。 |

## 归档与声明建议

* #2557 的三条评论确认 PR #2574 已把历史见证定位登记入两份台账，但是否搬审计层仍留裁。建议两种用途并存：把真正的并列口径见证重述到 `Chan/Audit/Separation`，保留 `ChanTest` 的历史/回归；反模型按 `Chan/Audit/Math` 归档，过冲 D2 继续留 `ChanTest`，因为依赖 `ChanDyn`。以测试层引用替代重述可免复制，也保留内核检查，但审计目录没有证书，会继续留下目录层差额。此次优先给出重述版，归档入库后如需去重，只能把依赖改成 `ChanTest` 导入审计层，不能反向。
* 基线 `verification/precheck/precheck.py` 第 34 至 37 行的 `audit` 路径允许本批所有落点；`verification/runner/run.py` 第 2733 至 2782 行的 `allowed_edge` 允许审计层导入定义、证明、审计层，禁止导入 `ChanTest` 或 `ChanDyn`。本批使用前者，没有引用后者。台账留待 `decl`；未用普通 Lean 类型检查冒充这两套门禁。
* B-17 强保证缺已绑定塔/切点的后继事件接口。建议声明名 `Chan.Audit.Literal.b17_trendDivForcesStrongOutcomeLiteral`，签名口径为：对 `r : BlockRule`、`analyse : DivAnalysis r`、`depth since : Nat`、`prefix : List ℚ`、共享前缀的无限价格路径、方向、`spec : ForceSpec` 和模式，如果 `TrendDiv r analyse depth since prefix side spec mode = true`，则存在严格晚于离开点的时刻，由同一价格路径及其塔的完成块读出「末枢升级，或高于原级别的盘整，或不低于原级别的反趋势」之一。三个后件要绑定末枢、层级与实际完成块，不能传入三个布尔。晚期收窄句建议先沿用 `Chan.Hypotheses.DivReturnsToCenterHyp` 的越沿、最近枢配准和更晚时刻口径，不再另立同义自由标签；若声明评审要求落核，则明确改用闭核两侧不等式并重新取证。两者均只作声明建议，不落 Lean 草稿。
* B-22 建议先保留 `UpTrendCandidate` 的标签级身份。形成前景只读三类事件、推进与非触核。`DivOnline = false` 也可能没有可比较窗，不能充当一次有效的非背驰判断。若继续冻结主干接入版，建议声明 `Chan.Audit.Literal.b22_formingAndCompletedSeparatedFromObservedFrame`，约束 `DivFrame`、同一段表观察边界、首枢后的正式三买以及存在实际、同向且已匹配的比较窗，用同一价格和明确力度配方得出该窗不背驰，并在同一观察边界上不成立完成上涨分类。未增声明，未把本批的主干前景代理见证写成字面证成。
* B-16 的 `b16_conflatedPostHocGuardExample` 是明示的错误拼接示例，不是作者定理；`b16_exAnteAndExPostSeparated` 也没有价格域。建议只在台账定位其标签用途，不强接自由布尔，也不要求改锁。B-20 则确有可核的转换：用相同历史分别求 `DivOnline` 和 `TurnWithoutSameLevelDiv` 写入三层记录，且另检查各原始跨度与目标时点，不需新字面声明。

## 观察

1. 清点所用本票定位按给定基线复读。B-18 的 W16 文档串虽保留历史名 `sep_trend_end_non_exhaustive`，陈述实际是反向三类为真，未证三标签全假。补出的 W1 结论有独立完成证据。B-21 的原归档对照是小级触发与大级反向三类事件，不能拿它替代 `TurnWithoutSameLevelDiv`；本次补二者的独立求值。B-22 的基线代理不读力度，不能从前景为真直接读出字面记录中的 `nonDivergentUpward`。B-23 主干证书仍用自包含字面段数据，表明锁定陈述不成立，不代替主干正向证明。B-15、B-17、B-18、B-19、B-21 基线未登记对应字面命题。B-19 的 `target_modules` 有旧简称 `Chan.Defs.Divergence`，实际在 `Chan.Defs.Dynamics.Divergence`；B-20 的旧简称 `Chan.Defs.Nesting` 同理。
2. B-20 全称加强式反例的同一头部价格序列来自 W1。顶、中、底实际观察跨度依次为 `[8,12]`、`[9,12]`、`[11,12]`，目标为 12。中层分解选出的比较跨度是 `[7,12]`，与该层观察跨度不同。顶层先前窗力度 4、离开窗力度 1；中层为 4 对 6；底层为 5 对 3。顶、底背驰，中层 `SmallDivTriggersBigTurn`、`TurnWithoutSameLevelDiv` 均成立。主干严格链在这组数据上也为真；它不要求每层背驰，和字面全称式不能混称。此处证明的是存在合法反例链，未否定存在其它可逐级背驰的链。
3. 使用任务书允许的只读绑定：金源挂在独立检出的 `.lake/packages`，实读挂载选项 `ro`。首次准备独占副本时因依赖复制未完即启动解析，产生并发写入本任务副本；重建副本时共享虚机磁盘只剩 560 MiB，已停止本任务的复制并清掉本任务残件，随后改用只读绑定。最终仅编译本包导入闭包，从预编译缓存读 Mathlib，没从源码编译 Mathlib；没改共享金源。Lean 4.36.0，固定基线的本包模块由 `lake env` 递归编译；草稿逐文件执行 `lake env lean`，用基线 `autoImplicit=false`、`relaxedAutoImplicit=false`。没有运行完整七步闸门。
4. 全部具体见证用 `decide` 或 `decide +kernel`；一般结论由具体读数或基线已有的代数证明接出。没有留 `sorry`。引述均用语义描述，没有新增博文课号引文。

## 起草文件的 SHA-256

```text
f5469f3d980f93056cb7ea2b72a04711ee78a0a52ee1a7b7255f686fa887d978  draft/formal_math/Chan/Audit/Math/Fm83NestLiteral.lean
62cbae45701045042ab328c278f252bba28d7868faece6ddedd64ad82e9af51f  draft/formal_math/Chan/Audit/Math/Fm83Return.lean
ca04a4f83df26429b0dce9066952c731f08f81d5c4a6c15a342cea0ee8a83717  draft/formal_math/Chan/Audit/Separation/Fm83Consol.lean
ef39225dce26c42775f320cc024087502d20a3fd044ba79c8073dbbb4a450115  draft/formal_math/Chan/Audit/Separation/Fm83Nest.lean
658337b5424c3315340bfb31bc5ef0abdc00c7ae0832eb271b933abbb7f7e1bb  draft/formal_math/Chan/Audit/Separation/Fm83TrendKind.lean
6a29e630a728cb4b7e66394e148926ab221e6d48bf2959846e579972212dfa59  draft/formal_math/Chan/Audit/Separation/Fm83Turn.lean
acde9eb1059a0392bf56470185a7cf8ec591b7dc39151889f5d7eb0b424ffcda  draft/formal_math/Chan/Audit/Separation/Fm83Windows.lean
```

公理依赖核对：草稿的 19 条公开定理及基线 B-23 证书只使用 `propext`、`Classical.choice`、`Quot.sound` 中的标准公理，无 `sorryAx`。无留 `sorry` 的陈述。本任务 Orb 检出、构建产物与只读挂载入口已清理。

复验入口：在 Orb 中依次使用 `scripts/checkout.sh`、`scripts/readonly-cache.sh`；由 `scripts/lean-task.sh deps` 按 `logs/build-readonly.log` 物化本包导入，再执行 `scripts/check-drafts.sh` 和 `scripts/probe-axioms.sh`。检查日志位于 `logs/`。最终按任务书镜像同步，镜像提交号在回报中。
