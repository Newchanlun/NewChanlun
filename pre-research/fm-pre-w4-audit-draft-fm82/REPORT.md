# FM-82 买卖点审计见证起草（#2628）

基线 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`；任务书 `40e6da81f92c85a2a50eeb6f013a04b766a1529a`，SHA-256 与任务书指纹一致。逐条复核依据为 #2628 票面与全部评论、#2598 第 1 至 3 项、#2557 票面与补记，以及清点镜像 `42349b247f9c67d510421ed94202e91dc9cdefb7`。总计划与附录路径来自票面；本稿以票面列明的六条附录事项为范围。

## 开工磁盘

macOS `df -h`：

```text
Filesystem            Size    Used   Avail Capacity iused ifree %iused  Mounted on
/dev/disk3s1s1       926Gi    15Gi    38Gi    29%    459k  398M    0%   /
devfs                208Ki   208Ki     0Bi   100%     721     0  100%   /dev
/dev/disk3s6         926Gi    11Gi    38Gi    22%      11  398M    0%   /System/Volumes/VM
/dev/disk3s2         926Gi    15Gi    38Gi    29%    1.8k  398M    0%   /System/Volumes/Preboot
/dev/disk3s4         926Gi   932Mi    38Gi     3%     507  398M    0%   /System/Volumes/Update
/dev/disk1s2         500Mi   6.0Mi   483Mi     2%       1  4.9M    0%   /System/Volumes/xarts
/dev/disk1s1         500Mi   5.6Mi   483Mi     2%      38  4.9M    0%   /System/Volumes/iSCPreboot
/dev/disk1s3         500Mi   596Ki   483Mi     1%      60  4.9M    0%   /System/Volumes/Hardware
/dev/disk3s5         926Gi   843Gi    38Gi    96%     16M  398M    4%   /System/Volumes/Data
map auto_home          0Bi     0Bi     0Bi   100%       0     0     -   /System/Volumes/Data/home
/dev/disk7s1         931Gi   911Gi    20Gi    98%     12M  212M    5%   /Volumes/AgentStorage
/dev/disk2s1         5.0Gi   2.4Gi   2.6Gi    48%      64   28M    0%   /System/Volumes/Update/SFR/mnt1
/dev/disk5s1         520Mi   421Mi    96Mi    82%    2.0k  982k    0%   /Volumes/DuoPlus 1.0.25-arm64
/dev/disk3s1         926Gi    15Gi    38Gi    29%    459k  398M    0%   /System/Volumes/Update/mnt1
OrbStack:/OrbStack   115Gi    79Gi    36Gi    69%       0     0     -   /Users/silencehan/OrbStack
```

OrbStack `df -h /var/tmp`：原生盘 116G，已用 80G，可用 37G。

## B-11 与附录第 1 至 4 条

| 条目 | 结论、输入与全限定名 | 类型检查 |
| --- | --- | --- |
| B-11 固定首对 | 起草见证。五段交替不共端，窗口 [0, 3) 由 `Center.window?` 生成；同一位置结构事件为真而固定首对为假。 `Chan.Audit.Separation.Fm82ThirdPoints.fixedPairSeparates`、`Chan.Audit.Math.Fm82ThirdPointRefutation.refuteFixedPairUnderAlternating`。 | `logs/B11.log`，通过 |
| 附录 1 | 起草判例。取 g0、d1、g1、d2、g2 为 19、12、16、6、10，再将 g2 改为 12 作相触对照。`Chan.Audit.Cases.Fm82Lesson54.counterfactualFourLegSell`、`Chan.Audit.Cases.Fm82Lesson54.equalBoundaryStillOscillates`。四段及相触下标均由主干求值，非原图复算。 | 通过 |
| 附录 2 | 起草见证。折线 9、5、8、1、2、3；末两段同向。位置 2 和 3 形态均真，位置 3 通过时序门但不能接替位置 2。`Chan.Audit.Separation.Fm82ThirdPoints.firstShapeDoesNotFallThrough`。 | 通过 |
| 附录 3 | 起草见证。折线 1、8、4、9、3、10、9；同一核、段表和真实端价，起价 3 在前序凸包内但不在核 [4, 8] 内，正式几何真，固定核模板四种开关组合均假。`Chan.Audit.Separation.Fm82ThirdPoints.templateAndGeometry`。 | 通过 |
| 附录 4 | 既有并起草审计重述。分别变化起价、是否入账、层深；`Chan.Audit.Separation.Fm82ThirdPoints.destroyedButEntryOutside`、`Chan.Audit.Separation.Fm82ThirdPoints.destroyedButNotListed`、`Chan.Audit.Separation.Fm82ThirdPoints.destroyedButOnlyPseudo`。 | 通过 |

台账建议：上述审计文件落地后 `audit_status: "已分离"`。证据建议用上表全限定名。第 54 课第 24 行核对的是 `docs/chanlun/text/blog/054-第54课.md` 正本：作者题署第 12 行，正文界线第 76 行；第 24 行没有行首或行内编者注，反事实末句为「当然，如果前面d1>g2，那g2就是第三类卖点了。」Lean 文档串不增加课行号。原文 g2 等于 d1 的走势与反事实分别计算。

归档建议：保留 `ChanTest.Closeout2320Regressions.w19a_third_segment_is_leave_current`、`w19b_third_segment_leaves_up_current`、`w16_breakout_retest_switches` 作回归；`ChanTest.Fm10bChoiceCases.B4Witness`、`B4Counter`、`missingStart`、`missingRecent`、`missingDepth` 同理先留。审计道自含重述构造，不向测试道反向导入。固定首对的具体对照留在分离道，B4Claim 的全称否证进 Math 道；三个缺门回归的相应审计断言不把信号门退化成结构门。若收尾选择只在台账登记已有测试名，内核证据仍有效，但没有审计模块入口，且不会补出附录第 1 至 3 条的新增断言。若选择移除重复测试，须另查直接下游导入和原名使用；本稿不删、不改既有测试。

环境：采用任务专属挂载点绑定金源后单独重挂只读，`findmnt` 确认 `virtiofs ro`；使用 `scripts/fm_env.sh` 解析 Orb Linux 已安装的 Lean 4.36.0。基线依赖按导入拓扑用 `lake env` 下的 Lean 直接精化项目模块，外部只读预编译产物，不运行 Lake 的构建目标，不编译 Mathlib 源码。起草文件均用 `lake env lean` 检查。

## B-10 与附录第 5 条

| 条目 | 结论、输入与全限定名 | 类型检查 |
| --- | --- | --- |
| B-10、附录 5 | 起草见证。`Chan.Audit.Separation.Fm82SecondBuy.v4WeakButV1Rejects` 及 `Chan.Audit.Separation.Fm82SecondBuy.bothPassWhenLowHolds`。构造折线 21、26、22、28、18、20、16、19、14、17、13，从同一行情取两个枢及已完成下跌趋势。连接窗 [3, 4] 的端点差为 10，离开窗 [7, 8] 的端点差为 5，且创新低。主干 `divJudge`、`isFirstBuy` 与独立段对读取共同产生三价 14、17、13；版本四报弱档，纯位置条件成立，不破低条件失败。只把 13 换为 15，两臂均真，版本四报次强。 | `logs/final-lean.log`，通过 |
| 原锁定存在陈述 | 未决。`Chan.Audit.Literal.b10_v1AndV4Separated` 的载体必须同时构造与两臂无关的 `isFemaleFirstKiss`。主干没有把该均线语境接入本段表的读取接口，所以不以常量或自由布尔填它。 | 此陈述未写入起草文件 |

台账建议：当前 `audit_status` 保持 `null`，先登记上表两条已算分离证据。现行 B-10 的精确命题明确指向旧字面存在陈述；若冻结者接受由主干见证替代这一验收指针，或采用下面只增不改的字面接口，建议将状态改为 `"已分离"`，不要把均线臂也写成已审。新观察账用同段表的窗口、完成块证书和行情计算出的块合法性；没有声称这组价格由现役规范塔自动产出。此例不区分回试盘整背驰与稳妥操作中的其他后继动作，也不处理无本级一买的锚。

建议由 `decl` 评审追加独立的结构载体：`structure B10StructuralPair where firstBuyLow : ℚ; firstBounceHigh : ℚ; retestLow : ℚ`，审计存在陈述只接受读取器 `b10StructuralPair? (d : Decomposition ℚ) (recipe : ForceRecipe) (h : List ℚ) (cut : Nat) : Option B10StructuralPair` 的返回值。读取器从 `isFirstBuy d (divJudge recipe .strict h) (cut-2)`、同层已完成上、下段和三个实际末价取得。读数存在后，`b10_v4PositionFromStage` 检查反弹价高于锚低且回试低于反弹，`b10_v1NoBreakFromStage` 另外检查回试不低于锚。现有 B-10 均线载体保留为标签级条件表达；均线臂的实算需要另定吻的下钻语境、均线及前男上位最低价读取器。以上只提议签名和方向，不新增受锁文件。

## B-12

| 条目 | 结论、输入与全限定名 | 类型检查 |
| --- | --- | --- |
| B-12 | 起草见证。`Chan.Audit.Separation.Fm82WeakSafety.firstBuyAndBreakEvenByFormation`、`Chan.Audit.Separation.Fm82WeakSafety.noStrictProfitByFormation`、`Chan.Audit.Separation.Fm82WeakSafety.noStrictProfitEvenWithoutDeadline`。价格前缀截至时刻 8，主干真实一买为真，买价 14。随后三段 14→12→14→11 经 `Center.window?` 成同级中枢 [12, 14]，成枢时刻 11；时刻 10 平价可出，时刻 11 只值 11。取 11 的常值延续时，任一未来时刻都无严格价差。 | `logs/final-lean.log`，通过 |

台账建议：落地后 `"已分离"`，录上表三个全限定名。证明的是同一条路径上 `WeakSafetySpec` 的期限内退出后件成立但强获利失败，不宣称任意读层器、任意路径上的弱规格成立，也不把任意手续费与成交执行等同于价格可达。基线的 W23 仍作期限接口回归保留，不用其按长度切换的读层器或空段买点充当此证据。如要新增通用字面强保证，建议用 `StageReader` 与真实信号，在同级成枢前提下把退出价格不低于买价改为严格高于买价；先冻结是否带期限及交易成本，本稿无需新增锁定声明。

## B-13

| 条目 | 结论、输入与全限定名 | 类型检查 |
| --- | --- | --- |
| B-13 | 起草见证。`Chan.Audit.Separation.Fm82Oscillation.oscillationWithoutAnyClass`。在 #2555 的正深度数字化构造后追加 155、149、156，按 `sameLevelRule 0 noCapRule` 认证五个三段块，规范塔合法且深度 1 提取成功。在切点 4，同一分解的在线和确认震荡买为真，一、二、三类买卖六项及类三买卖两项均假。 | `logs/final-lean.log`，通过 |

台账建议：落地后 `"已分离"`，录上表全限定名。不由信号归类推出震荡买必然获利，也不把此样本写成对所有结构切点完备性的证明。既有 W20a 至 W20c 与方向翻转继续保留作各自接口回归，不移入也不作本条的替代证据。

## B-14 与附录第 6 条

| 条目 | 结论、输入与全限定名 | 类型检查 |
| --- | --- | --- |
| B-14、附录 6 | 起草判例。`Chan.Audit.Cases.Fm82BottomThirdSell.thirdSellThenNonBreakingSecondBuy`。复用不破底折线，同一段表的旧、新观察账分别取末枢窗口 [4, 8) 和 [4, 7)，核都为 [18, 19]。新账切点 8 的实际力度一买为真；旧账切点 9 的结构破坏、几何及正式三卖为真；新账切点 10 的二买为真且报次强。紧邻三卖的一段从 17 到 15，实际段低 15 大于一买低 14，主干单枢续势前瞻亦为假。 | `logs/final-lean.log`，通过 |
| 既有字面陈述 | 起草见证。`Chan.Audit.Cases.Fm82BottomThirdSell.integerProjectionExact`、`Chan.Audit.Cases.Fm82BottomThirdSell.computedScenarioSeparates`、`Chan.Audit.Cases.Fm82BottomThirdSell.literalSeparationFromHistory`。五个整数从核、离开、反弹和回试的已算价格得到，背驰布尔来自主干 `isFirstBuy`；同一样本满足既有存在陈述。 | 通过 |

台账建议：落地后 `"已分离"`，以 `thirdSellThenNonBreakingSecondBuy` 与 `literalSeparationFromHistory` 为主证据。结论只覆盖紧接三卖的下一段，且正式三卖与二买的观察起点不同，不把它写成同一观察账同一切点的冲突，也不推断更长窗口一定不破底。无需新增锁定声明。

## 观察及验收边界

1. 已逐项重读基线 `SignalsAndLevels.lean` 的 B-10/B-14 载体及谓词、`Center.lean` 与 `Points.lean` 的候选与信号、`Phase.lean`、`Liveness.lean`、本票五项台账与历史修订。清点主方向成立。B-10 最接近旧回归 `ChanTest.Fm2597AuditCandidatesWitnesses.firstTrueWeak` 的一买仍用恒真力度；`eval_T2_break_with_consolDiv` 和 `eval_T5_break_without_consolDiv_split` 不提供本级一买实证。B-11 的 W19a/W19b 没有显式判否 `Center.thirdAt`，本稿判例补验。B-12 原 W23 不能将无期限单路径后件当成全路径规格。B-13 原有震荡记录也没有在本例条件下断言全六项信号为假。B-14 原字面载体并非不可桥接：字段虽允许自由输入，本稿实际用已算数据填充。
2. #2557 的回链已登测试全限定名，是否移走仍留给冻结；本稿给出并行归档方案，不把原测试重命名。基线 `verification/precheck/precheck.py` 的 `ROLES` 允许 `audit` 角色改 `Math`、`Separation`、`Cases` 与 `ChanTest`，不允许改台账。基线 `verification/runner/run.py` 的 `allowed_edge` 禁审计道导入 `ChanTest`，允许本文新增文件之间以及对主干定义、字面道的导入。现有测试留在原位置能保住既有回归和台账指针；独立审计文件用有效的新陈述避免逆向依赖。
3. 以上属于类型检查过的草稿。未运行七步闸门、未作非作者核验；是否正式冻结、选何种档案迁移和台账写入由下游负责。所有受锁声明和两份台账未改。起草中仅用 `decide` 或 `decide +kernel` 完结具体有限断言；B4 全称否证从已算反例推出，B-12 无期限无严格收益由有界前缀和常值后缀推出。
4. 总计划和附录原件在本 Orb 工作环境的票面路径不可读；附录条目采用 #2628 票面逐条列出的范围。正式引用仅用已核作者归属的第 54 课反事实。其余章节的证明不依赖新引文。

## 留 `sorry` 的完整陈述

无。

## 起草文件 SHA-256

```text
fa8a41ef71b62903866e38f33c93999c135d85842cc267448869cee07faf4ff5  draft/formal_math/Chan/Audit/Cases/Fm82BottomThirdSell.lean
cff98fbc582c5512a202766f9effd7e4b8d2e6510de12181d3f3f3135b09df10  draft/formal_math/Chan/Audit/Cases/Fm82Lesson54.lean
01ded19048c3eb9927a8f35dcae4beed2f39c7234037a1b7c9469b191b4000f2  draft/formal_math/Chan/Audit/Math/Fm82ThirdPointRefutation.lean
da6ab09c315af12da5362134da568b2ff6eb436258a9bdf7ddc0052bb67e998a  draft/formal_math/Chan/Audit/Separation/Fm82Oscillation.lean
96d3c14d18ecee477e255dd99a40f9f32fe11e576ef1286dc543243f52ffac12  draft/formal_math/Chan/Audit/Separation/Fm82SecondBuy.lean
2c32b41bf2ccab4970a7c7cab677f86cf8b647531e1fcc9f062fcb83e39efa29  draft/formal_math/Chan/Audit/Separation/Fm82ThirdPoints.lean
f5254e8e90da55054151be07238e03a70ea1149f9fb8e2d65431f1db1d95c149  draft/formal_math/Chan/Audit/Separation/Fm82WeakSafety.lean
```
