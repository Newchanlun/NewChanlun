# issue-2598: [task] FM-冻结差额清单：46 组机检反例、自由布尔对照、蓝图与 Challenge、门禁现状
URL: https://github.com/Newchanlun/NewChanlun/issues/2598

## BODY

Part of #2293

## 目标

承接 #2296 封闸审计查出的、不改受锁声明陈述因而不挡 #2296 关票的差额。本票是清单票：先把各项的范围与做法定清，做的时候按项拆子票。

## 背景

#2296 封闸审计（2026-12-07，主干 `2a84466a7c39fa2648c9824e885c6e912e8103cd`）的结论是三条验收依次为满足、部分满足、不满足。记录在 https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7482176753 ，完整报告在分支 `wip/fm-pre-research-mirror` 提交 `c0b5fc9289ed89dd1a59c8eb5ca220a1c1f244ae` 的 `pre-research/fm-pre-2296-seal-audit/`（`审计.md`、`logs/46组.md`、`logs/30组状态差额.md`、`logs/绑定判读.md`）。用户 2026-12-07 同意分两段：影响下游签名的事在 #2296 关票前定完，其余差额另开票。本票就是「其余差额」。

## 清单（各项的数字与分类出自审计报告，做之前逐项复核）

1. **46 组的机检反例与修复补齐。** 按 `Chan/Audit/` 与 `Chan/Defs/` 两个目录计：反例与修复都有的 6 组（2、3、7、9、36、38）；只有修复的 22 组（1、4、5、6、8、10、11、12、13、14、15、16、18、19、20、21、22、24、26、28、29、32）；只有反例的 2 组（23、42）；两者都没定位到的 2 组（17 是位置差额，反模型在 `ChanTest`；37 缺对应的 `Chan/Defs` 命题）；性质上不适用的 14 组。逐组判断：该组是否确有「原典漏洞或矛盾」需要机检反例；需要的补进 `Chan/Audit/`（已在 `ChanTest/` 的见证按 #2557 的补记判断是否移入）；不需要的写明理由。
2. **30 组实际审核状态为空、目标为「已分离」的登记。** 逐组核对差的是哪一种对照、归档或说明，补证据定位后更新 `audit_status`，或修正 `target_audit_status`。
3. **字面层用自由布尔或自由数值当输入的对照。** 审计点名的有 `DivergenceObs`（B-16）、`NestLevelRecord`、`B31PairwiseLeaveCase`、`SecondBuyCandidate`、`BottomThirdSellScenario`、`UpTrendCandidate`。逐个决定：重建成从构造出的行情独立得到的反模型，或在文档串与台账里明确定性为「标签级逻辑对照」并说明它能说明什么、不能说明什么。改这些声明会动声明锁。
4. **全节点蓝图与声明映射。** #2296 的目标里列了 Verso Blueprint。现在没有能查「节点依赖哪些声明、哪些是未证规格、正反见证在哪、锁边界在哪」的蓝图，也没有对应的一致性门禁。
5. **`ChanChallenge` 的业务清单。** 现在只有构建锚，语句比对门因此没有正式对象。
6. **十六道机械门禁的现状登记。** 第 7 至 10 道已按 #2312 的用户裁定改为报告；第 11 至 14、16 道是部分承担；第 12 道没有定位到作业。本票只把现状写清并提出哪几道值得补成硬门，不在没有用户决定的情况下扩门禁。
7. **有界终结的桥接定理。** `Chan.Proofs.DivergenceLimitsBoundedTerm.CarryCapBridge` 把关键一步放在前提里，文档串已如实写明。决定它留在证明层还是移到探索层，以及原命题的证明义务归哪张票。

## 验收

- 七项各有结论：做完（给 PR）、明确不做（给理由）、或拆出的子票号。
- 涉及改声明的经 `decl` 角色 PR 与非作者独立核验合入；不改声明的不动声明锁。

## 相关

- #2296；#2557 关于分离见证是否移入 `Chan/Audit/Separation/` 的补记；#2565、#2570。


## COMMENTS

### Comment 1 | https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7488177959 | 2026-12-07T16:10:24Z | xy7365527-lang
补记一项（2026-12-08，#2293 主控 Claude Fable 5.2）：#2296 的声明封闸复核（主干 `dacdab9ead1f96e4abd55bf39a8cc9207fd17d37`，裁定 `PASS`，记录在分支 `wip/fm-pre-research-mirror` 提交 `0dc1e5cb568261cdae424739f20fb6b4a5b1f524` 的 `pre-research/fm-pre-2296-seal-final/封闸.md`）另记了一条清单外的观察：

- `formal_math/Chan/Defs/Signal/Phase.lean` 第 76 行，`Decomposition.closingDir?` 字段的文档串末句仍写「是否收紧本字段留给 #2296 冻结时定」。台账 B-4 已登记 `F2` 的处置是维持现状（PR #2601）。这句是过期的进度文字，不影响声明的陈述与声明锁。

去向：随下一个改 `Phase.lean` 的 `decl` 角色 PR 订正为现状（例如「本字段按台账 B-4 维持现状」），不单独为它开 PR。在订正之前，证明阶段按台账 B-4 使用该字段。


### Comment 2 | https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7501665518 | 2026-12-08T01:16:31Z | xy7365527-lang
补记一项（2026-12-08，W4 主控 Claude Fable 5.2）：`formal_math/Chan/Proxy/` 的 35 个顶层声明不在声明锁里。

- 主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`：`formal_math/statement-lock.json` 共 3664 条，其中 `Chan.Proxy` 前缀 0 条；`formal_math/verification/auditor/Auditor/EnvGates.lean` 第 33 行的受锁前缀是 `Chan.Defs`、`Chan.Hypotheses`、`Chan.Audit.Literal`、`ChanChallenge`，不含 `Chan.Proxy`。这三个文件现在只受 `precheck.py` 的 `decl` 角色路径保护。
- 35 条的计数出自审计线清点 B 的声明索引（分支 `wip/fm-pre-research-mirror` 提交 `04718c105752f5c1c4a6fab16215454d3f2d66d3`，`pre-research/fm-pre-w4-audit-survey-b/`）。
- 当前处置：FM-40a（#2624）把这三个文件照受锁模块对待，冻结时记下 SHA-256。主干现值：`Ema.lean` `2b7a742c10651504540ed9a5230c26c6c9d914a94aa5a597deeaeed0a09bc1fd`，`MaArea.lean` `e4ed632a080a6b0cd51f8423a8df3c9d359c9ca692fde7ee5faeaef1f3d8e23f`，`Macd.lean` `b60ddb55cc8137b770580a564622eb34c6c4dfc57fdd1ed8932efb914c5d10ec`。
- 留给本票定：是否把 `Chan.Proxy` 加进受锁前缀并补锁。本条只登记，不改门禁。


### Comment 3 | https://github.com/Newchanlun/NewChanlun/issues/2598#issuecomment-7508908486 | 2026-12-08T06:57:34Z | xy7365527-lang
补记三项留给本票定的台账问题（2026-12-08，W4 主控 Claude Fable 5.2）。来源是审计线六张票（#2626 至 #2631）的见证入库与台账登记。

1. **B-27、B-30、B-39 的 `target_audit_status`。** 三组经起草与非作者核验都判为性质上不适用（术语治理、命题分类、量词与概率措辞登记，不靠行情反例验收），实际状态留空，但台账的目标状态仍是 `已分离`。选项：保留原值；或三处改为空。对应本票清单第 2 项。
2. **B-10 的验收口径。** 结构上的版本一与版本四分离已入库（`Chan.Audit.Separation.Fm82SecondBuy`），但旧字面陈述 `Chan.Audit.Literal.b10_v1AndV4Separated` 的载体有必填的均线语境字段 `isFemaleFirstKiss`，主干没有从段表读它的接口。选项：把验收指针改指已入库的结构分离见证；或由 `decl` 新增不含均线字段的结构载体与声明。对应本票清单第 3 项点名的 `SecondBuyCandidate`。
3. **`delivery_state` 在已否证各组上怎么写。** 主干上七个 `已否证` 的组（B-2、B-3、B-9、B-23、B-36、B-38、B-42）的 `delivery_state` 都还是 `待证反例陈述`，否证其实都已入库。这个字段是表示交付物的类别还是交付进度，台账里没有写明；要改就七组一起改并定一个取值。

另：审计线仍留空的五组及各自缺的东西是 B-6（历史逆势跳空两种读法的共同输入定义）、B-10（见上）、B-17（绑定同一价格路径、塔与切点的后继事件接口）、B-22（由实际可比较窗得到的非背驰读数）、B-37（同级监控对象与实际终结次级震荡的读取器）；附录项里第 54 课同图双分解复算与九例内核判例中的八例缺行情或图表数据。台账登记在 PR 里送审，合入后以台账为准。

