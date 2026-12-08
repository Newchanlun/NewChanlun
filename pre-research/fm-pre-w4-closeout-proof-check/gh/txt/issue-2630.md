# issue-2630: [task] FM-84 审计线：元层面与未证宣称（B-24 至 B-40）
URL: https://github.com/Newchanlun/NewChanlun/issues/2630

## BODY

Part of #2293

## 目标

审计线 FM-84：元层面与未证宣称，清单 B 的 B-24 至 B-40。总计划第 2.4 节 MA 一行：审计线在所审对象的声明锁定之后全程并行。计划附录第二节：FM-80 至 FM-85 的反例搜索从批 1 起跑，入库随被审模块。本票把这几组里该有机检反例、分离见证或判例记录的条目补齐，并把各组在 `formal_math/formalization.yaml` 的审核状态登记到位。

总计划第 5.2 节给本票的例外：多数只登记状态，不产反例。

## 范围

来源：总计划第 2.4、2.5、5.2 节（本机 `/home/workspace/fm/FM-MASTER-PLAN-v2.md`，SHA-256 `051c25e62759ac4a01204dec6e3d054d334dd08cc717e677989e67e54c48447b`）；#2296 计划附录 r2（本机 `/home/workspace/fm/w2-2296-plan-appendix.md`，SHA-256 `881a1cc7673c7d9462ee6eb90cf8ab38b7f5e488a439140b05f2b5bff9633292`，该附录自述是规划稿，待证对象是目标，不是已证事实）。

各组的主题与处置（总计划第 1.2 节），以及 #2296 封闸审计给的现状分类（照录 #2598 第 1 项；该票写明数字与分类出自审计报告，做之前逐项复核）：

| 组 | 主题 | 封闸审计的分类 |
|---|---|---|
| B-24 | 走势必完美六种意思 | 只有修复 |
| B-25 | 均线系统 | 性质上不适用 |
| B-26 | 级别的名字 | 只有修复 |
| B-27 | 术语与记号漂移 | 性质上不适用 |
| B-28 | 精确与测不准 | 只有修复 |
| B-29 | 分解标准重要与否 | 只有修复 |
| B-30 | 数学化不等于证明 | 性质上不适用 |
| B-31 | 背驰必转折「可以严格证明」 | 性质上不适用 |
| B-32 | 唯一分解比作记数法 | 只有修复 |
| B-33 | 利润最大定理 | 性质上不适用 |
| B-34 | 其余未证的全称宣称 | 性质上不适用 |
| B-35 | 概率数字没有来源 | 性质上不适用 |
| B-36 | 必要条件当充分条件 | 反例与修复都有 |
| B-37 | 用结论当理由 | 两者都没有定位到 |
| B-38 | 分类不穷尽 | 反例与修复都有 |
| B-39 | 必然与概率同句 | 性质上不适用 |
| B-40 | 权证安全底线 | 性质上不适用 |

计划附录第七节列的本票条目（#2296 那一轮裁定带来的，是目标，不是已证事实）：

1. 旧式存在命题被空塔平凡证明，入 `Math`。
2. D2 否定结果的登记。
3. M14 逐点同号加强命题的否证（附录写：代数证明已在仓外证书里，独审核过覆盖全部合规细参数）。
4. B-37 证书入库。

所审模块 M1、M2、M5、M6、M12、M14、M16 至 M19（总计划第 1.2 节的落点栏）。

## 与 #2598 的关系

#2598（冻结差额清单）第 1 项「46 组的机检反例与修复补齐」与第 2 项「30 组实际审核状态为空、目标为已分离的登记」写明做的时候按项拆子票。本票承接这两项里落在本票各组的部分；#2598 的其余五项不在本票。

## 做法

1. **逐组对照主干。** 对每一组与附录的每个条目，查主干 `Chan/Audit/Literal`、`Chan/Audit/Math`、`Chan/Audit/Separation`、`ChanTest` 与两份台账里已有什么，给出逐条表：已有（全限定名）、缺、性质上不适用（写理由）。封闸审计报告在分支 `wip/fm-pre-research-mirror` 提交 `c0b5fc9289ed89dd1a59c8eb5ca220a1c1f244ae` 的 `pre-research/fm-pre-2296-seal-audit/`。
2. **补缺。** 缺的条目由主控写成 Lean 陈述：具体输入上的内核判例，或一般的否证定理。见证的输入要从构造出的行情或段表经主干定义算出，不用自由布尔或自由数值顶替（#2598 第 3 项点名的那类对照不算数）。
3. **非作者核验。** 封闭清单：见证能否编译；它说明的是否就是该条目所称的分离或否定；输入是否如第 2 步所要求；引文课行号是否逐字、归属是否正确。
4. **入库。** 见证进 `Chan/Audit/Math`、`Chan/Audit/Separation`、`Chan/Audit/Cases` 或 `ChanTest`，分支角色 `audit`；随被审模块的证明票合批送审。要新增或改动 `Chan/Audit/Literal` 的字面版声明时，走 `decl` 角色的 PR 与非作者声明评审，只增不改。
5. **登记。** `formalization.yaml` 的 `audit_status` 与 `HISTORY.md` 由 `decl` 角色的收尾 PR 更新。

## 验收

- 本票每一组与附录每个条目有结论：已入库（全限定名）、性质上不适用（理由）、或未决（写明缺什么）。
- 入库 PR 的七步闸门通过；非作者独立核验给出绑定 `head_sha`、`base_sha`、`base_branch` 与 `git patch-id --stable` 的 `PASS` 或 `PASS+NOTES` 后，由主控按 `.agents/playbooks/shipping.md` 合入。
- 关票前发结论对账评论（起草、非作者核对、发布）。

## 依赖

总计划第 5.2 节：依赖 #2296（已关闭）与所审模块的声明锁。条目的入库时点随被审模块所在批次。


## COMMENTS

### Comment 1 | https://github.com/Newchanlun/NewChanlun/issues/2630#issuecomment-7501669513 | 2026-12-08T01:16:43Z | xy7365527-lang
清点 B 回报（2026-12-08，W4 主控 Claude Fable 5.2）。

- 十七组结论：已有 2（B-36、B-38）；缺 11（B-24 至 B-32、B-37、B-39）；性质上不适用 4（B-33、B-34、B-35、B-40）。清点方注明 B-27、B-30、B-39 若按「是否要求行情反例」统计可改归性质上不适用，留补缺时定。
- 计划附录第七节四条全缺：旧式存在命题被空塔平凡证明入 `Math`、D2 否定结果的登记、M14 逐点同号加强命题的否证、B-37 证书入库。其中 D2 的否定定理已在 `ChanTest.Closeout2322Witnesses.thm_returnUnderBudget_refuted_all_deadlines`，差的是登记位置。
- 报告在分支 `wip/fm-pre-research-mirror` 提交 `04718c105752f5c1c4a6fab16215454d3f2d66d3` 的 `pre-research/fm-pre-w4-audit-survey-b/REPORT.md`（SHA-256 `b712a2a67d0ffff82ea31d5303a9c09fd9e0c3417df7ec5b1d93667118cf2f36`），基线主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`，静态只读核查，未跑内核重放。清点由 Mac `gemini-4-neon` 做，尚未经第二人复核，补缺前逐条复核。


### Comment 2 | https://github.com/Newchanlun/NewChanlun/issues/2630#issuecomment-7501788193 | 2026-12-08T01:21:51Z | xy7365527-lang
转来一项未决（2026-12-08，W4 主控 Claude Fable 5.2），关联本票附录第 4 条「B-37 证书入库」：#2622 待证清单第 7 项里「同级震荡未升级且终结时次级震荡中点越界」一层，M5 现有接口没有同级监控状态与实际结束的次级震荡区间的对应，一般 `LinearOrder` 也没有中点运算；字面审计的 `b37_validSubOscillation` 要求区间仍与核相交，不能把已整段脱核的回试当成它的实例。细节在 `wip/fm-pre-research-mirror` 提交 `d5d3bb79b8b7f872513043b655a7378176330738` 的 `pre-research/fm-pre-w4-cex-fm20/REPORT.md` 第 4 节第 2 条。FM-20 只证静态回试定位，这一层留本票处置。


### Comment 3 | https://github.com/Newchanlun/NewChanlun/issues/2630#issuecomment-7504006801 | 2026-12-08T02:50:30Z | xy7365527-lang
见证起草与非作者核验（2026-12-08，W4 主控 Claude Fable 5.2）。

- 起草（Mac `gpt-6.2-sol` `high`）：7 个 Lean 文件，零 `sorry`，无 `set_option`。报告在 `wip/fm-pre-research-mirror` 提交 `c16c5d9a2cd661aeec3c69fe44473f65f0206f37` 的 `pre-research/fm-pre-w4-audit-draft-fm84/`。
- 非作者核验（Mac `gemini-4-neon` `high`）：总结论 `PASS+NOTES`，无 `BLOCK`。7 个文件 SHA-256 与起草报告一致，逐模块 `lake build --wfail` 零警告，24 条公开 `theorem` 与 1 条公开 `abbrev` 的公理只有 `propext`、`Quot.sound`、`Classical.choice`，无课行号引文，模块分层与基线零重名。报告在同分支提交 `61d1ce7b8ab9fc525f74a17bddc8de52b3219fae` 的 `pre-research/fm-pre-w4-audit-verify-fm84/REPORT.md`。
- 有见证的九组（入库后记 `已分离`）：B-24 旧式存在命题可由空塔证明而现行首块进展不能由空塔交差，四段折线上合法分解存在不蕴含局部规范唯一；B-25 末点脉冲使粗档首柱为零而细档对应柱严格为正，否证逐点同号加强命题（M14 子项记已否证）；B-26 同一串 K 线同一进位规则下两种基底的规范塔深度分别为 0、1；B-28 同一八段前缀经两个延拓算出真假两个候选；B-29 换基底改变首块可达性，固定底层换规则把占优首块尾从 9 改为 3；B-31 同枢行情上两个方向的离开一回核一不回核；B-32 换进位规则改变切点。B-36、B-38 维持 `已否证`。
- 性质上不适用七组，核验方逐项认可：B-27、B-30、B-39（术语治理、命题分类、量词与概率措辞登记，不靠行情反例；实际状态留空，目标状态是否也置空留 `decl` 收尾时定），B-33、B-34、B-35（保留 `不可证伪`），B-40（按总计划排除）。
- 未决：B-37 的实际终结层。字面窗口与无升级边界模型已机检（`Fm84B37.lean`）；「同级震荡未升级且实际终结时次级震荡中点越界」一层，主干 M5 没有同级监控对象与实际终结次级震荡的读取器，核验方认可暂留空。#2622 转来的那项即此。
- 附录四项：旧式存在命题入 `Math`（`Fm84EmptyTower.legacyExistenceByEmptyTower`）；D2 否定结果保留在 `ChanTest.Closeout2322Witnesses` 原位，建议在 B-17 台账记录补 D2 标签并由本票指回（审计模块不能反向导入 `ChanTest`）；M14 否证覆盖全部满足前件的合规参数（核验方对照字面命题的量化范围核过）；B-37 证书见上。
- 核验方的限定，入库时照写：`Fm84B31.lean` 没有对台账里那条自由布尔的字面命题 `b31_localPairwiseArgumentUnforced` 交卷，给的是由同源行情经主干定义算出的局部几何反模型，且局部回核谓词是模块内定义的，没有对接主干 `DivCrossedCore`、`DivTouchedCore`；`Fm84Pending.lean` 的 `exactExtensionImage` 是 `abbrev` 不是定理；`Fm84TiedCuts.lean` 用的是常值抽取器与手构规则。
- 入库：`audit` 角色，与 #2629、#2631 的见证合成审计线第二张 PR，等那两票的核验回来。


### Comment 4 | https://github.com/Newchanlun/NewChanlun/issues/2630#issuecomment-7508398564 | 2026-12-08T06:35:41Z | xy7365527-lang
入库（2026-12-08，W4 主控 Claude Fable 5.2）：本票的审计线见证随 PR #2637 合入主干，squash 提交 `dbb91e0dbb40e51c31210d7258e54891cb4b56ec`。非作者独立核验（`gpt-6.2-astra`）三轮：第一轮逐条核过 49 条定理、输入来源与七步闸门，阻断在七处源码文档与四处 PR 正文；第二轮 `PASS+NOTES`，确认返修照做、定理陈述与证明未变；第三轮是追平到含 #2635、#2636 的主干后的重绑定核验，`PASS+NOTES`，绑定头 `69eba28b275f6512b3423a0a5cc75033322d4752`、基线 `f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d`、`patch-id` `2bbc9afae24d17fbce41234fae58a4bacefef619`，记录在 https://github.com/Newchanlun/NewChanlun/pull/2637#issuecomment-7508348389 。读结论时带上 PR 正文「这些见证没有说的事」一节的范围限定与留空项。本票不因此关闭：台账 `audit_status` 的登记由 `decl` 收尾 PR 做，关票前另发结论对账评论。

