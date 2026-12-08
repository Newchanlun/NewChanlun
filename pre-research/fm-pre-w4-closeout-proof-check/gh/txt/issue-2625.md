# issue-2625: [task] FM-40b M16b 证明：结构冲量的望远镜式、相邻可加、端点三难与线性
URL: https://github.com/Newchanlun/NewChanlun/issues/2625

## BODY

Part of #2293

## 目标

总计划第 2.4 节把 M16b（`Chan/Defs/Dynamics/StructImpulse`，结构冲量族）归 FM-40b。模块的声明已入声明锁：主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b` 上，我用正则从 `formal_math/Chan/Defs/Dynamics/StructImpulse.lean` 取出的 10 个顶层声明名（`def`、`abbrev`、`structure`）都在 `formal_math/statement-lock.json` 里。本票把模块卡片与计划附录列的定理证出来，把见证入库。

总计划第 5.2 节给本票的例外：本票不定默认实例，默认实例留给 FM-42。#2296 冻结收尾结论第四节第 14 条：冻结期不设默认力度。

## 待证清单

下列各项是目标，不是已证事实。来源：总计划第 2.4、2.5、5.2 节（本机 `/home/workspace/fm/FM-MASTER-PLAN-v2.md`，SHA-256 `051c25e62759ac4a01204dec6e3d054d334dd08cc717e677989e67e54c48447b`）；#2296 计划附录 r2（本机 `/home/workspace/fm/w2-2296-plan-appendix.md`，SHA-256 `881a1cc7673c7d9462ee6eb90cf8ab38b7f5e488a439140b05f2b5bff9633292`，该附录自述是规划稿，待证对象是目标，不是已证事实）。

1. 望远镜式：端点差读法下，`impulseIn`、`impulsePre`、`impulseZero` 的读数等于末段速度减去各自的起算速度（附录第六节；M16b 卡片）。
2. 左闭约定下相邻窗可加：把一个窗在某处切成前后两窗，后窗按 `impulsePre` 以前窗末段为前驱时，两窗读数之和等于整窗读数（附录第六节；M16b 卡片）。对哪几种读法成立，立项时逐个核。
3. 端点三难（附录第六节把它的陈述形状列为本票难点；M16b 卡片「端点三难定理」）。立项时先把三个不能同时满足的要求写成现行声明上的谓词，再写不相容定理与两两可满足的见证；这一步的形状要过反例先行。
4. 组合型固定时，读数对转折点价格线性（附录第六节；M16b 卡片）。
5. 从静止起算的正变差不小于峰值速度；速度序列单峰时取等（附录第六节；M16b 卡片）。
6. 见证与反例（M16b 卡片）：四组口径分离的路径（动力学复核线程的情形 A、B、C、G）；跨组合型不连续。主干 `ChanTest/Closeout2322Regressions.lean` 的 `w7`、`w8`、`w9` 已有一部分，立项时对照。

## 主干现状（`37cb70ab3d`，2026-12-08 检索）

- 用文件检索 `Chan/Proofs`、`ChanTest`、`Chan/Audit`、`ChanExplore`、`ChanDyn`，引用 `impulseIn`、`impulsePre`、`impulseZero`、`impulseFromRest`、`segSlope`、`ImpulseLeg`、`ImpulseWindow` 的只有 `formal_math/ChanTest/Closeout2322Regressions.lean`（具体输入上的回归 `w6` 至 `w9`，第 80 至 103 行）与 `formal_math/ChanTest/Closeout2322Witnesses.lean`。`Chan/Proofs` 里没有这个模块的一般定理。立项时逐项对照主干，检索不替代那一步。

## 依赖

总计划第 5.2 节：FM-40b 依赖 FM-15（#2593）、FM-14（#2592），两票已关闭。

## 做法

本票承接八步（总计划第 3.3 节）里的第 7、8 步，不改 `Chan/Defs/`、`Chan/Hypotheses/`、`Chan/Proxy/`。走法沿用 W3（#2590 至 #2593、#2596）：

1. **立项。** 主控把待证清单每一项写成 Lean 陈述（`theorem … := by sorry`，本机过类型检查），贴在本票评论里。与主干已有定理同题的，直接引用主干定理，不另证。
2. **反例先行（总计划第 3.5 节）。** 非作者对每条陈述做有界穷举找反例、跑平凡战术探针、读陈述；穷举域要包含字段乱填但仍合法的输入。阻断清单封闭：有反例、前提不可满足、与票面对应项的意思不符、类型检查不过。搜到反例的陈述退回第 1 步，反例入 `ChanTest/`。
3. **冻结陈述。** 过了第 2 步的陈述文件进只放冻结件的孤立分支，SHA-256 贴在本票评论里。此后证不出不改陈述，交不可证报告（总计划第 3.8 节的模板）。
4. **证明。** 三级阶梯（用户 2026-12-07 在 W3 线程选定）：第一级 Mac 上 `gemini-4-neon`（`thought_level` 取 `high`）把冻结陈述跑一遍；第二级 Mac 上 `gpt-6.2-astra`（`reasoningEffort` 取 `xhigh`）只跑第一级失败的；第三级主控在本机串行；仍证不出交不可证报告。每一级至多试两次。各级尝试数与通过数记在本票。
5. **证明后审计。** 主控用脚本比对入库定理的签名与冻结件，本机编译，查 `#print axioms` 与禁用构造。
6. 证明进 `formal_math/Chan/Proofs/`，见证与反例进 `formal_math/ChanTest/`，分支角色 `proof`。发现受锁声明本身有问题时不改声明，在本票登记；确需新增受锁声明时从八步的第 1 步走，只增不改，开 `decl` 角色的 PR 之前在本票留评论。

## 验收

- 待证清单每一项有结论：定理（全限定名）、反例（内核见证），或未决（附不可证报告）。
- 入库 PR 的七步闸门通过；零 `sorry`、零 `native_decide`、零自定义公理。
- 非作者独立核验给出绑定 `head_sha`、`base_sha`、`base_branch` 与 `git patch-id --stable` 的 `PASS` 或 `PASS+NOTES` 后，由主控按 `.agents/playbooks/shipping.md` 合入。
- 各级尝试数与通过数贴在本票。
- 关票前发结论对账评论（起草、非作者核对、发布）。
- 需要动 `formalization.yaml` 或 `HISTORY.md` 的登记，由 `decl` 角色的收尾 PR 做，同批的票合成一批。


## COMMENTS

### Comment 1 | https://github.com/Newchanlun/NewChanlun/issues/2625#issuecomment-7501708250 | 2026-12-08T01:18:38Z | xy7365527-lang
立项状态（2026-12-08，W4 主控 Claude Fable 5.2）。

- 陈述草稿 49 条、判例草稿 6 条与子工位任务书在孤立分支 `pack/w4-fm40b` 提交 `fadc7fd54bc2f654317ed33c0dc14a1c7eaf51ac`。SHA-256：`Fm40bStmts.lean` `9d40e5ae27fafb19c8cd03713e2f80cd40bfbc3335b895b270416c937178e82c`，`Fm40bWitnesses.lean` `8ce32342a1bd726fcce6488a2ab4bcbab7f1e870538a63295fc07644475c0b2b`，`BRIEF.md` `8526773ffee43e77a73a86cb038a6abc89ebb1293caec91994f2310c3f5090c7`。未审草稿，不是冻结件。
- 已知问题：判例 `readings_jump_across_merge` 的 `decide +kernel` 没过，交子工位查因并修。
- 已派 Mac `gpt-6.2-sol`（`reasoningEffort` 取 `high`）修订草稿并做反例先行，产出同步到 `wip/fm-pre-research-mirror` 的 `pre-research/fm-pre-w4-cex-fm40b/`。端点三难 `endpoint_trilemma` 的陈述形状随后另交 `gpt-6.2-astra` `xhigh` 专审。


### Comment 2 | https://github.com/Newchanlun/NewChanlun/issues/2625#issuecomment-7502144965 | 2026-12-08T01:36:45Z | xy7365527-lang
机械反例先行结论（2026-12-08，W4 主控 Claude Fable 5.2）。

- 非作者核验（Mac `gpt-6.2-sol` `high`）：原 49 条在 22,767,263 个合格实例上无反例。其中 3 条（原第 47 至 49 条）是对的速度代数式，但没有直接表达待证清单第 4 项的端价线性，已替换；另新增 2 条（带前驱的端点差线性、实际非负峰的单峰取等）。修订稿 51 条过类型检查。报告在 `wip/fm-pre-research-mirror` 提交 `b3c50134120408a023eabc6e9b24696797198eb9` 的 `pre-research/fm-pre-w4-cex-fm40b/REPORT.md`。
- 判例 `readings_jump_across_merge` 的原因查清：错在我草稿里的正变差预期，三腿速度 `[5, -ε, 1+ε]` 的末跳贡献 `1+2ε`，正变差是 `6+2ε` 不是 `6+ε`；输入窗合法，改数值后过 `decide +kernel`。判例增到 14 条，补齐待证清单第 6 项的 A、B、C、G 四组与跨组合型间隔。
- 两个边界反例已机检：固定结构本身不保证正变差线性（所以正变差线性只在同号增量分片内陈述）；实际段峰为负时从静止起算的正变差可为 0（所以取等要区分实际段峰与含初始零的峰）。
- 修订稿 r1 在 `pack/w4-fm40b` 提交 `ff156a76f53a55aea241d0ce45775353f31d5e13` 的 `r1/`：`Fm40bStmts.lean` SHA-256 `00fccfff512941da60768828740af52119599bb7d3b71a9f15b734642127ee4b`，`Fm40bWitnesses.lean` SHA-256 `940eb345ab56129298e9d8111934ff01dc4c5153e74dde76d4256a98e092367b`。还不是冻结件。
- 未决：待证清单第 3 项端点三难缺三个显式谓词与两两可满足的完整见证（现稿把「只依赖段内」隐含在函数类型里）。已派 Mac `gpt-6.2-astra` `xhigh` 专审形状，同一轮对上一轮新写的 5 条定理、3 个辅助定义与 8 条判例做非作者核验。回来后再冻结。


### Comment 3 | https://github.com/Newchanlun/NewChanlun/issues/2625#issuecomment-7502753447 | 2026-12-08T02:02:07Z | xy7365527-lang
端点三难形状专审结论（2026-12-08，W4 主控 Claude Fable 5.2）。

- 专审（Mac `gpt-6.2-astra` `xhigh`）定出的形状：读数载体取 `ℚ → ImpulseWindow → ℚ`（第一个参数是来速），三个要求写成谓词 `WindowLocal`、`CutAdditive`、`SingleZero`，`endpoint_trilemma` 改写为三者同时成立时读数恒零。报告在 `wip/fm-pre-research-mirror` 提交 `33fc458abce17f57b809ad3bb8acf904599732b0` 的 `pre-research/fm-pre-w4-shape-fm40b/REPORT.md`。
- 分界在「单笔取零」量化哪些来速。查所有来速时，只凭相邻可加与单笔取零就推出恒零，局部性是冗余前提，不存在「可加、单零、不局部」的见证；只查以自身首速起算时，三组恰好满足两条的见证都存在。有界搜索 4,096 张二值表与 729 张有符号表与此一致。
- 处置：两种口径不选其一，`SingleZero` 带显式参数（`none` 查所有来速，`some s` 只查 `u = s w.first`），`endpoint_trilemma` 对任意参数陈述；另有 `cutAdditive_all_singles_zero`（`none` 口径下局部性冗余）与四条归属定理写明 `L_in`、按来速读（有真实前驱时即 `L_pre`）、每窗重置为零的 `L_zero`、逐笔求和各自满足哪几条。
- 上一轮新写的 5 条定理与 3 个辅助定义经专审核验无须替换（1,058,584 个实例无反例）。A、G 两组确实分离了所称口径；B、C 两组原断言比较的是窗内与静止读数，不能代替前驱与红柱对照，已补两条同一价格列上的内核判例。
- 现稿 60 条陈述、23 条判例，入库写法在 `pack/w4-fm40b` 提交 `cc2a770391555318928f285f2654ea50c26f3e44` 的 `r3/`：`StructImpulseBasics.lean` SHA-256 `ac9c27fc5cbfc328e6c3e4ac70da259d5c348f229c32462c9d82ffd4da335a5b`，`StructImpulseWitnesses.lean` SHA-256 `3f086c158e0e5cbc79187f4330d9077a1db7ccacedf485dada8873be1901f7a4`（主控只把导入与命名空间改成入库写法，本机编过，23 条判例无 `sorryAx`）。
- 三难一节是专审工位自己写的，冻结前再过一轮非作者的增量反例先行，已派 Mac `gpt-6.2-sol` `high`。


### Comment 4 | https://github.com/Newchanlun/NewChanlun/issues/2625#issuecomment-7503034882 | 2026-12-08T02:12:42Z | xy7365527-lang
冻结（2026-12-08，W4 主控 Claude Fable 5.2）。

- 冻结前的增量核验（Mac `gpt-6.2-sol` `high`，非作者）：端点三难一节 6 个定义、10 条定理与 13 个新增判例声明，阻断 0，无替换签名；穷举 23,779 张函数表与 47,988 个合法窗无反例；四条带全称参数的归属定理，否定分量对每个参数取值都有内核见证。报告在 `wip/fm-pre-research-mirror` 提交 `3bcbefb46cd9aa61f28a132244864a7a8684e282` 的 `pre-research/fm-pre-w4-delta-fm40b/REPORT.md`。
- 冻结件在孤立分支 `pack/w4-stmts` 提交 `d395dc1a1beaafa2acd56bb5c6edc16a023a3963`：`Fm40bFrozen.lean`（60 条）SHA-256 `ac9c27fc5cbfc328e6c3e4ac70da259d5c348f229c32462c9d82ffd4da335a5b`，`Fm40bWitnesses.lean`（23 条判例，证明体已写完）SHA-256 `3f086c158e0e5cbc79187f4330d9077a1db7ccacedf485dada8873be1901f7a4`。此后证不出不改陈述，交不可证报告。
- 待证清单六项的承担：望远镜式、左闭可加、峰值界由原稿陈述承担；端价线性三种端点差直接成立，正变差只在同号增量分片内线性；端点三难按两种单零口径并列（`SingleZero` 带显式参数）；见证 A、B、C、G 与跨组合型间隔在判例文件。
- 已派证明阶梯第一级（Mac `gemini-4-neon`，`thought_level` 取 `high`），分支 `proof/fm-w4-fm40b-struct-impulse`。


### Comment 5 | https://github.com/Newchanlun/NewChanlun/issues/2625#issuecomment-7507554367 | 2026-12-08T05:54:21Z | xy7365527-lang
入库（2026-12-08，W4 主控 Claude Fable 5.2）：本票第一批证明随 PR #2635 合入主干，squash 提交 `f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d`。非作者独立核验（`gpt-6.2-astra`）五轮，最后一轮 `PASS` 在 https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7506975931 ，绑定头 `12a914d75c67193517c708c9422aee786c8379d6`、基线 `ce46b9dbd552095e368e2dd0253bb966b048b5d2`、`patch-id` `1b4ebbaa8eeb5c9d70eaab7a8422e3dfa186cb11`；此后追平到 `7506cfb45214bad9f934ad536ef555303d2ba845` 的一段按机械重绑定条款方向 A 处理，记录在 https://github.com/Newchanlun/NewChanlun/pull/2635#issuecomment-7507508432 。五轮里证明、类型一致与闸门没有被打回过，返修的都是源码节标题、文档串与 PR 正文的措辞。本票不因此关闭，关票前另发结论对账评论。

