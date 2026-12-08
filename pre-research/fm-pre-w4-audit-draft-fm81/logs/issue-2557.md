[task] FM-分离路径回归与收口证明入库：三个声明包的见证改写为主干定义上的断言
Part of #2293

## 目标

把 #2320、#2321、#2322 三个声明包的分离路径，以及收口独审时顺手证出的定理，整理进主干。三张票的验收都写了「分离路径入库」，当时的分离定理停在各自的 `audit/` 分支上，内嵌两份已废的盲写稿，现在原样编不进主干（独审实测：`Fm10dSeparation.lean` 与 `Fm10eSeparation.lean` 在主干上编译退出 1）。独审已把每条分离路径的具体输入改写成对主干现行定义的断言，并在主干副本上编译通过。本票把这些断言入库，不搬旧文件。

## 材料（都在分支 `wip/fm-pre-research-mirror`，基线主干 `55337a31d0` 或 `f6012b17cb`）

| 来源票 | 提交与目录 | 文件 | 内容 |
|---|---|---|---|
| #2320 | `5884d56ca20b911b724ae43faac7fbcdc3a7b903`，`pre-research/fm-pre-close-2320-audit/` | `Regressions.lean`（sha256 `ef029ec9…`） | 30 条历史定理中 27 条的路径改写，另 10 组当时没写成定理的见证；2 条（`W19a`、`W19b`）所依据的四段放宽已被 B-11 改回五段，断言的是现行取值；1 条（`w5b_opus_two_lifts`）依赖旧稿私有表示，给的是反向对照 |
| #2320 | 同上 | `Reachability.lean`、`ReachableTrend.lean` | `fromTowerClosing`（从塔取出的分解，收笔方向由塔决定）、`beforeCapUnconfirmed`（九段前普通块未确认）、两座真实规范塔上的信号翻转见证 |
| #2321 | `a04d281f7fdb58560ea898604c252f7964b91477`，`pre-research/fm-pre-close-2321-audit/` | `Regression.lean`（sha256 `21babe24…`） | 15 条历史定理的路径改写；`W5b` 的旧真值在融合时已变，断言的是现行取值 |
| #2321 | 同上 | `Sublist.lean`（sha256 `4f6b3e27…`） | `penPivots_sublist`：`penPivots` 的输出是 `scanLocalFractals` 的子列 |
| #2321 | 同上 | `R9Tracking.lean`、`Exhaustive.lean` | `R-9` 的内部栈核验；预算 `2n²+1` 在六根、三价档的有限域上穷举未见反例 |
| #2321 | Mac 本机 `/Volumes/AgentStorage/fm/tmp/fm10d-base-evidence-fable/Fm10dRegression.lean`（sha256 `a29a2ad8b66dfc8c09cb2ced0c0282bf17cdbec009be705ffa30d4a618393a31`） | | 599 行、92 个断言的历史回归原件，在主干上编译通过，不在任何远端分支 |
| #2322 | `236b9fb291b0edce99c365d021e1742fc8db86e0`，`pre-research/fm-pre-close-2322-audit/` | `Regression.lean`（sha256 `067eb96f…`） | 18 条历史定理的路径改写，另 16 组见证（`W12` 的纸面输入非法，用的是修正后的合法输入；`W23` 是路径断言，不是全称命题） |
| #2322 | 同上 | `Lemmas.lean`（sha256 `4298b733…`） | 裁定登记的 7 条待证引理：6 条按原陈述证出；`maSignedArea_eq_endpointDiff` 需要补前提 `s ≤ e`，原文字面陈述有反例 |
| #2322 | 同上 | `Scope.lean`、`Internal.lean` | `last_scope_is_singleton`；内部反转支经再离窗返回的正例 |
| #2322 | 同上，`inventory/CloseoutWitnesses.lean` | | `ReturnUnderBudgetStmt` 对任意期限的否证与 `BoundedCrossingReturn` 的正例 |

## 做法

- 按手册的分流放置：对一方错误的路径，断言进 `ChanTest/` 作回归；对原文未定、主干以并列声明保留两臂的，分离定理进 `Chan/Audit/Separation/`，并在 `formalization.yaml` 对应条目登记；一般性定理（子列、收笔方向由塔决定、七条引理等）进 `Chan/Proofs/`。逐条归到哪一类，在 PR 正文里列表。
- 改写时保留每条断言对应的历史见证编号（`W` 号）与来源票号，写进文档串。
- 不改 `Chan/Defs/` 与 `Chan/Hypotheses/` 的任何声明。与 #2555、#2556 的结论有关的见证（方向读取的两座塔、内部反转支、区间套右端点、参照集）可以入库为「现行定义在该输入上的取值」，文档串写明该处读法待 #2555 或 #2556 裁定，不写成对或错。
- 可以拆成多个 PR（建议按来源票各一个），角色 `proof`；涉及 `Chan/Audit/Separation/` 与台账登记的部分按路径规则走相应角色。

## 验收

- 上表每个文件里的每条定理与断言，在 PR 正文里有去向：入库（主干路径与声明名）或不入库（理由）。
- 七步闸门通过，零 `sorry`、零 `native_decide`、零自定义公理。
- `maSignedArea_eq_endpointDiff` 以带 `s ≤ e` 前提的陈述入库，倒窗反例一并入库。
- 历史回归原件 `Fm10dRegression.lean` 的 92 个断言入库或逐条说明不入库的理由。
- 非作者独立核验 PASS 后合入。

## 相关

- #2320、#2321、#2322 的收口结论。
- #2555、#2556（会改相关定义的研究票；本票只记录现行取值）。

## 收口（2026-12-07）

PR #2563 已合入主干，合入提交 `ffa1f20a528b31c8e71a733b2d13e6b1436b5ecb`。本票关闭。

- 入库 11 个文件、5271 行：`Chan/Proofs/` 的 `TowerCloseout.lean`、`PenSublist.lean`、`DivergenceCloseout.lean`；`ChanTest/` 的 `Closeout2320Regressions.lean`、`Closeout2320Witnesses.lean`、`Closeout2321Regressions.lean`、`Fm10dBaseRegressions.lean`、`Fm10dBaseRegressionsB.lean`、`Closeout2322Regressions.lean`、`Closeout2322Witnesses.lean`；`ChanExplore/PenBudgetExhaustive.lean`。公开定理 228 条，私有引理 26 条。
- 验收逐条：三个声明包独审文件里的每条定理与断言在 PR 正文有名字对名字的去向，第三轮非作者核验按首轮源声明配对重跑，253 条全部对上，缺失 0；七步闸门在核验头上实跑全绿，零 `sorry`、零 `native_decide`、零自定义公理，声明锁零差分；`maSignedArea_eq_endpointDiff` 以带 `1 ≤ s` 与 `s ≤ e` 前提的陈述入库，倒窗反例一并入库；历史回归原件 `Fm10dRegression.lean` 的断言入库在 `Fm10dBaseRegressions.lean` 与 `Fm10dBaseRegressionsB.lean`。
- 核验：三轮非作者核验（`gpt-6.2-astra`），前两轮 `BLOCK`（文档串与正文的事实性订正），第三轮 `PASS+NOTES`，绑定头 `4af5f9bc8875bb7e0dc8f9c447bec8937797ba88`、基 `d1e9d5a95b9ed5317a2efa902717d828219fe81b`、`patch_id` `be5de62643a8eba1d0884e23caa1e7e0ef4db4e4`。其后主干只进了 #2567（12 个 `rust/` 文件），按机械重绑定豁免继承到合入头 `d1ee22a7baada99d104bba69b022dce68c217e61`，六项核验的命令与输出见 https://github.com/Newchanlun/NewChanlun/pull/2563#issuecomment-7470645650 。
- 合入时非必需检查 `formal-math-pr` 在合入头上还没跑完；合入头与核验头的 `formal_math` 树对象相同。主干推送触发的同一检查结果另行核对，若失败在本票补记并重开。
- 记录在分支 `wip/fm-pre-research-mirror` 提交 `899bb6586e`、`04d177c684`、`5db5776074`。

补记（2026-12-07，主控）：本票「做法」里还有一件没有随 PR #2563 做，关票时漏写了。

- 票面写「对原文未定、主干以并列声明保留两臂的，分离定理进 `Chan/Audit/Separation/`，并在 `formalization.yaml` 对应条目登记」。PR #2563 是 `proof` 角色，路径上不能动审计层与台账，全部见证都放在了 `ChanTest/`，并在正文「见证分类清单」里分了三类（同一输入上的声明或配置对照；已分设两个观察谓词的接口回归；归 #2555 与 #2556 的读法分歧）。
- 没做的是台账登记：把这份分类清单里的见证名登记到 `formalization.yaml` 与 `HISTORY.md` 的对应条目。是否另把其中一部分移到 `Chan/Audit/Separation/`，随登记时定；现在放在 `ChanTest/` 不影响它们被内核检查。
- 去向：与 #2565 第二部分、#2570 第二部分、#2560 的 `Pen.lean` 注释改写合成一个 `decl` 角色的 PR 来做（这几件都改同两份台账，分开做会互相等合入）。该 PR 开出后在此回链。本票保持关闭。

回链（2026-12-07）：上一条补记里欠的台账登记已由 PR #2574 完成，合入提交 `92813154b5a82427a9604cb2ee24a1e4dbe33925`。PR #2563 见证分类清单 (a)(b)(c) 三类共 41 项（登记 42 个全限定名，多出的一个是 W7a 的历史原件对应声明），登记到 `formalization.yaml` 与 `HISTORY.md` 的 13 个条目（B-1、B-6、B-7、B-11、B-12、B-13、B-15、B-17、B-18、B-19、B-20、B-21、B-24）；核验者从原清单独立重做了对账，没有漏登或重复归项。见证仍在 `ChanTest/`（及 `Chan/Proofs/` 的收口模块），没有搬进 `Chan/Audit/Separation/`；是否按手册 3.4 把真歧义的一部分移过去，留给 #2296 冻结时定，已写在 PR 正文与 #2296 的冻结输入里。

