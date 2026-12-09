# Issue #2570: [task] FM-方向读取：定理与见证入库，文档串与台账登记
State: closed | Created: 2026-12-07T03:16:16Z | Updated: 2026-12-07T09:01:05Z
Labels: ['wayfinder:task']

## Body
Part of #2293

## 目标

把 #2555（方向读取：连接段与触边段读起笔、收笔还是净价方向）的研究与独审证出的定理、见证入库，并把结论要求的文档串与台账登记做掉。#2555 的结论是三个读取点都不改受锁定义的陈述，本票同样不改任何声明的陈述。

## 材料（分支 `wip/fm-pre-research-mirror`）

- 研究：提交 `c69c700f105b4ad04398fdc94cb7c31ca4ee0484` 的 `pre-research/fm-pre-2555-dir/Research2555/`，五份 Lean 文件（`Defs.lean`、`Structure.lean`、`Consistency.lean`、`Reachability.lean`、`Cases.lean`）。
- 独审补证：提交 `30a8f191f565d5b55afc3a899ac11fb5007ebbc1` 的 `pre-research/fm-pre-2555-audit/`，十四份补证文件（`Agreement.lean`、`Bounds.lean`、`BridgeFrames.lean`、`Delegate.lean`、`Domain.lean`、`Extra.lean`、`Joined.lean`、`JoinedFrame.lean`、`Mirror9.lean`、`More.lean`、`Next.lean`、`Probe.lean`、`Seeded.lean`、`AllAxioms.lean`）与 `inventory/baseline/` 下两份基线可达性文件；`AUDIT.md` 含研究稿措辞订正表。
- 结论全文：#2555 的结论评论。

## 做法

第一部分，定理与见证入库（角色 `proof`，`Chan/Proofs/`、`ChanTest/`，必要时 `ChanExplore/`）：

- 一般性定理进 `Chan/Proofs/`：两条塔定理（`tower_open_close_iff_odd`、`tower_seam_alternates`）、深度 0 一致定理、七个读取器及 C8、C9 的镜像等变、逐对一致域表、四个下界（3、4、9、10 段）、`sameLevel0_open_eq_close`、`searchLead_zigzag_len4_price_eq_close`、四条一类买卖点恒假定理、离开段与触边段及连接段的耦合定理、C9 蕴含 C8 及其相等条件。与 PR #2563 已入库的 `Chan/Proofs/TowerCloseout.lean`、`ChanTest.Fm10bParity` 重复的结论复用已有声明，不重证。
- 见证进 `ChanTest/`：奇数块净价反例、逐规则可达性见证、连接段与触边段的分歧见证、`F2` 第二层反例、平端偏多的反例。研究稿三个数字化判例连同独审的反侧全假检查只作回归入库，文档串写明数字是构造选择，不是原文实例的复算；`case033_d1_all_agree` 写明所用的塔合法但不是规范塔。
- 候选读取器是带参数的定义，不是主干声明：仅供见证使用的放在 `ChanTest/`；一般性定理的陈述直接依赖的允许放在 `Chan/Proofs/` 的专属命名空间里（证明道不能导入测试道）。两处都不进 `Chan/Defs/`，文档串写明是未落地的候选读法。
- 凡声称塔上性质的定理，前提里带上从塔取出分解的等式，或只带该定理用到的衔接条件。
- 文档串按 #2555 结论的口径写：对 C1 至 C9 不写淘汰；独审订正表列的每一处过头表述不得出现在入库的文档串里。

第二部分，文档串与台账登记（角色 `decl`，不改声明陈述，声明锁零差分）：

- `firstPoint`、`divJudge`：文档串写明方向门逐段、力度窗整段的现状，以及连接段两个未定点留给 #2296。
- `oscillationPoint` 与两条确认版声明：文档串写明偶数触边块上在线成立时确认版必为假，以及三个未定点留给 #2296。
- `Decomposition` 的收笔字段：文档串写明深度至少为 1 时直接构造可任填，塔上性质须带提取等式或衔接条件。
- 台账：相关条目登记连接段与触边段的并列读法、四条恒假结论、`F2` 的约定、衔接交替律的已证状态（回应 #2320 裁定一第 1.6 节）；`history_revision` 与 `HISTORY.md` 同句。

## 验收

- 研究稿五份与独审补证文件的每条定理、见证，在 PR 正文里名字对名字给出去向（入库的主干路径与声明名，或不入库的理由）。
- 七步闸门通过；零 `sorry`、零 `native_decide`、零自定义公理；声明锁零差分。
- 非作者独立核验 PASS 后合入。

## 相关

- #2555 的结论；留给 #2296 冻结时定的四件事不在本票范围。
- 第二部分与 #2565 第二部分都改 `Chan/Defs/` 的文档串与台账，两票的 `decl` PR 串行做，后者在前者合入后的主干上起。



## Comments (2)

### Comment 1 (id=7474095436, url=https://github.com/Newchanlun/NewChanlun/issues/2570#issuecomment-7474095436, author=xy7365527-lang, created=2026-12-07T06:40:44Z)
第一部分已合入（2026-12-07）：PR #2576，合入提交 `9e658f8ed2a578e534bd7bb80ae3526a41069411`。

- 入库 12 个模块、4993 行：`Chan/Proofs/DirectionReaders{Defs,Structure,Reachability,Coupling}.lean` 与 `ChanTest/Fm2555{Structure,OscReachability,TrendReachability,Cases,Coupling,MatrixAndExtra,BridgeFrames,JoinedFrame}Witnesses.lean`；89 条公开定理与见证、4 个 `DivFrame` 见证定义、25 条私有引理，与研究稿和独审补证逐条对应，陈述不变。已在主干的 7 条基线定理没有重复入库；与主干同题的定理直接引用主干证明。
- 六轮非作者核验（`gpt-6.2-astra`）。定理与七步闸门从第一轮起就通过，后几轮的阻塞项都在文档串与 PR 正文的表述上。核验中订正、后续引用时要注意的三点：
  1. 「取所列读取器组合时与主干逐点相等」的五条定理给的是充分条件，不主张唯一性（核验者给了 Lean 反例：另一个读取器在所有分解、两侧、所有切点上给出与主干相同的震荡判定）。
  2. 镜像等变定理里的读取器等变是充分假设，不是必要条件；`c9_mirror` 固定读法，没有读取器等变前提。
  3. 见证取的是规范塔的深度 1 分解，塔本身可以有两行；不要写成「深度 1 规范塔」。
- 结论与绑定见 https://github.com/Newchanlun/NewChanlun/pull/2576#issuecomment-7474081317 。
- 第二部分（`decl`：`firstPoint`、`divJudge`、`oscillationPoint` 与两条确认版声明、`Decomposition` 收笔字段的文档串，以及台账登记）未做，与 #2558 的 B-7 修订句收尾合成一个 `decl` 角色的 PR。本票在第二部分合入后关闭。


### Comment 2 (id=7476993430, url=https://github.com/Newchanlun/NewChanlun/issues/2570#issuecomment-7476993430, author=xy7365527-lang, created=2026-12-07T09:01:01Z)
第二部分已合入（2026-12-07）：PR #2578，合入提交 `2a84466a7c39fa2648c9824e885c6e912e8103cd`。

- 文档串（只改文档串，声明锁零差分）：`Chan.Defs.Signal.Decomposition` 与字段 `closingDir?`（深度 0 强制等于起笔；深度至少为 1 时直接构造可任填；经塔提取时收笔由塔决定；塔上性质的定理须带提取等式或衔接条件）；`Chan.Defs.Signal.firstPoint` 与 `Chan.Defs.Dynamics.divJudge`（方向门逐段读连接段起笔；`divJudge` 用整个连接窗比较力度，不依赖连接段下标，仍依赖离开段下标；连接段两个未定点留给 #2296）；`Chan.Defs.Signal.oscillationPoint` 与两条确认版声明（正深度从采用首段方向策略的塔成功提取、触边块底层段数为偶且有后继时，现行在线为真则这一次现行确认必为假；三个未定点留给 #2296）。
- 台账 B-1、B-4、B-13、B-19 登记了四条一类买卖点恒假定理、`F2` 的约定、奇偶充要与衔接交替律的已证状态、连接段与触边段的并列读法及其见证。
- 三轮非作者核验（`gpt-6.2-astra`），第三轮 `PASS`，结论与绑定见 https://github.com/Newchanlun/NewChanlun/pull/2578#issuecomment-7476970931 。第一轮核出九处把带前提的定理写成无条件结论，已逐处订正并附反例出处。

验收逐条：研究稿五份与独审补证文件的每条定理、见证在 PR #2576 正文有名字对名字的去向；七步闸门通过，零 `sorry`、零 `native_decide`、零自定义公理，声明锁零差分；两个 PR 都经非作者独立核验通过后合入。#2555 留给 #2296 冻结时定的四件事不在本票范围，已列入 #2296 的冻结输入汇总。本票关闭。
