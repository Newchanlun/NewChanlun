Refs #2596（map #2293 的 W3，第三组的后续节点）。本 PR 不关票。

## 内容

`git diff --numstat a6d35343b5f2b951467e40bd0edb765ee8e93712 e602606c9c71f515f38a207bf1e2af0117421e03` 是两个新增文件，共 1307 行，没有删除行。不改已有文件，不改 `formal_math/Chan/Defs/`、声明锁与台账。

| 文件 | 行数 | 公开 `theorem` | 公开 `def` | `private theorem` | `private def` | `private abbrev` |
|---|---:|---:|---:|---:|---:|---:|
| `formal_math/Chan/Proofs/RhythmTimelineBasics.lean` | 1121 | 43 | 4 | 31 | 1 | 4 |
| `formal_math/ChanTest/RhythmTimelineWitnesses.lean` | 186 | 10 | 见下 | 0 | 0 | 0 |

- `RhythmTimelineBasics.lean`：PR #2620 入锁的 `Chan.Defs.Signal.RhythmPolicy`、`Decomposition.reorigin?`、`firstPointAt`、`rhythmAnchor?`、`rhythmTimeline?` 上的 43 条定理，命名空间 `Chan.Proofs.RhythmTimelineBasics`。四个公开辅助定义是 `constructionActive`、`originActive`、`NoOverlap`、`FaithfulAt`。定理按文件里的节是：换观察起点、第一类买卖点的读取、决定阶段的起点、整段走势上的阶段、与按构造过程的划分的关系。
- `RhythmTimelineWitnesses.lean`：命名空间 `ChanTest.RhythmTimelineWitnesses` 及其下的 `Four`、`W17`、`W29` 三个子命名空间，10 条用 `decide +kernel` 证出的见证：`overlap`、`directSwitch`、`settledOverOlder`、`stranded`、`split24`、`Four.points`、`Four.split35`、`custom`、`union17`、`union29`，以及构造这些持证分解用的定义。文件里有 `set_option maxRecDepth 65536` 与 `set_option maxHeartbeats 10000000` 各一处；主干 `formal_math/ChanTest/` 下已有同类设置（如 `Closeout2320Witnesses.lean` 的 `set_option maxRecDepth 32768`、`Closeout2320Regressions.lean` 的 `set_option maxHeartbeats 4000000`）。

## 陈述的来源

冻结文件在孤立分支 `pack/w3-stmts` 的提交 `39632e5bae5ee962d951d7dff5b8f42ff52f5b77`，目录 `pack/w3-stmts/`。

| 冻结文件 | SHA-256 | 冻结评论 |
|---|---|---|
| `Fm2596TimelineFrozen.lean` | `08b96f97d22933daa3cf2f06301ac48c606c6b0cc015b9f71547e7f8ad803929` | https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7497526433 |
| `Fm2596TimelineWitnesses.lean` | `f1b2d0b36f69fb6181a0be2c4510299a763d99e4d1f828a45460534ed6ec5b4c` | 同上 |

- `Fm2596TimelineFrozen.lean`（43 条定理、4 个辅助定义）：41 条主控（Claude Fable 5.2）起草，随定义的三轮盲写逐轮改写；2 条（`rhythmAnchor?_active_fallback`、`active_representation_iff`）出自非作者独审（`gpt-6.2-astra`），主控改写了参数形式。独审对 41 条做了反例先行（27,972 个策略输入上反例数为 0），对改写后的 2 条在封闸第二轮另核，结论是 43/43 可冻结。记录：https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7497364732 与上表的冻结评论。
- `Fm2596TimelineWitnesses.lean`：出自独审。

## 证明的作者

- 证明分支的提交 `64cfbd838e656b3df01886c9613bad6c35794cb5` 由 Mac 上的证明工位写出（请求的模型是 `gemini-4-neon`，`thought_level` 取 `high`；提供方回报实际运行的是 `gemini-4-neon-high`）。
- 按证明工位的回报，43 条的证明都移植自独审工位（`gpt-6.2-astra`）在反例先行与封闸时写的草稿，出处是分支 `wip/fm-pre-research-mirror` 提交 `894f38f8e4068461947aa7d81d44d27a53542eb9` 的 `pre-research/fm-pre-w3-sm4-review/formal_math/` 与提交 `7a1f2a262f7cc8a5834060a235c81ed34803286a` 的 `pre-research/fm-pre-w3-sm4-seal2/formal_math/SealTwo.lean`：26 条照移植，17 条改写后移植（去掉草稿里的过渡定义、消除未使用变量告警），没有新证的。36 个 `private` 辅助声明里 25 个直接移植，11 个改写合并。
- `RhythmTimelineWitnesses.lean` 与冻结的判例文件逐字节相同。
- 主控把主干并入分支（见「追平记录」），没有改这两个文件的内容。

## 主控在 SafeCode 本机核对过的事项

主控起草并冻结陈述（来源如上），没有编写本 PR 的入库证明。

- 用脚本把 `RhythmTimelineBasics.lean`（在 `64cfbd838e656b3df01886c9613bad6c35794cb5` 上）与 `Fm2596TimelineFrozen.lean` 逐条比对：去掉注释、规范化空白后，43 条公开 `theorem` 的签名（名字到 `:=` 之前）与四个辅助定义的全文相同；没有冻结清单以外的公开声明。这是文本比对，不是内核层面的类型比对。
- `RhythmTimelineWitnesses.lean` 的 SHA-256 是 `f1b2d0b36f69fb6181a0be2c4510299a763d99e4d1f828a45460534ed6ec5b4c`（在 `e602606c9c71f515f38a207bf1e2af0117421e03` 上重算）。
- 在 `e602606c9c71f515f38a207bf1e2af0117421e03` 的工作树上，断网 `bwrap`、只读包缓存、`LEAN_NUM_THREADS=4` 下 `lake build --wfail Chan.Proofs.RhythmTimelineBasics ChanTest.RhythmTimelineWitnesses` 退出 0（`Build completed successfully (2025 jobs).`）。主控没有在本机跑全包构建。
- 对 43 条定理与 10 条见证逐条 `#print axioms`（在把冻结的定义文件放进 `dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7` 的源码加这两个文件上做的，追平之前）：出现的公理只有 `propext`、`Classical.choice`、`Quot.sound`，没有 `sorryAx`。
- 在 `RhythmTimelineBasics.lean` 里检索 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`partial`、`extern`、`set_option`、`#eval`，没有命中。`RhythmTimelineWitnesses.lean` 里只命中上面说的两处 `set_option`。
- `python3 -I formal_math/verification/precheck/precheck.py . a6d35343b5f2b951467e40bd0edb765ee8e93712 e602606c9c71f515f38a207bf1e2af0117421e03 proof/fm-w3-rhythm-timeline` 输出 `PRECHECK GREEN OK e602606c9c71f515f38a207bf1e2af0117421e03 role=proof`。
- `git diff a6d35343b5f2b951467e40bd0edb765ee8e93712 e602606c9c71f515f38a207bf1e2af0117421e03 | git patch-id --stable` 为 `a8494917bc4d42211fbc05b716d3a73165d90434`。

## 追平记录

- `e602606c9c71f515f38a207bf1e2af0117421e03`：把主干 `a6d35343b5f2b951467e40bd0edb765ee8e93712`（PR #2620）并入，父提交依次是 `64cfbd838e656b3df01886c9613bad6c35794cb5` 与 `a6d35343b5f2b951467e40bd0edb765ee8e93712`，由 Git 自动完成，没有冲突。证明分支的提交 `64cfbd838e656b3df01886c9613bad6c35794cb5` 是在 PR #2620 合入之前、从主干 `dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7` 起的，那时定义文件还不在主干，单独检出它不能构建；并入之后才有 `formal_math/Chan/Defs/Signal/RhythmTimeline.lean`。这次追平发生在第一轮核验之前，核验直接绑定这个头，不涉及机械重绑定。

## 阶梯读数

这 43 条定理与 10 条见证都是移植，不计入第一级读数。没有定理升到第二级。

🤖 Generated with [Claude Code](https://claude.com/claude-code)

