Refs #2590、#2591、#2592、#2593（map #2293 的 W3）。四张票各有一条证明分支，改的是互不相交的新文件，合成一张 PR 送核验。本 PR 不关票。

## 内容

新增五个文件，共 2099 行（行数按提交 `09315a3c1862ce5947233cebb954d99804fa5e6f` 计），不改已有文件，不改 `formal_math/Chan/Defs/`、声明锁与台账。

| 文件 | 行数 | 公开 `theorem` | 公开 `def` 或 `abbrev` | `private theorem` | 票 |
|---|---:|---:|---:|---:|---|
| `formal_math/Chan/Proofs/OrderIntervals.lean` | 543 | 51 | 1 | 8 | #2590 |
| `formal_math/ChanTest/OrderIntervalsWitnesses.lean` | 60 | 5 | 4 | 0 | #2590 |
| `formal_math/Chan/Proofs/HistoryBasics.lean` | 364 | 27 | 0 | 1 | #2591 |
| `formal_math/Chan/Proofs/SymmetryBasics.lean` | 465 | 32 | 8 | 7 | #2592 |
| `formal_math/Chan/Proofs/CutChainBasics.lean` | 667 | 18 | 3 | 20 | #2593 甲组 |

`SymmetryBasics.lean` 另有 1 个私有缩写 `rank`（`private abbrev`）。公开 `theorem` 合计 133 条。

## 陈述的来源

主控（Claude Fable 5.2）先起草 125 条陈述。非作者（`gpt-6.2-astra`）做反例核验与小模型设计评审后，主控按冻结评论修订草稿，并补入核验者给出的 5 个区间见证和评审补出的 3 条小模型陈述。冻结的 133 条见孤立分支 `pack/w3-stmts` 的提交 `907fe04797fb00ff48ff659ed9ff2a50e3008b4b`，目录 `pack/w3-stmts/`：

| 冻结文件 | SHA-256 | 冻结评论 |
|---|---|---|
| `Fm12Stmts.lean` | `db4844e1232ae472a10c41f05daa54892b26c5a2bca8bbc6107d658bcb562f75` | https://github.com/Newchanlun/NewChanlun/issues/2590#issuecomment-7483658084 |
| `Fm12Witnesses.lean` | `e3884c4da5950d2d950363ecd131d22e95cb8bd17e7f9a565b0a844c1314758c` | 同上 |
| `Fm13Stmts.lean` | `bced83915632d4e25dd1d94a6dfde84a182b3214dfdb50ca9e7c71dbbe7ccdec` | https://github.com/Newchanlun/NewChanlun/issues/2591#issuecomment-7483659281 |
| `Fm14Frozen.lean` | `c1e6447015d40c83dcac1f26e6928481752b55ac07d8603f97ca8da83654a7d7` | https://github.com/Newchanlun/NewChanlun/issues/2592#issuecomment-7483955044 |
| `Fm15AFrozen.lean` | `9a8b0c107ac562552f0ed3101e5901a0aff0ad7fb14f5bed888fc0c57ce88c84` | https://github.com/Newchanlun/NewChanlun/issues/2593#issuecomment-7483660688 |

## 证明的作者

- 四条证明分支的提交由 Mac 上的证明工位写出（请求的模型是 `gemini-4-neon`，`thought_level` 取 `high`；提供方回报实际运行的是 `gemini-4-neon-high`）。分支头：`proof/fm12-order-intervals` 为 `aee45941fcd0d9950a6c854ab4ae8a2b40512735`，`proof/fm13-history-basics` 为 `2e35f8deb18d8bd9e6c68ccc3b6933f6287360df`，`proof/fm14-symmetry-basics` 为 `fc0332a9b0abd4a886b66f27edc6fdbe36b5ba33`，`proof/fm15-cutchain-basics` 为 `fc6832a517336e4a8a1a00bf6bfdb6d1e3d20206`。
- `SymmetryBasics.lean` 里 `compress_sameOrderType`、`common_bar_model`、`bar_natural_invariant`、`small_model_reduction`、`nonnatural_witness` 五条的证明，按证明工位的回报，移植自 `gpt-6.2-astra` 在陈述设计评审时写的草稿（分支 `wip/fm-pre-research-mirror` 提交 `de1fe80ac634fc0fe6041d44e10089a94492e7db` 的 `pre-research/fm-pre-w3-cex-fm14/`）。
- 主控把四条分支各用一个合并提交并入 `proof/fm-w3-foundation-batch1`，并入时没有改任何文件的内容。此后主控对文档串的订正见「返修记录」。

## 主控在 SafeCode 本机核对过的事项

主控起草立项陈述、整理评审补项并冻结清单，没有编写本 PR 的入库证明。下面各项是在提交 `65eb279c6fb1e3650bf61fc8cceab187495f30a8`（四条分支并入之后、追平主干之前，基线 `4f151271be6c716cac7cea797d02f02b5a54b4cd`）或其父分支头上做的：

- 用脚本把五个文件与对应的冻结文件逐条比对：去掉注释、规范化空白后，133 条公开 `theorem` 的签名（名字到 `:=` 之前）与 16 个公开辅助定义的全文相同；没有冻结清单以外的公开声明。这是文本比对，不是内核层面的类型比对。
- 对 133 条公开定理逐条 `#print axioms`：出现的公理只有 `propext`、`Classical.choice`、`Quot.sound`，没有 `sorryAx`。
- 在五个文件里检索 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`partial`、`extern`、`set_option`、`#eval`，没有命中。
- `python3 -I formal_math/verification/precheck/precheck.py` 在 `65eb279c6fb1e3650bf61fc8cceab187495f30a8` 上输出 `PRECHECK GREEN OK 65eb279c6fb1e3650bf61fc8cceab187495f30a8 role=proof`。
- 断网 `bwrap`、只读包缓存、`LEAN_NUM_THREADS=4` 下，对 `65eb279c6fb1e3650bf61fc8cceab187495f30a8` 的 `formal_math` 源码跑全包 `lake build --wfail`，退出 0（`Build completed successfully (3812 jobs).`）。

本机没有跑七步闸门（本机的沙箱策略挡住闸门第 6 步），七步闸门与非作者独立核验在 Mac 上做，结论以绑定具体提交的核验记录为准。

## 追平记录

- `916353180ee9fe04fc55eadd01e1ed82776edb21`：把主干 `cf482eae3b411769f6e7de4813453fdbf59e94ec` 并入（主干从 `4f151271be6c716cac7cea797d02f02b5a54b4cd` 到 `cf482eae3b411769f6e7de4813453fdbf59e94ec` 的差分落在 `.github/` 下的 3 个文件）。合并前后 `formal_math` 子树的树对象同为 `8cb504d643abb5989561772b7e2a069fd53daef5`；`git diff cf482eae3b411769f6e7de4813453fdbf59e94ec 916353180ee9fe04fc55eadd01e1ed82776edb21 | git patch-id --stable` 为 `b811ac34ccf7fd8f5be46d90a9f46fc2c21e22b3`，与追平前 `git diff 4f151271be6c716cac7cea797d02f02b5a54b4cd 65eb279c6fb1e3650bf61fc8cceab187495f30a8` 的结果相同；预检在该提交上输出 `PRECHECK GREEN OK 916353180ee9fe04fc55eadd01e1ed82776edb21 role=proof`。

## 返修记录

- `09315a3c1862ce5947233cebb954d99804fa5e6f`（父提交 `916353180ee9fe04fc55eadd01e1ed82776edb21`）：按第一轮独立核验记录（https://github.com/Newchanlun/NewChanlun/pull/2600#issuecomment-7485286856 ，结论 `BLOCK`，绑定 `916353180ee9fe04fc55eadd01e1ed82776edb21`）给出的逐句替换清单订正文档串。替换了五处：`CutChainBasics.lean` 的模块文档与 `ThreeFold` 的文档串，`HistoryBasics.lean` 里 `revision_unbounded` 的文档串，`SymmetryBasics.lean` 里 `small_model_reduction` 的文档串（以上四处是阻断项），以及 `OrderIntervals.lean` 的模块文档（核验记录里列为观察的一处）。替换句照核验记录的原文。`git diff --numstat 916353180ee9fe04fc55eadd01e1ed82776edb21 09315a3c1862ce5947233cebb954d99804fa5e6f` 是四个文件 5 行增、10 行删。同一轮核验对本正文指出的两句（陈述的来源、主控的角色）也已照替换清单改写。
- 订正之后主控在本机做的核对：用同一个脚本把四个改过的文件与冻结文件比对，公开 `theorem` 的签名与公开辅助定义的全文仍相同；断网 `lake build --wfail Chan.Proofs.OrderIntervals Chan.Proofs.HistoryBasics Chan.Proofs.SymmetryBasics Chan.Proofs.CutChainBasics ChanTest.OrderIntervalsWitnesses` 退出 0；预检输出 `PRECHECK GREEN OK 09315a3c1862ce5947233cebb954d99804fa5e6f role=proof`。`git diff cf482eae3b411769f6e7de4813453fdbf59e94ec 09315a3c1862ce5947233cebb954d99804fa5e6f | git patch-id --stable` 为 `3a3d853a82e213ee043517163842a48082b2e613`；该提交的 `formal_math` 子树的树对象为 `31018d4dbed59dc707102024d9937459c507774f`。

## 阶梯读数

W3 用三级阶梯（第一级 `gemini-4-neon`，第二级 `gpt-6.2-astra`，第三级主控）。按证明工位的逐条表：#2590 冻结 56 条，第一级证出 56 条；#2591 冻结 27 条，第一级证出 27 条；#2593 甲组冻结 18 条，第一级证出 18 条；#2592 冻结 32 条，其中 27 条第一级证出，另 5 条是上面说的移植，不计入第一级读数。没有定理升到第二级。

🤖 Generated with [Claude Code](https://claude.com/claude-code)

