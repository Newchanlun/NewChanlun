Refs #2592、#2593、#2596（map #2293 的 W3）。四条证明分支改的是互不相交的新文件，合成一张 PR 送核验。本 PR 不关票。

## 内容

`git diff --numstat 42ffbe3f4d9b96bcb28611cf54d8e13734683e5d d57c5b1a75fd9c688ab190a99a02995319bc9077` 是八个新增文件，共 10158 行，没有删除行（下表的行数按这个头计；头 `7171ee197302ab0a101903ffd29b2ff4ec73a53e` 上是 10160 行，差别来自返修提交，见「返修记录」）。不改已有文件，不改 `formal_math/Chan/Defs/`、声明锁与台账。

| 文件 | 行数 | 公开 `theorem` | 公开 `def` | `private theorem` | `private def` | 票 |
|---|---:|---:|---:|---:|---:|---|
| `formal_math/Chan/Proofs/AltBasics.lean` | 472 | 39 | 1 | 3 | 1 | #2593 乙组 |
| `formal_math/Chan/Proofs/SmallModelSegs.lean` | 193 | 3 | 4 | 3 | 0 | #2592 乙组 |
| `formal_math/Chan/Proofs/PenStateMachine.lean` | 8365 | 14 | 2 | 124 | 24 | #2596 第一组 |
| `formal_math/ChanTest/PenStateMachineWitnesses.lean` | 42 | 3 | 1 | 0 | 0 | #2596 第一组 |
| `formal_math/ChanTest/PenTransitionCounterexamples.lean` | 92 | 6 | 8 | 1 | 0 | #2596 第一组 |
| `formal_math/Chan/Proofs/RhythmBasics.lean` | 608 | 17 | 2 | 7 | 1 | #2596 第二、三组 |
| `formal_math/Chan/Proofs/RhythmBlindDraft.lean` | 273 | 7 | 9 | 12 | 1 | #2596 第二、三组 |
| `formal_math/ChanTest/RhythmWitnesses.lean` | 113 | 4 | 13 | 0 | 0 | #2596 第二、三组 |

公开 `theorem` 合计 93 条。`RhythmBlindDraft.lean` 另有 2 个公开 `inductive`（`ConstructionOutcome`、`Rhythm`，在命名空间 `Chan.Proofs.RhythmBlindDraft` 里，与主干 `Chan.Defs.Signal` 的同名类型是两套）。八个文件里没有以 `abbrev`、`instance`、`structure` 开头的顶层声明。

## 各文件说的事

- `AltBasics.lean`：M4 `Chan/Defs/Alt` 上的基础定理，按文件里的节依次是：方向与来源跨度、段的对偶与换价、方向交替区间序列、来源跨度不影响形态、折线（含三段重叠的刻画与一条非折线输入上的见证 `nonzigzag_endpoint_criterion_fails`）、折线上的成核与局部第三类事件、来源下标的保序重标。
- `SmallModelSegs.lean`：段表的小模型，三条定理。`common_seg_model`：两张段表端点序型相同，当且仅当它们是同一张 `Fin m` 小段表在两个严格保序嵌入下的像，`m` 不超过表长的四倍。`seg_model_exists`：每张段表都有一张 `Fin (4 * xs.length)` 上端点序型相同的段表。`seg_model_reduction`：固定方向与来源骨架后的归约，前提与结论见该定理的文档串。
- `PenStateMachine.lean`：`Chan.Defs.Base.PenOnlineState` 的编码与可达性；追加一根无包含合并 K 线后状态不消失；带 `oneEvent091` 前提的连接表定理与连接表各格可实现；整列是 `Chan.Defs.Base.klineNormalize` 的输出时，从构造状态或延伸状态追加一根后不落到反向的构造状态（4 条）。
- `PenStateMachineWitnesses.lean`：`091:34` 连接表字面读法的三条反例见证（延伸状态追加一根后直接到反向延伸状态）。
- `PenTransitionCounterexamples.lean`：六条见证。四条否定「不带规范化前提、对任意无包含合并 K 线列全称」的四条原陈述；两条说明以原始 K 线为时钟时，从延伸状态出发的两条不成立。
- `RhythmBasics.lean`：PR #2607 入锁的 `Chan.Defs.Signal.constructionOutcome?`、`inConstruction`、`rhythmAt?` 上的 17 条定理：结局无值的充要条件、起点处的读数、完成或失败后直到段表末尾不变、在构造中向起点方向封闭、完成与失败分别推出同侧与反侧的 `thirdOn` 见证（正深度为第三类点，深度零为类第三类点）、两侧不同时有值、三阶段与无值各自的充要条件、起点处读底或读顶的充要条件、有阶段之后直到段表末尾都有阶段、相邻切点均有阶段时其变化落在 `rhythmStep` 内、进入中间之后直到段表末尾都是中间。
- `RhythmBlindDraft.lean`：保留甲方稿的七个声明、四个枚举转换函数和七条定理。四条证明转换来回互逆；另外三条中，`inConstruction` 的布尔结果直接逐点相等，`constructionOutcome?`、`rhythmAt?` 的结果分别经 `Option.map outF`、`Option.map rhF` 后才与主干逐点相等。
- `RhythmWitnesses.lean`：四条在具体分解上用 `decide` 或 `decide +kernel` 证出的见证。`handBoundaries` 在买侧、卖侧各两份分解（`buyFail`、`buyDone`、`sellFail`、`sellDone`）上核对一类买卖点、第三类或类第三类买卖点、构造结局、`inConstruction` 与阶段读数；`fixedOrigin` 说同一价格列上观察起点取 0 时切点 8 处 `rhythmAt?` 为 `none`、取 8 时为 `some .bottom`；`guards` 与 `strictTouch` 核对若干边界读数，内容见各自的文档串。主干 `formal_math/Chan/Proofs/` 与 `formal_math/ChanTest/` 下已有 `decide +kernel` 的用法（如 `CanonicalTowerHistory.lean`、`Closeout2322Witnesses.lean`）。文件里有一处 `set_option maxRecDepth 16384`；主干 `formal_math/ChanTest/` 下已有同类设置（如 `Closeout2322Witnesses.lean` 的 `set_option maxRecDepth 10000`、`Closeout2320Witnesses.lean` 的 `set_option maxRecDepth 32768`）。

## 陈述的来源

冻结文件在孤立分支 `pack/w3-stmts` 的提交 `9bd14c19b444ebd06f910451252eff7a74404a38`，目录 `pack/w3-stmts/`。

| 冻结文件 | SHA-256 | 冻结评论 |
|---|---|---|
| `Fm15BFrozen.lean` | `30b6217014c9e82e969e0062aac2a3c647a2b2f2432fe1261ef29f548edc27f0` | https://github.com/Newchanlun/NewChanlun/issues/2593#issuecomment-7487296377 |
| `Fm14BFrozen.lean` | `5d579f4cd29df8efead4337718aa668cbe0845dccce13a6a826ad26cd7534820` | https://github.com/Newchanlun/NewChanlun/issues/2592#issuecomment-7493496177 |
| `Fm2596PenFrozen.lean` | `09fd1176fefd6410dc880140078fe4c7c8160ef44c4585a4736b2b2e9574dec6` | https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7483823169 |
| `Fm2596PenWitnesses.lean` | `1ac728715908f01505fe4cb20beca393a5afd3082320fc609bd745547c940962` | 同上 |
| `Fm2596PenR2Frozen.lean` | `29b3a7cec613dff7cc9d1c0fcbf60db293d488b532b5a30903149c77dcf71630` | https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7485586502 |
| `Fm2596PenR2Witnesses.lean` | `394c8704773dba46391c16ae16005267c0b955815e21c3a30ce0f28df4389ec9` | 同上 |
| `Fm2596RhythmFrozen.lean` | `91aaaf80718d126a0284add7d72f5789d079a927e61caf3d39ae652e2ab6cd43` | https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7485156251 |

各冻结评论记了每条陈述出自谁，这里只摘要：

- `Fm15BFrozen.lean`（40 条）：主控（Claude Fable 5.2）起草 37 条；非作者（`gpt-6.2-astra`）反例先行后，其中 1 条（`nonzigzag_endpoint_criterion_fails`）换成核验者给的陈述、见证与证明，核验者另补 3 条。
- `Fm14BFrozen.lean`（3 条定理、4 个辅助定义）：出自非作者（`gpt-6.2-astra`）的小模型设计评审，主控只整理了命名空间与文档串。这三条没有另派反例先行。
- `Fm2596PenFrozen.lean`（14 条定理、2 个辅助定义）与 `Fm2596PenWitnesses.lean`（3 条见证）：主控起草 12 条；反例先行后 9 条不变，3 条字面读法换成核验者给的带 `oneEvent091` 前提的版本，主控另加 2 条。这 14 条里有 4 条在证明阶段被内核反例否定（见下），本 PR 入库其余 10 条。
- `Fm2596PenR2Frozen.lean`（4 条）：主控给被否定的 4 条加上规范化前提后的版本，经第二轮反例先行。`Fm2596PenR2Witnesses.lean`（6 条见证，带证明）出自核验者，主控补了文档串。
- `Fm2596RhythmFrozen.lean`（17 条定理、2 个辅助定义）：主控起草，反例先行的结论是 17 条可冻结 17 条。

## 被否定的四条与替代

`Fm2596PenFrozen.lean` 里的 `transition_from_up_forming`、`transition_from_down_forming`、`transition_from_up_extending_not_down_forming`、`transition_from_down_extending_not_up_forming` 对任意无包含的 `MergedBar` 列全称。证明工位对每一条给了内核反例（合并 K 线的 `lowAt`、`highAt` 与来源跨度不是任何原始 K 线列规范化的结果）。这四条没有入库，也没有升到第二级；它们的否定是 `PenTransitionCounterexamples.lean` 的前四条见证。加上「整列是某条原始 K 线列经 `klineNormalize` 的输出」前提的四条是 `PenStateMachine.lean` 末尾的 `*_normalized`，已证。经过见 https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7484765227 。

## 证明的作者

- 四条证明分支的提交由 Mac 上的证明工位写出（请求的模型是 `gemini-4-neon`，`thought_level` 取 `high`；提供方回报实际运行的是 `gemini-4-neon-high`）。分支头：`proof/fm15-alt-basics` 为 `cb0ec6e42f9bed5ec8bceda162e27bd080325c53`，`proof/fm14-small-model-segs` 为 `ff8774d7ee4968f1f6c398a8f7497015e61a666e`，`proof/fm-w3-pen-state-machine` 为 `1fa5d67b0600deba03d70e10d06611177896d3ac`，`proof/fm-w3-rhythm-basics` 为 `fac504ae43bd7b9a6fbcc3626af408057060800e`。
- 按证明工位的回报，下列内容是移植，原作者是 `gpt-6.2-astra`（各核验、评审工位在任务草稿里写的），出处是分支 `wip/fm-pre-research-mirror` 上的提交：
  - `SmallModelSegs.lean` 的三条定理与 `private` 引理 `charts`、`eqSeg`：提交 `de1fe80ac634fc0fe6041d44e10089a94492e7db` 的 `pre-research/fm-pre-w3-cex-fm14/Design.lean`。第三条 `private` 引理 `price_map` 的证明体是证明工位改写的。
  - `PenStateMachine.lean` 里 20 项 `private` 声明（规范化输出无包含、极值下标落在来源跨度内、尾端局部性三组）：提交 `372494ea1be438431ba2158a68971ed1504026bd` 的 `pre-research/fm-pre-w3-cex-penstate-r2/`。
  - `PenTransitionCounterexamples.lean`：在提交 `7171ee197302ab0a101903ffd29b2ff4ec73a53e` 上与冻结的 `Fm2596PenR2Witnesses.lean` 逐字节相同（SHA-256 `394c8704773dba46391c16ae16005267c0b955815e21c3a30ce0f28df4389ec9`）；返修提交改了其中两句文档串，此后不再逐字节相同，见「返修记录」。
  - `RhythmBlindDraft.lean` 的等价证明：提交 `08fa3fb38b3855a3a931156498f6269c9006f0db` 的 `pre-research/fm-pre-w3-sm-collide/formal_math/Collide.lean`。其中甲方稿的七个声明是主控在盲写阶段写的定义。
  - `RhythmWitnesses.lean`：提交 `7cd9d1d8d36ebdef53d23a55e5c401e7472e4641` 的 `pre-research/fm-pre-w3-sm-seal/formal_math/Hands.lean`；证明工位给四条见证补了文档串。
  - `AltBasics.lean` 的 `nonzigzag_endpoint_criterion_fails`：照冻结文件里已带的证明。
- 主控把四条分支各用一个合并提交并入 `proof/fm-w3-foundation-batch2`，并入时没有改任何文件的内容。此后主控的提交有三个：`7171ee197302ab0a101903ffd29b2ff4ec73a53e`（见下一节）、返修提交与追平提交（见「返修记录」「追平记录」）。

## 与冻结清单的一处出入：`dir_flip_flip`

冻结文件 `Fm15BFrozen.lean` 把 `dir_flip_flip (d : Dir) : d.flip.flip = d` 列为公开定理。主干已有同题的 `Chan.Proofs.DirectionReadersStructure.dir_flip_flip`，冻结评论写的是入库时引用它。证明工位没有引用，在 `AltBasics.lean` 里自证了一条，回报的理由是不想为一条一行的定理导入那个模块。

主控的处理（提交 `7171ee197302ab0a101903ffd29b2ff4ec73a53e`，`git diff --numstat 08ad0bd9a5d5b9f4715118aea6b5d70f91cb2170 7171ee197302ab0a101903ffd29b2ff4ec73a53e` 是 `AltBasics.lean` 1 行增、1 行删）：把这条改成 `private theorem`，其余不动。于是本 PR 入库 `Fm15BFrozen.lean` 的 40 条里的 39 条公开定理，`dir_flip_flip` 不作为公开定理入库，只在文件内第 179 行的一处 `simp` 里用到。第一轮独立核验（https://github.com/Newchanlun/NewChanlun/pull/2617#issuecomment-7495082551 ）对这一处的裁定是放行：阻断清单的同题一项只约束公开定理，不要求为此新增导入。

## 主控在 SafeCode 本机核对过的事项

主控起草并冻结陈述（来源如上），没有编写本 PR 的入库证明。下面各项除注明的以外，都在提交 `7171ee197302ab0a101903ffd29b2ff4ec73a53e`（基线 `47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295`，返修与追平之前）上做；返修之后重做的核对见「返修记录」：

- 用脚本把入库文件与冻结文件逐条比对（去掉注释、规范化空白后，比公开 `theorem` 的签名，即名字到 `:=` 之前，和辅助定义的全文）。这是文本比对，不是内核层面的类型比对。结果：
  - `AltBasics.lean` 对 `Fm15BFrozen.lean`：39 条公开定理的签名、`Seg.withSource` 与 `private def step` 的全文相同；唯一的差别是 `dir_flip_flip` 多了 `private`；没有冻结清单以外的公开声明。
  - `SmallModelSegs.lean` 对 `Fm14BFrozen.lean`：3 条定理的签名与 4 个辅助定义的全文相同；没有清单以外的公开声明。
  - `PenStateMachine.lean`：14 条公开定理是 `Fm2596PenFrozen.lean` 里除被否定 4 条以外的 10 条，加 `Fm2596PenR2Frozen.lean` 的 4 条；签名与 `allowed091`、`oneEvent091` 的全文和冻结文件相同；没有这两份清单以外的公开声明。
  - `PenStateMachineWitnesses.lean` 对 `Fm2596PenWitnesses.lean`：3 条见证的签名与 1 个辅助定义的全文相同。
  - `PenTransitionCounterexamples.lean`：SHA-256 与 `Fm2596PenR2Witnesses.lean` 相同。
  - `RhythmBasics.lean` 对 `Fm2596RhythmFrozen.lean`：17 条定理的签名与 `rhythmStep`、`thirdOn` 的全文相同；没有清单以外的公开声明。
  - `RhythmBlindDraft.lean` 与 `RhythmWitnesses.lean` 没有冻结清单，主控没有把它们与镜像里的来源文件逐字比对。
- 断网 `bwrap`、只读包缓存、`LEAN_NUM_THREADS=4` 下，`lake build --wfail Chan.Proofs.AltBasics Chan.Proofs.SmallModelSegs Chan.Proofs.PenStateMachine Chan.Proofs.RhythmBasics Chan.Proofs.RhythmBlindDraft ChanTest.PenStateMachineWitnesses ChanTest.PenTransitionCounterexamples ChanTest.RhythmWitnesses` 退出 0（`Build completed successfully (2061 jobs).`，日志里没有 `warning`）。主控没有在本机跑全包构建。
- 在八个文件里检索 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`partial`、`extern`、`set_option`、`#eval`：只命中 `RhythmWitnesses.lean` 第 11 行的 `set_option maxRecDepth 16384`。另检索 `decide +kernel`：只在 `RhythmWitnesses.lean` 出现 3 处。
- `python3 -I formal_math/verification/precheck/precheck.py . 47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295 7171ee197302ab0a101903ffd29b2ff4ec73a53e proof/fm-w3-foundation-batch2` 输出 `PRECHECK GREEN OK 7171ee197302ab0a101903ffd29b2ff4ec73a53e role=proof`。
- `git diff 47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295 7171ee197302ab0a101903ffd29b2ff4ec73a53e | git patch-id --stable` 为 `6781555745278e90b69a33a53a9b61816fb789c9`。
- 在四条分支各自的头上（不是在合成后的提交上）逐条 `#print axioms`：`AltBasics.lean` 的 40 条、`SmallModelSegs.lean` 的 3 条、笔状态三个文件的 23 条、三阶段三个文件的 28 条。出现的公理只有 `propext`、`Classical.choice`、`Quot.sound`，没有 `sorryAx`。

## 返修记录

- `4f8f0ee2fffbbbd644b402143c34ae516c8515fd`（父提交 `7171ee197302ab0a101903ffd29b2ff4ec73a53e`）：按第一轮独立核验记录（https://github.com/Newchanlun/NewChanlun/pull/2617#issuecomment-7495082551 ，结论 `BLOCK`，绑定 `7171ee197302ab0a101903ffd29b2ff4ec73a53e`）给出的逐句替换清单订正 14 处文档串，替换句照核验记录的原文：`AltBasics.lean` 1 处（`zigzag_triple_bounds`），`PenStateMachine.lean` 5 处（`oneEvent091`、`state_persists`、`transition_from_up_extending`、`transition_from_down_extending`、规范化四条定理之前的节文档），`PenTransitionCounterexamples.lean` 2 处（`mkBars`、`ExcludedOnFreeInputs`），`RhythmBasics.lean` 4 处（`constructionOutcome?_settled`、`completed_imp_third`、`failed_imp_third`、`rhythm_step`），`RhythmBlindDraft.lean` 2 处（`Decomposition.inducedCenter?`、`inducedThird`）。`git diff --numstat 7171ee197302ab0a101903ffd29b2ff4ec73a53e 4f8f0ee2fffbbbd644b402143c34ae516c8515fd` 是五个文件：`AltBasics.lean` 1 增 1 删，`PenStateMachine.lean` 5 增 6 删，`RhythmBasics.lean` 4 增 4 删，`RhythmBlindDraft.lean` 2 增 3 删，`PenTransitionCounterexamples.lean` 2 增 2 删。只改文档串，不改签名、定义体与证明。同一轮核验对本正文指出的两句（`RhythmBasics.lean` 与 `RhythmBlindDraft.lean` 的内容摘要）也已照替换清单改写。
- `PenTransitionCounterexamples.lean` 与冻结件的关系：返修之后它与 `Fm2596PenR2Witnesses.lean` 的差别恰是上面那两句文档串（`diff` 两处各一行），其余逐字节相同。冻结件不改；入库文件以核验订正后的文档串为准。
- 订正之后主控在本机做的核对（在 `4f8f0ee2fffbbbd644b402143c34ae516c8515fd` 的文件内容上）：用同一个脚本重跑与冻结文件的比对，五个改过的文件里公开 `theorem` 的签名与辅助定义的全文和订正前的比对结果相同；断网、只读包缓存、`LEAN_NUM_THREADS=4` 下 `lake build --wfail` 同样八个模块退出 0（`Build completed successfully (2061 jobs).`，日志里没有 `warning`）；八个文件里检索同一组禁用构造，仍只命中 `RhythmWitnesses.lean` 第 11 行的 `set_option maxRecDepth 16384`。返修之后没有重跑 `#print axioms`（证明体没有改动）。

## 追平记录

- `d57c5b1a75fd9c688ab190a99a02995319bc9077`：把主干 `42ffbe3f4d9b96bcb28611cf54d8e13734683e5d` 并入，父提交依次是 `4f8f0ee2fffbbbd644b402143c34ae516c8515fd` 与 `42ffbe3f4d9b96bcb28611cf54d8e13734683e5d`，由 Git 自动完成，没有冲突。主干从 `47b8cdd626e3e3ed93d7ceff7c1cb5e697da7295` 到 `42ffbe3f4d9b96bcb28611cf54d8e13734683e5d`（PR #2616）的差分是 1 个文件：`.agents/playbooks/shipping.md`。合并前后 `formal_math` 子树的树对象同为 `1bbcfd433405168e0e75740bff0a38ccd597fd22`；`git diff 42ffbe3f4d9b96bcb28611cf54d8e13734683e5d d57c5b1a75fd9c688ab190a99a02995319bc9077 | git patch-id --stable` 为 `a7f9f82f0ddd2673db205c3cac19d2392e07c757`；预检输出 `PRECHECK GREEN OK d57c5b1a75fd9c688ab190a99a02995319bc9077 role=proof`。这次追平发生在返修之后、第二轮核验之前，第二轮核验直接绑定这个头，不涉及机械重绑定。

## 阶梯读数

W3 用三级阶梯（第一级 `gemini-4-neon`，第二级 `gpt-6.2-astra`，第三级主控）。按证明工位的逐条表：

- #2593 乙组：冻结 40 条，1 条照抄冻结文件里的证明不计读数，其余 39 条第一级证出 39 条。
- #2596 第一组第一轮：冻结 14 条定理加 3 条见证，第一级证出 13 条，4 条被内核反例否定，退回立项。
- #2596 第一组第二轮：冻结 4 条定理，第一级证出 4 条；6 条见证照冻结文件入库，不计读数。
- #2596 第二、三组：冻结 17 条，第一级证出 17 条；甲方稿等价与手工见证是移植，不计读数。
- #2592 乙组：3 条都是移植，不计读数。

没有定理升到第二级。

🤖 Generated with [Claude Code](https://claude.com/claude-code)

