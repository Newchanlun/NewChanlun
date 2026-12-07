**[AltBasics.lean:262](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/formal_math/Chan/Proofs/AltBasics.lean#L262)**

原句：折线上连续三段的公共交的两端，等于首末两段之交的两端。

替换：折线上连续三段值域下端点的最大值，等于首末两段下端点的最大值；三段值域上端点的最小值，等于首末两段上端点的最小值。这两个等式不要求三段有公共点。

依据：第 263 至 268 行只比较 max/min。Lean 验过折线 4→6→1→3：下端点的最大值为 4，上端点的最小值为 3，公共交为空。

**[PenStateMachine.lean:42](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/formal_math/Chan/Proofs/PenStateMachine.lean#L42)**

原句：构造阶段：尾端分型的中心不变，或者新尾端分型的中心恰是追加前的末根。

替换：构造阶段：追加前后都须有尾端保留分型；在此前提下，两者中心相同或新中心恰是追加前的末根时，条件为真。

依据：第 45 至 53 行先匹配两个 some。Lean 验过老笔、取早、点价 [2,1] 追加 2：新中心恰是旧末根，旧末分型为 none，传入构造态时 oneEvent091 仍为 false。

**[PenStateMachine.lean:278](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/formal_math/Chan/Proofs/PenStateMachine.lean#L278)**

原句：有状态之后再追加一根，状态不会消失。

替换：若追加后的整列无包含，且追加前的笔状态有值，则追加一根后仍有状态。

依据：第 279 至 282 行显式要求 IsInclusionFree (bars ++ [b])；结论是 isSome，不是状态值不变。证明未实质使用 hfree，也不改变公开签名。

**[PenStateMachine.lean:419](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/formal_math/Chan/Proofs/PenStateMachine.lean#L419)**

原句：带 `oneEvent091` 前提时，`(1,1)` 之后方向仍向上。

替换：若追加后的整列无包含，前状态为 `(1,1)`，后状态为 `some t`，且 `oneEvent091` 为真，则 `t.dir = .up`。

依据：第 420 至 424 行同时要求 hfree、hs、ht、hstep。

**[PenStateMachine.lean:429](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/formal_math/Chan/Proofs/PenStateMachine.lean#L429)**

原句：带 `oneEvent091` 前提时，`(-1,1)` 之后方向仍向下。

替换：若追加后的整列无包含，前状态为 `(-1,1)`，后状态为 `some t`，且 `oneEvent091` 为真，则 `t.dir = .down`。

依据：第 430 至 434 行有同样四个前提。

**[PenStateMachine.lean:8284 至 8285](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/formal_math/Chan/Proofs/PenStateMachine.lean#L8284-L8285)**

原句：第一轮冻结的四条不带额外前提的转移陈述，在任意 `MergedBar` 输入上为假：反例用的合并 K 线，其 `lowAt`、`highAt` 与来源跨度不是任何原始 K 线列规范化的结果。

替换：第一轮冻结的四个全称命题各有反例：反例整列的极值下标与来源跨度不可能来自任何原始 K 线列的规范化输出。

依据：反例否定全称，不是每个输入都违反转移禁格。第 8288 至 8362 行反而证明四个禁格在规范化输入上成立。

**[PenTransitionCounterexamples.lean:22](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/formal_math/ChanTest/PenTransitionCounterexamples.lean#L22)**

原句：来源跨度都取 `[0,0]`，极值下标取数据里给的数；这样的合并 K 线不是任何原始 K 线列规范化的输出。

替换：来源跨度都取 `[0,0]`，极值下标取数据中的数。`formingData` 和 `extendingData` 均含非零极值下标，因此由这两份数据生成的整列不能是规范化输出。

依据：第 24 行的 xs 是任意列表。Lean 验过非空反例：mkBars false [(1,0)] 就是一根低高均为 1 的原始 K 线的规范化输出。

**[PenTransitionCounterexamples.lean:29](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/formal_math/ChanTest/PenTransitionCounterexamples.lean#L29)**

原句：对任意无包含的合并 K 线列全称的转移禁格：前状态为 `s` 时，追加一根之后的状态不是 `t`。

替换：对自然数价格的任意合并 K 线列，若追加后的整列无包含，前状态为 `some s`，后状态为 `some u`，则 `u ≠ t`。

依据：第 31 行只量化 MergedBar Nat，而非任意价格类型。这一特例足以反驳原来的多态全称命题。

**[RhythmBasics.lean:172](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/formal_math/Chan/Proofs/RhythmBasics.lean#L172)**

原句：结局一旦不是「在构造中」，观察切点再往后（不超出段表）结局不变。

替换：若当前结局为 `some .completed` 或 `some .failed`，则同侧读数在其后直到段表末尾都不变。

依据：第 173 至 178 行要求读数为 some o 且 o ≠ .forming。仅仅不等于 some .forming 不够：buyDone 买侧在切点 7 为 none，在切点 8 为 some .forming，已用 Lean 核过。

**[RhythmBasics.lean:269](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/formal_math/Chan/Proofs/RhythmBasics.lean#L269)**

原句：结局为完成时，起点与观察切点之间有一个切点是同侧的第三类买卖点。

替换：结局为完成时，从起点到观察切点之间至少有一个切点满足同侧 `thirdOn`：正深度为第三类点，深度零为类第三类点。

依据：第 270 至 273 行的结论是 thirdOn = true。深度零的 buyDone 在 14 完成，类三买为真，所有切点的正式三买都为假；已用 Lean 核过。

**[RhythmBasics.lean:316](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/formal_math/Chan/Proofs/RhythmBasics.lean#L316)**

原句：结局为失败时，起点与观察切点之间有一个切点是反侧的第三类买卖点。

替换：结局为失败时，从起点到观察切点之间至少有一个切点满足反侧 `thirdOn`：正深度为第三类点，深度零为类第三类点。

依据：第 317 至 320 行用 side.flip。深度零的 buyFail 在 13 失败，类三卖为真，所有切点的正式三卖都为假；已用 Lean 核过。

**[RhythmBasics.lean:530](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/formal_math/Chan/Proofs/RhythmBasics.lean#L530)**

原句：三阶段的状态机：固定分解与力度判定，观察切点前进一格，阶段变化落在 `rhythmStep` 内。

替换：固定分解与力度判定，若相邻切点分别读出 `some a` 和 `some b`，则 `rhythmStep a b = true`。

依据：第 531 至 534 行要求两次均为 some。Lean 验过 buyDone 在 14 为 some .middle，15 为 none；这一步没有可传给 rhythmStep 的后阶段。

**[RhythmBlindDraft.lean:26](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/formal_math/Chan/Proofs/RhythmBlindDraft.lean#L26)**

原句：作为甲方稿内部辅助，主干采用 `Chan.Defs.Signal.constructionOutcome?` 中的同类筛选，两者经 `outcomeEq` 等价。

替换：甲方稿从整份中枢列表中取首个 `d.origin ≤ z.start` 的中枢；主干构造结局函数内联了相同筛选。

依据：第 27 至 28 行无观察切点参数。主干 Rhythm.lean:33 内联 filter/head?；outcomeEq 在第 217 至 218 行比较的是最终结局，不是两个筛选器。

**[RhythmBlindDraft.lean:30 至 31](https://github.com/Newchanlun/NewChanlun/blob/7171ee197302ab0a101903ffd29b2ff4ec73a53e/formal_math/Chan/Proofs/RhythmBlindDraft.lean#L30-L31)**

原句：盲写对撞的甲方稿：所引发的中枢在给定切点走出指定侧的第三类买卖点。作为甲方稿内部辅助，主干采用 `Chan.Defs.Signal.constructionOutcome?` 中的按深度分派读法，两者经 `outcomeEq` 等价。

替换：甲方稿检查指定侧的第三类或类第三类点，并要求该切点的最近中枢就是首个满足 `d.origin ≤ z.start` 的中枢。主干在构造结局函数内按深度选读；`outcomeEq` 比较的是最终结局。

依据：第 33 至 36 行的两个判据同时生效；主干 Rhythm.lean:36 至 51 的 hasThird 与最近中枢判断是分开的，outcomeEq 的类型不含 inducedThird 的逐点等式。

**PR 正文:27**

原句：`RhythmBasics.lean`：PR #2607 入锁的 `Chan.Defs.Signal.constructionOutcome?`、`inConstruction`、`rhythmAt?` 上的 17 条定理：结局无值的充要条件、起点处的读数、结局确定后不变、在构造中向起点方向封闭、完成与失败各对应一个第三类买卖点、两侧不同时有值、三阶段与无值各自的充要条件、起点处读底或读顶的充要条件、有阶段之后直到段表末尾都有阶段、阶段沿切点前进一格时的变化落在 `rhythmStep` 内、进入中间之后直到段表末尾都是中间。

替换：`RhythmBasics.lean`：PR #2607 入锁的 `Chan.Defs.Signal.constructionOutcome?`、`inConstruction`、`rhythmAt?` 上的 17 条定理：结局无值的充要条件、起点处的读数、完成或失败后直到段表末尾不变、在构造中向起点方向封闭、完成与失败分别推出同侧与反侧的 `thirdOn` 见证（正深度为第三类点，深度零为类第三类点）、两侧不同时有值、三阶段与无值各自的充要条件、起点处读底或读顶的充要条件、有阶段之后直到段表末尾都有阶段、相邻切点均有阶段时其变化落在 `rhythmStep` 内、进入中间之后直到段表末尾都是中间。

依据：第 269、316、530 行所述类型和上述深度零、越界见证限定了这三个分句。

**PR 正文:28**

原句：`RhythmBlindDraft.lean`：盲写对撞里没有被取用的那份稿（甲方稿）的七个声明，四个在两套枚举之间来回的函数，以及七条定理：四条说来回互逆，三条说甲方稿的 `constructionOutcome?`、`inConstruction`、`rhythmAt?` 与主干入锁的三个函数逐点相等。

替换：`RhythmBlindDraft.lean`：保留甲方稿的七个声明、四个枚举转换函数和七条定理。四条证明转换来回互逆；另外三条中，`inConstruction` 的布尔结果直接逐点相等，`constructionOutcome?`、`rhythmAt?` 的结果分别经 `Option.map outF`、`Option.map rhF` 后才与主干逐点相等。

依据：第 217 至 218、244 至 245、253 至 254 行。两个 Option 的元素是不同归纳类型，只有 insideEq 两端可直接比较。
