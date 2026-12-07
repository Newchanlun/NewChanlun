**[OrderIntervals.lean:9 至 11](https://github.com/Newchanlun/NewChanlun/blob/916353180ee9fe04fc55eadd01e1ed82776edb21/formal_math/Chan/Proofs/OrderIntervals.lean#L9-L11)**

原句：本模块在线性序价格载体上证明 `Bar` 的包含与严格升降、`NonemptyInterval` 互转、两区间与多区间的重叠和缺口、
交区间 `interInterval`、包络区间 `hullInterval`、相对位置 `relPos` 与 `RelPos.Holds` 以及单调预处理映射
`Quantizer.mapBar` 的性质，并定义相对位置标签交换函数 `relPosSwap`。

替换：本模块在线性序价格载体上证明区间包含与严格升降、`Bar` 与 `NonemptyInterval` 互转、两个区间的重叠与缺口、区间表的公共交和非空区间表的包络、相对位置及单调预处理映射的性质，并定义标签交换函数 `relPosSwap`。

依据：第 123 至 133 行的缺口命题取两个区间；第 217 至 336 行关于区间表的命题判公共交及包络。基线的 `gapUp`、`gapDown` 均为二元谓词。

**[CutChainBasics.lean:8 至 10](https://github.com/Newchanlun/NewChanlun/blob/916353180ee9fe04fc55eadd01e1ed82776edb21/formal_math/Chan/Proofs/CutChainBasics.lean#L8-L10)**

原句：本模块基于 `Chan.Defs.Alt.CutChain` 定义单行块列表 `blocksOf`、跨行块列表 `allBlocks`
与相邻行三倍覆盖谓词 `ThreeFold`，并给出切点行块长度与端点界、跨行层状性、
`MultiAddress` 索引刻画与单调性，以及三倍覆盖下的块数界与深度界证明。

替换：本模块定义单行块列表 `blocksOf`、跨行块列表 `allBlocks` 与相邻行三倍覆盖谓词 `ThreeFold`，证明单行块数与端点界、跨行层状性和 `MultiAddress` 的索引性质。相邻行三倍覆盖给出相邻行块数界；若首行每块另至少跨三个原始段，则有逐层块数界；若所考察行还有块，则有深度界。

依据：`n = 1`、唯一切点行为 `[0,1]` 时，相邻行条件真、该行有一块，但数量界成为 `1 ≤ 0`，深度界成为 `3 ≤ 1`。第 649、660 行的首行条件不能省。

**[CutChainBasics.lean:29](https://github.com/Newchanlun/NewChanlun/blob/916353180ee9fe04fc55eadd01e1ed82776edb21/formal_math/Chan/Proofs/CutChainBasics.lean#L29)**

原句：相邻两行里，上一行的每个块至少覆盖下一行的三个块。

替换：按 `cuts.rows` 的顺序，后一行（上一级）的每个块，至少包含前一行（下一级）的三个块。

依据：第 31 至 32 行对 `p.2` 的块逐个量化，在 `p.1` 中计数。依序取 `[0,1,2,3]`、`[0,3]`，后一行的一块包含前一行的三块，反向不成立。

**[HistoryBasics.lean:213](https://github.com/Newchanlun/NewChanlun/blob/916353180ee9fe04fc55eadd01e1ed82776edb21/formal_math/Chan/Proofs/HistoryBasics.lean#L213)**

原句：修订量随延拓无界的例子：每个地址读出当前历史长度，追加一项就改写所有旧地址。

替换：对任意 `n`，可取长度为 `n` 的历史和地址表 `List.range n`。每个旧地址原读数为 `n`，追加一个 `()` 后变为 `n + 1`，恰好改写 `n` 个地址。

依据：第 214 至 218 行固定追加一项，随 `n` 改变的是历史和地址表。固定地址表时，第 182 行的定理给出上界 `addresses.length`；读数函数在 `k ≥ x.length` 时返回 `none`。

**[SymmetryBasics.lean:447 至 448](https://github.com/Newchanlun/NewChanlun/blob/916353180ee9fe04fc55eadd01e1ed82776edb21/formal_math/Chan/Proofs/SymmetryBasics.lean#L447-L448)**

原句：小模型归约：原域判定 `Φ` 与 `Fin (2 * n + 1)` 上的判定 `φ` 在端点序型相同的表上真假相同，
且 `φ` 对长度为 `n` 的小表都成立时，`Φ` 对原域上长度为 `n` 的表都成立。

替换：固定 `n`。若对原域中每张长度为 `n` 的表 `xs` 和小格上每张同端点序型的表 `ys`，都有 `Φ xs ↔ φ ys`，且 `φ` 对 `Fin (2 * n + 1)` 上每张长度为 `n` 的表都成立，则 `Φ` 对原域中每张长度为 `n` 的表都成立。

依据：第 451 行的 `hΦ` 只约束 `xs.length = n` 的输入。取 `n = 0`、`Φ xs := xs.length = 0`、`φ _ := True`，签名前提成立，但在同一张单项表上两者真假不同。

**PR 正文第 19 行，陈述的来源**

原句：每条公开定理的陈述先由主控（Claude Fable 5.2）写成草稿，经非作者（`gpt-6.2-astra`）做反例先行后冻结，冻结文件在孤立分支 `pack/w3-stmts` 的提交 `907fe04797fb00ff48ff659ed9ff2a50e3008b4b`，目录 `pack/w3-stmts/`：

替换：主控（Claude Fable 5.2）先起草 125 条陈述。非作者（`gpt-6.2-astra`）做反例核验与小模型设计评审后，主控按冻结评论修订草稿，并补入核验者给出的 5 个区间见证和评审补出的 3 条小模型陈述。冻结的 133 条见孤立分支 `pack/w3-stmts` 的提交 `907fe04797fb00ff48ff659ed9ff2a50e3008b4b`，目录 `pack/w3-stmts/`：

依据：四份立项草稿分别有 51、27、29、18 条。[#2590 冻结评论](https://github.com/Newchanlun/NewChanlun/issues/2590#issuecomment-7483658084)记载 5 个见证由核验者给出；[#2592 冻结评论](https://github.com/Newchanlun/NewChanlun/issues/2592#issuecomment-7483955044)另外补入 `common_bar_model`、`bar_natural_invariant`、`nonnatural_witness`，并注明连带放宽的宇宙层没有逐条另验。

**PR 正文第 37 行，联动更正作者归属**

原句：主控是陈述的作者，不是证明的作者。

替换：主控起草立项陈述、整理评审补项并冻结清单，没有编写本 PR 的入库证明。

依据：五个补充见证和三条小模型补项不能一并归为主控原创；第 32 行对五份移植证明的说明与 [#2592 结果评论](https://github.com/Newchanlun/NewChanlun/issues/2592#issuecomment-7484654240)一致。
