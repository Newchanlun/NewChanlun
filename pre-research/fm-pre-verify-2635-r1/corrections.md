### 第 4 项：源码中需要替换的文字

以下行号属于绑定的头提交。每项依次给出原句、替换句和依据。

1. `Chan/Proofs/KlineBasics.lean:536`：「无包含输入上是恒等；幂等」改为「相邻无包含时逐根保留；取值域后再规范化，值域不变」。第 542、551 行没有声称带来源字段的输出幂等。对 `[5,10]、[6,9]` 向上合并，再以值域重做，唯一输出的 `rawCount` 从 2 变为 1。
2. `Chan/Proofs/KlineBasics.lean:687`：「追加一根：只看输出就能续算」改为「追加一根：给定初始方向策略，可从已有输出续算」。单根 `[5,10]` 在两种策略下的输出相同，追加 `[6,9]` 后分别得到 `[6,10]` 和 `[5,9]`。两种输出的区别由 Lean 核验。
3. `ChanTest/KlineBasicsWitnesses.lean:39`：「初始方向在首对包含时改变输出」改为「在 firstPairIncl 的两根输入上，初始方向改变输出」。两根相同的 `[1,1]` 也有包含关系，两种策略的完整输出却相同；该反例已过内核。
4. `ChanTest/KlineBasicsWitnesses.lean:48`：「追加一根会改写末项，但不动更早的项」改为「在 growBase 后追加 [4,7]，只改写原末项」。第 52 至 55 行只算这次追加；追加不包含的新根时原末项也不动，例如 `[1,1]` 后接 `[2,2]`。
5. `ChanTest/KlineBasicsWitnesses.lean:58`：「包含不传递：顺序合并的结果依赖次序」改为「三根区间的包含关系不传递；给出按所列次序规范化的结果」。第 64 至 68 行只算一个排列，没有比较两个次序的输出。
6. `ChanTest/CenterBasicsWitnesses.lean:51`：「`zSegs` 与偶数位：方向不交替时不相等」改为「在 xsNonAlt 的这组三段上，zSegs 不等于覆盖列的偶数位」。第 56 至 58 行只断言 `window? xsNonAlt 0 3` 的结果。
7. `Chan/Proofs/ProxyKernel.lean:1080`：「细周期上调参数读不出粗周期的图」改为「两条路径的粗收盘采样相同；当 α < 1 时，细周期 EMA 在时刻 3 不同」。第 1082、1088 行固定两条价格路径、奇数采样点和 EMA；没有对任意指标、任意调参或整张粗周期图陈述定理。
8. `Chan/Proofs/StructImpulseBasics.lean:783`：「窗内确有非负峰值时，单峰正变差等于该段速度本身，不只是加零样本后的峰。」改为「从零基速开始，把段速度分成先非降、后非升的两段；若窗内某段达到非负最大速度，则从静止起算的正变差等于该段速度。」第 787 行要求把 0 接在上升段之前。裸序列 `[-1,2]` 虽非降且峰为 2，从零起算的正变差却是 3。
9. `ChanTest/StructImpulseWitnesses.lean:71`：「回吐趋于消失时读数不趋于并成一段后的读数」改为「回吐量取 1/10 与 1/1000 时，三段窗的读数均不同于合并后的单段窗」。第 89 至 92 行验证两个点与单段对照，没有极限量词。
10. `ChanTest/StructImpulseWitnesses.lean:163`：「三难的反侧见证：所有数值均由受锁读数求得」改为「端点三难的反例与补充判例，使用受锁读数、本批辅助定义及代理指标」。第 175、197、217 行分别用到 `sumSingles`、`compensated`、`speedIncrements`，第 245、249 行还调用 `macdSeq`、`posSum`；这些名字都不在基线声明锁里。
11. `ChanTest/StructImpulseWitnesses.lean:195`：「零基速作单段检查点时，扣除各单段贡献的函数仍可加且会读窗外。」改为「零基速作单段检查点时，单段 C 在来速 0、−1 下分别读 0、1；本例的切分满足 −4 = −5 + 1。一般可加性见 compensated_profile。」第 196 至 199 行只给四个数，一般命题在证明文件第 690 至 692 行。

### 第 5 项：PR 正文中需要替换的文字

1. 第 24 行：「下面照录各文件里的节标题，每条定理的前提与结论以文件为准。」改为「下面概述四个证明文件的主要章节，每条定理的前提与结论以文件为准。」例如证明文件第 472 行的标题后半句是「单段取零的量词决定是否有三个独立条件」，正文只写「端点三难」；辅助章节也未列出。
2. 第 27 行中的「无包含输入上是恒等、幂等」改为「相邻无包含时逐根保留，取值域后再规范化不改变值域」；同一行的「追加一根只看输出就能续算」改为「给定初始方向策略，追加一根可从已有输出续算」。依据是第 4 项的第 1、2 条。
3. 第 28 行中的「细周期上调参数读不出粗周期的图」改为「两条路径在粗收盘采样点相同，但 α < 1 的细周期 EMA 在时刻 3 将二者区分」。依据是第 4 项的第 7 条。
4. 第 30 行：「四个 `ChanTest` 文件是具体输入上的判例，用 `decide` 或 `decide +kernel` 证出；`StructImpulseWitnesses.lean` 里另有两条对任意正有理回吐量陈述的判例，证明用到 `linarith` 一类战术。」改为「四个 ChanTest 文件共有 43 条具体输入判例。StructImpulseWitnesses.lean 的 23 条也是闭判例；接受任意正有理回吐量的是辅助定义 dip，其中用 linarith 建立合法窗。修订稿 r1 的两条带参数定理没有入库。」`r1` 的 `readings_dip_formula`、`readings_uniform_gap_across_merge` 在 `r2` 被移出；入库第 225、229 行是 `dip_formula_closed`、`uniform_gap_closed`，都没有参数。
5. 第 34 行中的「`endpoint_trilemma` 对任意参数陈述；`cutAdditive_all_singles_zero` 说 `none` 口径下不用 `WindowLocal` 就推出恒零。」改为「对任意 test，endpoint_trilemma 都要求 WindowLocal F、CutAdditive side F 和 SingleZero test F 才推出恒零。取 none 时，后两项已经足够，可以去掉 WindowLocal F。」原句没交代仍须可加。Lean 反例：忽略来速，在单段上读 0、在多段上读 1，满足局部性和 `SingleZero none`，但在 `wBC` 上读 1。
6. 第 84 行中的「`CenterBasicsWitnesses.lean` 的节标题与文档串里出现课行号 `054:24`」改为「CenterBasicsWitnesses.lean 第 19、94 行的节标题及第 22 行的节说明出现课行号 054:24」。三次都在 `/-!` 节文档中，公开声明的 `/--` 文档串没有这一字样。
