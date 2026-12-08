1. `Chan/Proofs/KlineBasics.lean:536`：「二、相邻无包含时逐根保留；取值域后再规范化，值域不变」。第 3 项吻合，第 4 项通过。第 542 行在相邻无包含前提下输出逐项 `singleton`，第 551 行只比较值域。内核实算：包含的两根重做后值域相同，`rawCount` 从 2 变为 1。

2. `Chan/Proofs/KlineBasics.lean:687`：「五、追加一根：给定初始方向策略，可从已有输出续算」。第 3 项吻合，第 4 项通过。第 690、695、725 行的空列、有包含、无包含三个分支覆盖追加情形；所需的原长由第 605 行的 `rawCount` 总和恢复。同一根 `[5,10]` 的输出相同，但追加 `[6,9]` 后两种策略分别给 `[6,10]` 和 `[5,9]`。

3. `ChanTest/KlineBasicsWitnesses.lean:39`：「在 firstPairIncl 的两根输入上，初始方向改变输出」。第 3 项吻合，第 4 项通过。`firstPairIncl` 正是上述两根，内核得到两份不同的六字段输出；对照两根相同的 `[1,1]`，两策略输出相同。

4. `ChanTest/KlineBasicsWitnesses.lean:48`：「在 growBase 后追加 [4,7]，只改写原末项」。第 3 项吻合，第 4 项通过。内核实算第一项始终是 `[1,5,0,0,0,0]`，末项从 `[3,8,1,1,1,1]` 变成 `[4,8,1,2,2,1]`，长度仍为 2。

5. `ChanTest/KlineBasicsWitnesses.lean:58`：「三根区间的包含关系不传递；给出按所列次序规范化的结果」。第 3 项吻合，第 4 项通过。内核在 `[2,6]`、`[1,9]`、`[3,8]` 上算得前两对相邻区间有包含、首尾没有；按此顺序向上规范化的唯一项为 `[3,9,0,2,2,1]`。

6. `ChanTest/CenterBasicsWitnesses.lean:51`：「在 xsNonAlt 的这组三段上，zSegs 不等于覆盖列的偶数位」。第 3 项吻合，第 4 项通过。`xsNonAlt` 的方向为上、上、下。内核算出 `window? xsNonAlt 0 3` 中比较 `zSegs = evens cover` 得 `some false`；`evens` 从下标 0 开始隔一项取一项。

7. `Chan/Proofs/ProxyKernel.lean:1080`：「七、两条路径的粗收盘采样相同；当 α < 1 时，细周期 EMA 在时刻 3 不同」。第 3 项吻合，第 4 项通过。第 1082 行量化所有奇数点 `2*t+1`，第 1088 行对合法参数 `0 < α < 1` 比较时刻 3，差为 `(1-α)*α`。首值播种取 `α=1/2`，内核分别得 0、1/4。

8. `Chan/Proofs/StructImpulseBasics.lean:783`：「从零基速开始，把段速度分成先非降、后非升的两段；若窗内某段达到非负最大速度，则从静止起算的正变差等于该段速度。」。第 3 项吻合，第 4 项通过。第 784 行起要求 `0 :: up` 非降、`up.getLastD 0 :: down` 非升，并要求见证段在窗内、速度最大且非负。单段 C 速度 2、从零正变差 2；去掉零基速条件，裸序列 `[−1,2]` 峰为 2，正变差为 3。两例均经内核实算。

9. `ChanTest/StructImpulseWitnesses.lean:71`：「回吐量取 1/10 与 1/1000 时，三段窗的读数均不同于合并后的单段窗」。第 3 项吻合，第 4 项通过。内核对两组三段窗分别得 `(11/10,31/5)`、`(1001/1000,3001/500)`，合并后的单段窗为 `(2,2)`。原定理只有这两个回吐量。

10. `ChanTest/StructImpulseWitnesses.lean:163`：「端点三难的反例与补充判例，使用受锁读数、本批辅助定义及代理指标」。第 3 项吻合，第 4 项通过。第 170、176 行使用声明锁中的 `impulseIn`、`impulseZero`；第 175、197、217 行使用本批的 `sumSingles`、`compensated`、`speedIncrements`；第 245、249 行使用代理 `macdSeq`、`posSum`。后五个名不在声明锁内。

11. `ChanTest/StructImpulseWitnesses.lean:195`：「零基速作单段检查点时，单段 C 在来速 0、−1 下分别读 0、1；本例的切分满足 −4 = −5 + 1。一般可加性见 compensated_profile。」。第 3 项吻合，第 4 项通过。内核对 `F := compensated .up (fun _ => 0)` 算得 `F 0 C=0`、`F (−1) C=1`、`F 5 BC=−4`、`F 5 B=−5`；分到 C 的来速是 B 的末速 −1。第 690 行 `compensated_profile` 的第一合取项是一般的 `CutAdditive`。
