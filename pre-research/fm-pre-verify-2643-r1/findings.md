### 1. 柱组的右端检查不受 `s > 0` 限制（第 4 项）

位置：`formal_math/Chan/Proofs/ProxyKernelMacd.lean:26`。原句：「窗内各柱须通过指定的平柱规则，且至少一柱严格同色；若 `s > 0`，时刻 `s` 的柱须不通过，时刻 `e+1` 的柱也须不通过。」

替换：「窗内各柱须通过指定的平柱规则，且至少一柱严格同色。若 `s > 0`，时刻 `s` 的柱须不通过。无论 `s` 是否为 0，时刻 `e+1` 的柱都须不通过。」

依据：第 33 行只给左端设例外，第 34 行独立检查右端。原句把两个边界放在同一条件之后，漏掉了从首柱开始仍须检查右端的情形。内核实算：三线首值播种，周期 `(1,3,3)`，价格 `[0,2,4,0]`，时刻 1、2 的倍柱均为 1。取红向、平柱切组、`s=0,e=1`，窗内已有严格红柱，右侧还能延长，故不是极大组。

### 2. 前态播种时，时刻 0 的边界倍柱也取决于周期（第 4 项）

位置：`formal_math/Chan/Proofs/ProxyKernelMacd.lean:58`。原句：「时刻 0 只用首价与三线播种值；从时刻 1 起，以首价和首步价差确定仿射基线。」

替换：「时刻 0 不读取后续价格：按各线的周期和播种方式求快、慢线初值，再以两者之差求信号线初值。从时刻 1 起，以首价和首步价差确定仿射基线。」

依据：第 66 至 68 行调用 `EmaParams.ofPeriod … |>.init`；`Chan/Proxy/Ema.lean:41至45` 的 `priorState pre` 返回 `(1-α)*pre + α*x0`。内核实算：价格恒为 3，三线播种固定为 `(.priorState 0, .atZero 0, .atZero 0)`，只把周期从 `(1,5,3)` 改为 `(3,5,3)`，时刻 0 的边界倍柱就从 6 变为 3。播种参数相同，初始化后的线值不同。

### 3. 三条延迟无界结论遗漏了价格域前提（第 5 项）

位置：PR 正文「读结论时要带上的限定」第 2 条。原句：「`KlineBasicsDelay.lean` 的三条「无界」陈述是对每个 `k` 否定 `DelayedCausal`，读数分别是指定合并项的值域、来源跨度与整列根数；零延迟那条的读数是原始 K 线所属合并项的下标。」

替换：「对任一初始方向和每个自然数 `k`，值域与整列根数在 `[Nontrivial P]` 下否定 `DelayedCausal … k`，来源跨度在 `[Nonempty P]` 下否定它。值域和跨度都按合并输出下标读取。零延迟成立的是按原始 K 线下标读取所属合并项的下标。」

依据：`formal_math/Chan/Proofs/KlineBasicsDelay.lean:181、229、250`。内核另证：取空价格域 `Fin 0` 时，不存在任何一根 K 线，三种读数对任意 `k` 均满足 `DelayedCausal`。省去前提会改变结论的真假。

### 4. 与冻结件的“两处差别”只适用于三个判例文件（第 5 项）

位置：PR 正文「本 PR 的文件与证明分支上的文件的差别」末段。原句：「与冻结件相比，除证明体与上述文档串外另有两处差别，都是证明工位按任务书改的导入行：`KlineBasicsDelayWitnesses.lean` 的第 3 行由 `public import Fm30DelayStmts` 改为 `public import Chan.Proofs.KlineBasicsDelay`，`KlineBasicsSettledWitnesses.lean` 的第 3 行由 `public import Chan.Proofs.Fm30SettledStmts` 改为 `public import Chan.Proofs.KlineBasicsSettled`。」

替换：「三个 `ChanTest` 文件与各自冻结判例相比，除上述文档串外，只有两处导入改动：`KlineBasicsDelayWitnesses.lean` 第 3 行从 `public import Fm30DelayStmts` 改为 `public import Chan.Proofs.KlineBasicsDelay`，`KlineBasicsSettledWitnesses.lean` 第 3 行从 `public import Chan.Proofs.Fm30SettledStmts` 改为 `public import Chan.Proofs.KlineBasicsSettled`。四个证明文件保留冻结的公开陈述与辅助定义，另有证明实现所需的私有声明、导入或节结构调整。」

依据：相对 `Fm40aSuppFrozen.lean`，`formal_math/Chan/Proofs/ProxyKernelMacd.lean:5至10` 新增六行模块导入，不属于任何证明体；四个证明文件合计新增 36 条私有定理和 4 个私有定义。两个 K 线证明文件也重新划分了公开节。对三个判例文件单独去除文档串后，逐行差分才恰好只剩上述两行。
