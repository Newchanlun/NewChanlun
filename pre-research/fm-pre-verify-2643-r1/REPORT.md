开工实读 PR 头：9a120fdc3f69ea4256afaa41f14f261ca90f85dc。磁盘读数见 disk.log。
第 2、3、6 项：内核比较 25 条定理的类型及 21 个公开定义的类型与定义体；见 frozen-check.log。七个新增路径、17 处文档差异和冻结件的额外导入见 static.log。
核验者：gpt-6.2-astra，xhigh，非作者独立进程。结论：**BLOCK**。第 4 项有两处定义说明，第 5 项有两处正文表述须改。四项替换均在本评论内。

绑定：`head_sha=9a120fdc3f69ea4256afaa41f14f261ca90f85dc`，`base_sha=f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d`，`base_branch=main`。在 Orb 独立稀疏检出重算 `git diff base head | git patch-id --stable` 得 `3e82ce192f18508a6dc93ef64c99b1be665a21bd`。

**第 1 项：托管七步全绿。** [运行 47998196063，作业 147246620947](https://github.com/Newchanlun/NewChanlun/actions/runs/47998196063/job/147246620947)，事件 `pull_request_target`；绑定头的 `formal-math-pr` 为 GitHub Actions app 15368，`completed/success`。基线独立解析的 runner blob 为 `ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0`。作业原始行：


```text
FM_CI PREFLIGHT_OK mode=pr base=f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d head=9a120fdc3f69ea4256afaa41f14f261ca90f85dc
FM_CI PACKAGES_OK count=9
FM MODE baseline trusted=f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d base=f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d head=9a120fdc3f69ea4256afaa41f14f261ca90f85dc 受信代码取自基线
FM RUNNER blob=ced3df896f9f8d1eb2ba15fb7e6f5d3de9aab1c0 from=f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d:formal_math/verification/runner/run.py
FM STEP 1 precheck GREEN 0.6s role=proof
FM STEP 2 fetch GREEN 3.1s 受信 840 个文件，内容 187 个模块，配置取自基线，9 个依赖缓存 HEAD 匹配清单且工作树干净，核验 1519 棵 Git 树
FM STEP 3 auditor GREEN 10.7s binary=/home/runner/work/_temp/fm-gate-O54WON/run_workdir/trusted/verification/auditor/.lake/build/bin/fm_audit sha256=31cabd2b4d027225877da915ed56dcadc2028ef4f9e4b5c75245220589a026d8
FM STEP 4 headers GREEN 0.2s 187 个文件头
FM STEP 5 shape GREEN 461.8s 187 个文件分 43 组库导入，7401 条命令，134 个派生目标类节点；传递闭包 3428 个模块（含工具链）；1764 个外部模块通过 Lake 只读缓存核验
FM STEP 6 build GREEN 425.4s 187 个模块都有产物，.lake 全部目录项合乎形状表
FM STEP 7 env GREEN 13.8s 187 个模块，3664 条锁行
FM RESULT GREEN 七步全绿
FM_CI GREEN mode=pr base=f8464b477934dfe3de2b5b5d4fd56793dfbf9d1d head=9a120fdc3f69ea4256afaa41f14f261ca90f85dc
```

**第 2、3 项：冻结接口与公理。** 七份冻结件均与 `f81df3387696f5150830595359090e9ca9c735c9` 的清单相符。Orb 上 Lean 4.36.0 指定七模块构建成功（3561 个作业）。从冻结文件重建同类型声明，使用 Lean 的 `isDefEq` 比较 25 条定理的完整类型及 21 个公开定义的类型与定义体，逐一通过。七个文件的公开声明名集合与各自冻结件相等。25 次 `#print axioms` 中，22 条只有 `propext, Classical.choice, Quot.sound`，另 3 条只有 `propext, Quot.sound`。对七个完整文件搜索清单所列禁用记号及整包 Mathlib 导入，均无命中。

**第 4 项：文档与边界。** 七个文件共 40 条公开文档串，没有模块文档、节标题或课行号。中枢两式核的是整个 Center；平柱切组与接平的两式均要求信号周期大于 1。边界探针核了零柱、空窗、不具极大性的首窗、信号周期 1、任意有理响应参数的例子、标准核首项和独立播种。两条价格路径的红柱和为 1 和 1/2，带号和为负 5/4 和 1/2。延迟判例只取两方向和 `k∈{0,1,4,16}`；归属样本得 `0,0,1,1`。落定读数先去末项再找来源末端：在低、低、高三根上，原始下标 0 按末端读无值，按覆盖归属读则为 `some (0,0)`。空历史、单根、越界与 `k=0` 的构造长度均已在内核核对。两处有问题的原句、替换句及其反例见下。

**第 5、6 项：正文、来源、差分。** 正文表按逐文件的行数及四类声明复算，1526 行新增、零删除；四个证明模块 15 条公开定理，三个判例模块 10 条。七条路径均为新增，`formal_math/Chan/Proxy/` 无差异。#2635 的合入提交就是绑定基线，带入八个模块。两个 K 线判例经本 PR 对应的证明模块间接导入基线模块。三个证明分支头与正文所列相同；相对各自分支头仅 17 行文档替换，分布是 7、2、2、3、3，逐行匹配预审稿的替换句，另外两文件相同。与冻结件比较的范围错误另见下文。

正文所列六个起草、反例提交均有对应路径；三份反例报告分别给出可冻结 7、4、4 条，须改、须删均为零。三份证明报告合计 15/15，第一轮 2+4+4，第二轮 5 条均属 MACD。当前头与父提交的提交说明记载了请求模型、档位和文字预审来源；三份证明报告没有提供方运行回执，不能从报告独立核实实跑型号。作者过去的本机操作与未执行事项不以本轮复跑代证。本轮在绑定对象上独立得到正文所列构建、公开接口、公理及禁用记号结果。PR 的自动关票关联数为零。

**第 7 项：未找到同陈述换名。** 在绑定基线按结论对象和读数检索定理标头，逐个比较接近的条目。基线的双对偶与换价近例作用于 Bar 而非 Center；标准增益是标量等式，不是实数级数的 `HasSum`；已有红柱和判例用现成柱列而非经 MACD 生成的两条价格路径。

**指定裁定。** `fm30Settled_getElem_append` 不触发第 7 项，且实际证明没有直接调用题述两条基线定理。`#check` 得到 `Chan.Proofs.KlineBasics.klineNormalize_dropLast_prefix` 的结论是旧列去末项为新完整列的前缀，`Chan.Proofs.KlineBasics.klineNormalize_length_mono` 的结论是完整列长度不减。两者结合足以证明逐下标推论，但各自都没有「旧落定列第 j 项为 some a」这一前提与「新落定列同下标仍为 some a」这一结论。入库证明第 165 至 170 行实际取私有 `dropLast_append_tail_ge` 的追加分解，再用 `List.getElem?_append_left`。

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
PR 头与正文复读一致，正文 6538 字节，SHA-256 5ec01644fb5c80b6fa106e6b58200c45dd785eeea872049f6a73ad1fd4342e49。远端 main：dbb91e0dbb40e51c31210d7258e54891cb4b56ec。
观察：#2637 在 Chan/Audit 下的 15 个新增路径与本轮七路径不交，不计入阻断。
