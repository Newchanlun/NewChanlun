# #2476 第二步非作者独审

首次清点时本目录不存在。前两次中断没有可沿用的结论、脚本、日志或编译物。被审源码与报告位于同级目录 `fm-pre-2476-step2/`；下文的 `Defs`、`Laws`、`Relations`、`Witnesses`、`CrossCheck` 指其中 `formal_math/ChanExplore/CleanSplit2476/` 的对应 Lean 文件。读数均以段数计，切点为右开边界。

| 项目 | 结果 | 要点 |
|:---|:---|:---|
| R1 | 支持 | 空构建目录清编 26 模块；703 个定理无额外公理，56 份主干副本字节相同。 |
| R2 | 支持但须加限定 | 规范切块符合意图；任意历史上的接口不等价。 |
| R3 | 支持 | 八项均是主干谓词；存在性有实块见证，唯一性不是靠假前件。 |
| R4 | 支持 | 同段列的展开与合并精确；整塔判据只查现行塔已完成行的实际块首。 |
| R5 | 支持但须加限定 | 一致域须含 nineAt；只查洁净塔各层及塔顶。存在见证已足以确定切点。 |
| R6 | 支持 | ascend 定理落在真实返回的 up.items；有上层核不等于有上层切点行。 |
| R7 | 支持 | 任意线性序的共端交替底层至 12 段均无第二行；13 段可分歧。 |
| R8 | 支持但须加限定 | 四项短序列读数复现，另种子复现深度变化；核内对拍只覆盖所列样本。 |
| R9 | 支持但须加限定 | 033 支持更大中枢的显式读法，099 要求先保中枢；均未指定失败子窗的处置。092 数 Zn。 |
| R10 | 支持但须加限定 | 仅在额外条件下三分形状相同；严格子核会排除 4,372,748 个闭区间洁净升级块。 |
| R11 | 支持但须加限定 | 默认是显式传入的规则，不是全包开关；旧锁是否改值取决于是在原位改定义还是新增规则。 |
| R12 | 支持但须加限定 | 五句均不能无条件引用；S4 的“最小”与无前件接口全等不支持。 |

## R1 重编与卫生

**支持。**

作者基线是 405fb24662acd41e689149b9f3dd318ab6b2e6e9；开工时 origin/main 与远端均为 af10c43ff3c2b0e702e60730c44a5aae4d9f256c，结项核至 10a716ed31bc2134305d66f6c89575d5a1a89ca7。两者间 formal_math、原课及中枢文字正本无文件变化（`logs/远端.txt`、`logs/远端末次.txt`、`logs/末次差异.log`）。从空 build/private-lib 出发运行自己的副本 `python3 rebuild.py ChanExplore.CleanSplit2476.AuditAllAxioms`，26 个本包模块全部重编，含六个被审模块。Lean v4.36.0，以 autoImplicit=false、relaxedAutoImplicit=false、warningAsError=true 编译，Mathlib 及包依赖只从指定缓存读预编译文件。见本目录 `lean.sh`、`rebuild.py`、`logs/清编.log`。

独立 `scripts/核内.lean` 按**所属模块**遍历六模块导入后的完整环境，不按定理名称过滤，也不给私有、自动生成或不安全常量开白名单。共检查 1,004 个常量、其中 703 个定理，逐一定理的传递公理并集仅 propext、Quot.sound、Classical.choice，无本地 axiom。三个状态类型的 ctorIdx._impl 是编译器生成且标为 unsafe 的常量，不是作者写的 unsafe 证明；作者扫描器会按后缀跳过不安全性检查，本审逐名列出且同查公理（`logs/核内.log`）。

`scripts/词法.py` 去嵌套注释后查六源文件，未见 sorry、admit、native_decide、axiom、unsafe、implemented_by、partial、opaque、extern 或绕内核的求值替证；CrossCheck 的选项只提资源界，AuditAllAxioms 的 run_elab 仅遍历、打印、出错，不造定理。代码命中全表在 `logs/卫生.log`。

`scripts/核输入.py` 直接用 git show 对**被审目录中实际存在**的固定提交文件逐字节比较：56/56 相同；56 不是该提交整个 formal_math 树的文件总数（955）。基线至本审主干，Chan/Defs 无改动，唯一新增源码是 Chan/Proofs/ScanLoopTight.lean，另改 formalization.yaml、HISTORY.md；不改变本步所用谓词、规则或已编定理。清单见 `logs/字节.log`。

## R2 定义与行为

**支持但须加限定。**

Defs:30 至 138 的判定是现行 `nineAt` 加三处闭区间成核。首核以前的前导并入首块；三块各得最高分 2 并确认。非洁净时在 fresh 分支逐项走现行的封顶、途径二、脱核逻辑。Laws:1410 的原式如下：

```lean
theorem cleanSplit_eq_carry_of_not_cleanNine (k : Nat) (xs : List (Seg P)) (past : List Nat)
    (i j : Nat)
    (hst : evalCleanSplitState xs past i = .fresh)
    (hnot : isCleanNineUpgradeAt xs i = false) :
    cleanSplitRule.rank k xs past i j = (carryNineRule CarryNineParams.default).rank k xs past i j ∧
    cleanSplitRule.confirmed k xs past i j = (carryNineRule CarryNineParams.default).confirmed k xs past i j
```

`past` 是任意参数；**两项前件同时成立**才在每个候选尾 j 上 rank、confirmed 逐点相等。fresh 不等于“历史规范”：空历史是 fresh，某些虚构历史也能是 fresh。反过来，即使历史规范，三分内部也不是 fresh。作者摘要第一项省略此前件，若把意图读作整个 BlockRule 接口完全相等，就没有实现；读作同一层上从块首开始的规范分解则实现。

| §2.2 选择 | 新行为与作用域 |
|:---|:---|
| 1 前导归首块 | 是对洁净三分边界的补充约定。仍以原九段检验核，首块可长于三；不改变 fresh 非洁净块。 |
| 2 首核显式、闭区间 | 首核已由九段窗口蕴含，重复检验不增行为；与主干相同，和旧教义的差别见 R10。 |
| 3 非洁净升级仍得 2 | 是复用而非新增。以首核为起点，三凸包交成立但子核缺失时保留原 rank 与确认；九段封顶而未升级另按普通块处理。 |
| 4 九段后重启 | 与默认档相同，三块完毕后回到同一边界，不是每三段自动续切。 |
| 5 未脱核禁止步进 | **新增接口行为**。只检查是否已脱核，并不逐项认证给定历史都是规范切点。未脱核时强制 invalid，虚构历史可因此失去现行仍有的评分；规范走法不会多丢一块。 |
| 6 所有层共用同一判定 | 两规则都忽略 k，不新增分层政策。三分会改变下一层的输入，不能据此说上层切点不变。 |

独立内核反例在 `scripts/接口反例.lean`，三个 example 全部归约通过（`logs/接口反例.log`）。七段依次为三次 [0,10]、三次 [0,1]、一次 [9,10]。历史 [0]、i=3、j=6，首核 0 的 extRun=7，恰等于总长，第 5 门单独挡下 0→3；现行仍给 some 0，候选 none。在非洁净九段 `wC2NonClean9`，重复起点历史 [0]、i=0、j=9，现行确认而候选不确认。在规范的交替 0、1 九段上，i=3、past=[0] 时局部不再有九段，但它是前一个洁净三分的中块：候选在 j=6 给 some 2，现行给 none。

规范走法的错位可以排除，不靠枚举。初态 fresh；Relations:479 的行走对应及 :659 的行唯一性覆盖任意同层段列。洁净时从 i 到 s+3 唯一，更新只可能是 mid(s+6,s+9)，下一步唯一 s+6，再是 last(s+9)，唯一走至 s+9 才重置；非洁净九段唯一至封顶，未满九段有现行合法步则 :360 的脱核界保证第 5 门通过。归纳后每个中、末状态恰在实际三分位置。Laws:208,270 的 Valid 另核余长和成核，但单靠 Valid 不能证明这些块来自哪个首核。

## R3 八项结构性质

**支持。**

下列是从 Laws 的已清编源码抽出的定理头，省略证明；共同环境为 `universe u`、相应处 `{P : Type u} [LinearOrder P]`。前七项和总合取在谓词内部量化价格载体；不要求共端、具体价域或可达历史，序嵌入两端均在 u。第八项任意线性序上任意底层 AltSeq、任意 dir，历史版也允许任意 extractBase。

```lean
theorem cleanSplit_det : DeterministicRule cleanSplitRule.{u}
theorem cleanSplit_minThree : MinThree cleanSplitRule.{u}
theorem cleanSplit_contracts : LawContracts cleanSplitRule.{u}
theorem cleanSplit_seeded : LawSeeded cleanSplitRule.{u}
theorem cleanSplit_orderInvariant : LawOrderInvariant cleanSplitRule.{u}
theorem cleanSplit_mirrorInvariant : LawMirrorInvariant cleanSplitRule.{u}
theorem cleanSplit_stable : LawStable cleanSplitRule.{u}
theorem cleanSplit_localCanonical_unique (dir : CoarseDirPolicy) (base : AltSeq P) :
    LocalCanonicalUnique cleanSplitRule.{u} dir base
theorem cleanSplit_localCanonical_exists_eq (dir : CoarseDirPolicy) (base : AltSeq P) :
    ∃ a : LocalCanonicalDecomp cleanSplitRule.{u} dir base,
      ∀ b : LocalCanonicalDecomp cleanSplitRule.{u} dir base, a = b
theorem cleanSplit_canonicalUniqueSpec (dir : CoarseDirPolicy)
    (extractBase : History P → AltSeq P) :
    CanonicalUniqueSpec cleanSplitRule.{u} dir extractBase
theorem cleanSplit_interfaceLaws : InterfaceLaws cleanSplitRule.{u}
```

没有另造同名弱谓词。Rule:164 是存在合法尾时**唯一**占优，而不是每个起点都有尾；Rule:104 是在任意一般段列及历史上检验五律的主干合取。CanonicalTowerBase:434,466 是合法块长度下界、固定底层的存在与切点唯一。InterfaceLaws:32 至 63 分别管合法边界、块内真有成核三段、序嵌入、价格方向镜像、确认后在前缀延拓中保分数、占优、确认。Liveness:52 的 CanonicalUniqueSpec **自带** InterfaceLaws 前件，不是新增假设；本候选单独证明该前件，而且 Laws:1285 直接证明不带此前件的存在唯一。Witnesses:183 具体非空塔和 R2 中 rank=some 2、confirmed=true 的块表明规则并非处处无块而取巧。主干从固定版到本审当前版，这些文件均未变。

## R4 与现行的关系

**支持。**

原式如下。单层 hCarry、hClean 是在**同一个 xs** 上实际规范的块行，不是把任意两塔的高层输入当作同一序列。底层两塔确有同一个 base，故可以展开、合回（也覆盖没有首行）。整塔充要条件中的 levels 来自 tCarry.stages?，不依赖 tClean 的层、塔顶或假想块首；dropLast 排除只有停机意义的末切点。核好当前塔后，有限列表逐层逐点计算 Bool 即可判定，可写成两层 List.all，无须先建候选塔。长度界针对 AltSeq 而不只 Zigzag。报告 §4.1 的四处转述成立。

```lean
theorem cleanSplit_stage_expand_collapse (k : Nat) (xs : List (Seg P)) {lcCarry lcClean : List Nat}
    (hCarry : DeterministicBlocks (carryNineRule CarryNineParams.default) k xs lcCarry = true)
    (hClean : DeterministicBlocks cleanSplitRule k xs lcClean = true) :
    lcClean = expandCleanNineSplits xs lcCarry ∧
    collapseCleanNineSplits xs lcClean = lcCarry
theorem cleanSplit_l0_collapse_carry (dir : CoarseDirPolicy) (base : AltSeq P)
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir base)
    (tClean : LocalCanonicalDecomp cleanSplitRule dir base) :
    tClean.val.cuts[0]? = tCarry.val.cuts[0]?.map (expandCleanNineSplits base.items) ∧
    tCarry.val.cuts[0]? = tClean.val.cuts[0]?.map (collapseCleanNineSplits base.items)
theorem cleanSplit_eq_carry_tower_iff (dir : CoarseDirPolicy) (base : AltSeq P)
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir base)
    (tClean : LocalCanonicalDecomp cleanSplitRule dir base)
    {levels : List (Stage P × List Nat)} {top : Stage P}
    (hstages : tCarry.val.stages? = some (levels, top)) :
    tClean.val.cuts = tCarry.val.cuts ↔
      ∀ entry ∈ levels, ∀ i ∈ entry.2.dropLast, isCleanNineUpgradeAt entry.1.items i = false
theorem cleanSplit_eq_carry_of_len_le_8 {P : Type u} [LinearOrder P]
    (dir : CoarseDirPolicy) (base : AltSeq P)
    (hlen : base.items.length ≤ 8)
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir base)
    (tClean : LocalCanonicalDecomp cleanSplitRule dir base) :
    tClean.val.cuts = tCarry.val.cuts
```

独立整数区间计数器逐层选块、粗化并回映底层边界，读见证顶点而不读期望答案。9 段 0/1 交替，现行 [[0,9]]，洁净 [[0,3,6,9]]；41 段两者首行都是 [0,4,7,10,13,21,25,28,36,39]，次行为 [0,39] 对 [0,10,25,39]。见 `scripts/独立计数.cpp.txt`、`logs/见证输入.txt`、`logs/见证复算.log`。

## R5 三条候选的关系

**支持但须加限定。**

`scripts/核输入.py` 按声明起止对比第一步 NEW4/ChanExplore/{Nine,Regroup,DropNine}.lean 与本步 Defs。两条规则体及 19 个随用辅助声明（含两种状态类型，合计 21 项）逐字节相同，diff 为空（`logs/规则字节差.log`）。整文件不相同，导入、注释、命名空间及证明不同。

Relations:992 的 CleanNineStage 对**任意** s，要求 window?(s,s+9) 成功就有 cleanNineAt=true，包括九段升级的三凸包交与三子核。用作一致性的充分条件合理，比只查访问点强；不是等价刻画。在共端交替底层，中核、nineAt 自动，只有末核待查；一般层三核齐全不推出 nineAt，见 R6。

```lean
theorem cleanSplit_regroup_drop_stage_eq_of_cleanNine (k : Nat) (xs : List (Seg P))
    (hclean : CleanNineStage xs) {lcClean lcRegroup lcDrop : List Nat}
    (h1 : DeterministicBlocks cleanSplitRule k xs lcClean = true)
    (h2 : DeterministicBlocks regroupRule k xs lcRegroup = true)
    (h3 : DeterministicBlocks dropRule k xs lcDrop = true) :
    lcClean = lcRegroup ∧ lcClean = lcDrop
theorem cleanSplit_regroup_drop_l0_eq_of_cleanNine (dir : CoarseDirPolicy) (base : AltSeq P)
    (hclean : CleanNineStage base.items)
    (tClean : LocalCanonicalDecomp cleanSplitRule dir base)
    (tRegroup : LocalCanonicalDecomp regroupRule dir base)
    (tDrop : LocalCanonicalDecomp dropRule dir base) :
    tClean.val.cuts[0]? = tRegroup.val.cuts[0]? ∧
    tClean.val.cuts[0]? = tDrop.val.cuts[0]?
theorem cleanSplit_regroup_drop_tower_eq_of_cleanNine (dir : CoarseDirPolicy) (base : AltSeq P)
    (tClean : LocalCanonicalDecomp cleanSplitRule dir base)
    (tRegroup : LocalCanonicalDecomp regroupRule dir base)
    (tDrop : LocalCanonicalDecomp dropRule dir base)
    {levels : List (Stage P × List Nat)} {top : Stage P}
    (hstages : tClean.val.stages? = some (levels, top))
    (hclean_lv : ∀ entry ∈ levels, CleanNineStage entry.1.items)
    (hclean_top : CleanNineStage top.items) :
    tClean.val.cuts = tRegroup.val.cuts ∧ tClean.val.cuts = tDrop.val.cuts
```

单层要求相同 xs 及三条规范块行；第 0 层只要求底层满足条件；整塔的 hclean_lv、hclean_top **只对洁净塔**，但同时包括已完成各层和终止层，不是只查底层，也不必给另外两座塔另供证明。

独立结果如下（见证原整数在 `logs/见证输入.txt`，四规则逐层复算在 `logs/见证复算.log`）。前三行是整塔且均无第二行；末两行是一般段列的局部切点，从 0 起步，没块写 [0]，不是实证它们能从某底层升来。

| 输入及三子核 | 现行与洁净 | 重组 | 跳窗 |
|:---|:---|:---|:---|
| 9 段，真真否 | [0,9] | 无塔行 | [0,3,6] |
| 同前缀 11 段，真真否 | [0,9] | [0,3,6,11] | [0,3,6] |
| 13 段，真真否 | [0,9,12] | [0,3,6,11] | [0,3,6,12] |
| 一般 9 段，真否真 | [0,9] | [0] | [0,3,9] |
| 一般 9 段，真否否 | [0,9] | [0] | [0,3] |

“丢弃”意为不单独产该窗，不是把覆盖的段从价格历史删除，13 段例的 [6,12) 吸收了被跳过的尾窗。第一步定理 `regroup_topZeroUnique`、`drop_topZeroUnique` 的类型引用旧命名空间的规则和 TopZeroDecomp，不能把它们当成本步已导入、已针对新常量证明的定理。然而具体见证并无唯一性缺口：Witnesses:208,237,264 直接给出两者的 LocalCanonicalDecomp 存在，主干 CanonicalTowerBase:429 的 `sameCuts_of_localCanonicalDecomp` 对**任意规则**的两座已有规范塔给出同切点，不需规则级存在定理。二者合用已确定这些底层见证的全部规范塔。两个一般段列例只声称局部求值。

## R6 上层成核与自动性

**支持。**

```lean
theorem cleanNine_coarsen_upper_seeds (xs : List (Seg P)) {i s : Nat} (his : i ≤ s)
    (hclean : cleanNineAt xs s = true) (dir : CoarseDirPolicy) :
    ∃ g1 g2 g3 : Seg P,
      BlockRule.coarsen xs i (s + 3) dir = some g1 ∧
      BlockRule.coarsen xs (s + 3) (s + 6) dir = some g2 ∧
      BlockRule.coarsen xs (s + 6) (s + 9) dir = some g3 ∧
      Center.CanSeedCenter [g1, g2, g3] 0 = true ∧
      (Center.window? [g1, g2, g3] 0 3).isSome = true
theorem cleanNine_ascend_upper_seeds (st : Stage P) (dir : CoarseDirPolicy)
    {row lc : List Nat} {up : Stage P} {m i s : Nat}
    (hasc : st.ascend dir row = some (lc, up))
    (hm3 : m + 3 < lc.length)
    (hi : lc[m]'(by omega) = i)
    (h1 : lc[m + 1]'(by omega) = s + 3)
    (h2 : lc[m + 2]'(by omega) = s + 6)
    (h3 : lc[m + 3]'hm3 = s + 9)
    (his : i ≤ s)
    (hclean : cleanNineAt st.items s = true) :
    Center.CanSeedCenter up.items m = true ∧
    (Center.window? up.items m (m + 3)).isSome = true
theorem zigzag_window9_imp_nineAt (z : Zigzag P) {s : Nat}
    (hw9 : (Center.window? z.val.items s (s + 9)).isSome = true) :
    nineAt z.val.items s = true
theorem zigzag_window9_imp_mid_seed (z : Zigzag P) {s : Nat}
    (hw9 : (Center.window? z.val.items s (s + 9)).isSome = true) :
    Center.CanSeedCenter z.val.items (s + 3) = true
```

前一定理在给定的一般段列上构造三个粗化段并核验三段列表；后一定理有实际 `st.ascend dir row = some (lc,up)` 及连续四切点位置，结论直接写 **up.items 的 m 处**，可实例化到规范塔的那次升层。它本身不从一个任意干净窗口推出窗口一定在规范塔被访问，也没有断言上一层已产生切点。后两个定理需要交替且共端的 Zigzag 和同一首核九段延伸。

不共端反例均以整数区间独算。共同首组三次 [0,10]。若中组三次 [0,1]、末组三次 [9,10]，九段都触首核，三组成核却三凸包无公共点，nineAt=false；洁净与现行只在 9 封顶，重组无块，跳窗仍三分。若中组为 [0,1],[2,3],[4,5]、末组三次 [4,6]，三组凸包有公共区间 [4,5]，nineAt=true，但中组三个区间无公共点。两例都交替，坏的是共端。输入和判定见 `logs/见证输入.txt`、`logs/见证复算.log` 最后三行，不把它们称为从某条 Zigzag 已到达的上层。

## R7 第一级及以上

**支持。**

```lean
theorem zigzag_len_le_12_no_l1_cuts (z : Zigzag P) (hlen : z.val.items.length ≤ 12)
    (dir : CoarseDirPolicy)
    (tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir z.val)
    (tClean : LocalCanonicalDecomp cleanSplitRule dir z.val) :
    tCarry.val.cuts[1]? = none ∧ tClean.val.cuts[1]? = none
```

Relations:2661 继承 P : Type u 与 LinearOrder P，对每种方向策略、两规则的任意相应规范塔均成立。不是任意不共端段列；结论是 cuts[1]?=none，不排除顶层可成核。Witnesses 的自然数价格实例配合此下界，给出跨所有价域的最短存在例 13，不表示每个线性序都容许一个这样的见证。

`scripts/独立计数.cpp.txt` 读取 `logs/见证输入.txt` 的价格，未调用 Lean 求值器；以下顺序是现行、洁净。详细两座塔每一行见 `logs/见证复算.log`。

| 段数 | 复算结果 |
|:---|:---|
| 13 | 首行 [0,9,12] 对 [0,3,6,9,12]；现行无次行，洁净次行 [0,9]。 |
| 23 | 首行 [0,9,12,15,18,22] 对 [0,3,6,9,12,15,18,22]；现行次行 [0,18]，洁净无次行。 |
| 25 | 次行 [0,19] 对 [0,9]，两切点集互不包含。 |
| 41 | 首行相同，次行 [0,39] 对 [0,10,25,39]，首个分歧不在底层。 |

后面三个是存在例，没有最短性证明。

## R8 读数

**支持但须加限定。**

从 Lean 区间定义独立写 `scripts/独立计数.cpp.txt`，固定核取三段交，后续逐段检验触核；按规则找最早占优尾，粗化取整块凸包和首段方向，回映原坐标。全量遍历六个起点及两个方向，每一段取严格高于或低于前价的全部整数，不合并镜像或抽样。对四条规则分别实际构塔。编译命令：`clang++ -std=c++17 -O3 -x c++ scripts/独立计数.cpp.txt -o build/count`；运行 `build/count 短`、`build/count 随机`。换种子 31997041，价位 0 至 15、60 段、25,000 条：起价均匀，首方向随机（价域端点取可行方向），之后在给定交替方向的可选价中均匀取下一点。这不是在全部折线上等概率抽样。

| 全量段数 | 全部输入 N | D1 触发输入；被分/全部升级块 | D2 上层有核，现行/洁净（各除以 N） | D3 含首层偶块，两规则同数（除以 N） | D4 洁净异于重组、异于跳窗（各除以 N） |
|:---|---:|:---|:---|---:|:---|
| 9 | 717,342 | 485,814；485,814/497,822 | 0 / 485,814 | 80,324 | 12,008；12,008 |
| 10 | 2,520,286 | 1,885,814；1,885,814/1,907,870 | 1,584 / 1,887,398 | 350,730 | 22,056；22,056 |
| 11 | 8,854,588 | 6,572,398；6,572,398/6,669,238 | 3,352 / 6,575,750 | 1,102,344 | 96,840；96,840 |
| 12 | 31,109,184 | 23,597,150；23,597,150/23,917,326 | 31,934 / 23,629,084 | 4,120,992 | 320,176；320,176 |

四档短序列的 D1 至 D4 与作者原始日志中对应分子分母相同（`logs/计数比对.log`），两规则塔深至少二均为零。全套分母表见 [统计分母](logs/统计分母.md)：分别列出三分/保留、塔深分布、全体及有相邻对条件下的交替率、输入含偶与块级偶数率、整塔差异；生成式在 `scripts/统计表.py`，原始整数在 `logs/全量.log` 与 `logs/随机.log`。

新随机批次全层触发 23,822/25,000（95.288%），首层分 59,226/61,543 个升级块（96.235%）。上层有核两者都是 25,000/25,000；真正有第二行的分别是 1,762/25,000（7.048%）与 22,672/25,000（90.688%）。含首层偶块两者都是 22,889/25,000（91.556%），上层交替分别为 3,138/25,000（12.552%）、3,033/25,000（12.132%）。整塔异于重组 2,385/25,000（9.540%），异于跳窗 2,389/25,000（9.556%）。与作者主随机批次同量级。

作者种子 2026120504 的原始深度直方图给现行 7,407/100,000（7.407%）、洁净 (90,778+3)/100,000（90.781%）。这是按**各自的规则继续在其自己的粗化段列上结块**，不是固定第一级仍跑现行，也不是把有三段重叠算成多一行。长度、价域、抽样法和粗化的 firstSegment 都是条件；23 段的反向见证与短序列全量足以排除普遍单调增长。

```lean
theorem expandCleanNineSplits_even_block_count_eq (xs : List (Seg P)) :
    ∀ l : List Nat,
      ((expandCleanNineSplits xs l).zip (expandCleanNineSplits xs l).tail).countP
        (fun p => decide ((p.2 - p.1) % 2 = 0)) =
      (l.zip l.tail).countP (fun p => decide ((p.2 - p.1) % 2 = 0))
```

此式对任意局部行 l 计算相邻切点的自然数差，保的是偶数长块**个数**。结合 R4 的首行展开（无首行两者同为空），逐输入取“个数大于零”即可对任意同批底层输入推出**首行**含偶块占比精确不变。不保证整塔任一层含偶块的比率、非末偶块率或偶块占所有块的比例。

CrossCheck:39 起检查给定切点是否形成合法、局部规范的真塔，含 60 条定向分层抽样（抽样程序种子 2026120542，长度 9 至 26，价域 0 至 5 或 0 至 10，不是主随机 60 段输入）的四规则 240 组（七个选入档配额 12、12、12、10、6、4、4），另有 BTC 的 14 条连续子链共 56 组及完整 126 段的四组。短样本核了切点、深度、上层有核/交替和底层含偶标志；完整 BTC 的定理头直接给切点或相应规范塔的存在，不是每种诊断计数都有单独定理。导出行的三分次数、保留次数两列未传入 checkTowerMatch。不能把 300 组说成全部批次、全部计数器分支或真实分布的全域等价证明。

## R9 原文

**支持但须加限定。**

**四步核引。** 以下逐字来自 `docs/chanlun/text/blog/` 的对应正本。033:16 在正文界 :52 前，行首「例如，」；092:22 在界 :44 前，行首「当然，」。两处均非行首注，亦无行内注。将两行与报告引文逐字比较均相同。`scripts/课文.py`、`logs/课文引证.txt` 保存位置、正文界与逐字原行。

> 033:16：例如，5分钟级别的中枢不断延伸，出现9段以上的1分钟次级别走势。站在30分钟级别的中枢角度，3个5分钟级别的走势重合就形成了，而9段以上的1分钟次级别走势，每3段构成一个5分钟的中枢，这样也就可以解释成这是一个30分钟的中枢。这种情况，只要对中枢延伸的数量进行限制，就可以消除多义性，一般来说，中枢的延伸不能超过5段，也就是一旦出现6段的延伸，加上形成中枢本身那三段，就构成更大级别的中枢了。
>
> 092:22：当然，只要有波动，就可以用类似中枢、走势类型之类的手段去分析，不过Zn的数量不会过于庞大，不会超过9个数据，超过了，次级别就要升级了，所以这样的分析意义不大。

092:18 定义 Zn 是每一个次级震荡区间的一半位置，:20 讨论监视震荡的指标。此处“超过9个数据”不是“九个底层段一到就按 3+3+3 重启”；把 092 与 033 说成同一计数和同一边界不支持。没有找到第 12、15 段必须绑定同一旧核续切的正文指令；afterNine 是候选继承的规则。

**§6.2 六格逐格结论。**

| 033:16 分句 | 洁净九段 | 某子核失败的九段 |
|:---|:---|:---|
| ① 不断延伸、出现九段以上 | 支持，九段同核窗口刻画这里用来对照的场景。 | 支持，同一首核延伸不等于任意一个子组三段亦有交。 |
| ② 每三段一枢，三个走势重合，可以解释为更大中枢 | 支持但须加限定：在九段与三个完成走势的形式对应下，三分使该构造显式可见；原文没有定义“块凸包就是完成走势”。 | 前提不适用，支持“没有给出失败处置”；不支持再说回退与该句直接相矛盾。 |
| ③ 限数量以消多义，六段延伸加三段本体成更大中枢 | 支持这种实现与选定读法一致。到九确认依赖在线定理，真实上层成核依赖 ascend 定理；仅靠 CarryBounded 的块内长度界推不出两件事。 | 仅支持数量封顶及单块不能单独显式成上层三段核的事实。后半句是否适用于未满足示例构造的子窗，正文未判，不能裁成违反。 |

**(a) 上一层应当看见什么？** 033:16：「站在30分钟级别的中枢角度，3个5分钟级别的走势重合就形成了」；017:38：「被至少三个连续次级别走势类型所重叠的部分，称为缠中说禅走势中枢。」直接说的是构造及其重合部分。在三组均成核且对应三个次级走势、可重合的读法下，把本次升级本身记成上层三个重合单位是合理而具体的表示；现行只出一个，不能单靠这九段显式见到该构造。原文没有要求某个数组一定写三个元素，也未禁止跨邻块或另存标记。差的是这个表示目标，不是“任何单块实现都违反教义”的定理。

**(b) 多义是否给现行另一张合格证？** 033:16：「这样也就可以解释成这是一个30分钟的中枢。这种情况，只要对中枢延伸的数量进行限制，就可以消除多义性」。直接承认同一走势的延伸视角和更大级别解释，并给出消歧的数量约定；不是说在采用此约定后可随意忽略较大中枢。现行本身也在九段封顶，并非继续无限延伸。把它看作压缩记账可以成立，认定其单块已完整实现另一个经原文批准的上层中枢表示，则没有文字依据。

**(c) 某个子窗不成核如何办？** 099:26：「划分中，必须首先保证5分钟中枢的成立。」018:24：「具体的计算以前三个连续次级别的重叠为准」；033:16 描写的是「每3段构成一个5分钟的中枢」。直接约束是不能把无重叠直接叫该三段自己的中枢；099 给划分优先级，不能用结合律把已确立的枢抹掉。没有找到正文把“九段均触原核、其中一组三段无交”单独提出，并规定应保持一块、等待重组还是不产失败窗。056:54 有貌似多枢却因走势划分不对而不成枢的例，038:22 有同级别分解方式的六段例，都不是这里的三选一。不能把“无专门处置”放大为“正文没有任何相关约束”。

为此在 001 至 108 正本逐课截取正文，在中文与阿拉伯数字、计数单位、每三段、子窗、成枢或重叠失败及组合表述上检索，回读相关命中及指定反向材料（`logs/正文界.txt`、`logs/108课命中.txt`、`logs/课文引证.txt`）。100 课有箭头界，另 8 课没有；004、005、006、046、085 依正文后的回复、分隔、另篇解盘切开，001 至 003 查至文件末。这里的阴性结论是未检出直接处置语句，非对一切异词表达的形式证明。

**(d) 有没有反向证据？** 020:36：「一定不可能形成更大级别的走势中枢。」其主语是仍属延伸或前后波动互不重叠形成趋势的情形；036:30：「如果有组合使得不出现扩展，当然就采取该种组合更有意义。」前者是给“只要延伸就必升级”设限，后者是当下组合的取舍偏好，不是禁止 033 在九段处换一个级别读。两行各含行内提示，上引均未取注。017:38 及 018:24 要求至少三个连续、已完成的次级别走势重叠；018:24 的行内「娇」注不计。020:44：「更大级别缠中说禅走势中枢产生，当且仅当围绕连续两个同级别缠中说禅走势中枢产生的波动区间产生重叠。」020:58：「后ZG<前ZD且后GG>=前DD，或后ZD>前ZG且后DD=<前GG，则等价于形成高级别的走势中枢。」这对“两枢”的层次身份、核心和外缘另有要求；不是对三个任意三段区间的一条恒等式。不能据此把固定窗口算法冒充唯一合法分解，也没有找到对洁净九段的三分表示作直接禁止的正文。057:42 的三组实例本句自己称为“扩展”，与 :32 的离开、反抽合读，不能改作同核九段的实盘反例。

**对上一轮的影响。** 保留“现行有表示缺口，不支持据行情判例淘汰现行”。本步新的是对候选真实升层所得三段成核的证明、适用条件和分布；没有新增一条带足够段值、区分候选且附原文预期输出的同核行情。正文界后的答疑、解盘以及旧教义都不能替代这一项。

## R10 旧教义旁证

**支持但须加限定。**

对照仓内 `.chanlun/definitions/zhongshu.md`，§4.4 的总九段（3+6）硬阈值与 §4.5 的九段优先于继续延伸，在观察同一真正升级块时相合；旧条文先排除无波动段，候选没有这项过滤，且另设三凸包交和子核门。§4.6 数全部段不数 Zn，与候选计段单位相同。§4.7 每三段按自身重算，ZD≥ZG 的窗不产出，和 §1.3 的严格不等号一致。候选为整组三窗先验闭区间可成核后才三分，一窗失败就保留整块；升层用块凸包，不是把每组交集直接当上层段。只有三组严格正宽、满足九段升级与旧计数条件时，才能说这一个九段的三分形状相合。12、15 段的续切也不能由此认作相同。

独算：只数现行规范走法**实际访问**的第 0 层 nineAt 升级块，不数所有滑窗或整条输入。固定现行首核与九段位置；先要求三组 max(lo)≤min(hi)，再数至少一组取等的块，每块只计一次。这不是改成严格规则后重建整塔。全量 0 至 5、9 至 12 段严格交替共端；各档在更高层无升级。数据来自 R8 同一次枚举（`logs/严格分母.md`）。

| 段数 | 严格口径至少一组失败 | 占闭区间洁净升级块 | 占全部 nineAt 升级块 |
|:---|---:|:---|:---|
| 9 | 73,920 | 73,920/485,814 (15.216%) | 73,920/497,822 (14.849%) |
| 10 | 246,956 | 246,956/1,885,814 (13.095%) | 246,956/1,907,870 (12.944%) |
| 11 | 892,672 | 892,672/6,572,398 (13.582%) | 892,672/6,669,238 (13.385%) |
| 12 | 3,159,200 | 3,159,200/23,597,150 (13.388%) | 3,159,200/23,917,326 (13.209%) |
| 合计 | 4,372,748 | 4,372,748/32,541,176 (13.438%) | 4,372,748/32,992,256 (13.254%) |


合计按块加权，不平均四个百分比。以上只对文字与本步 Lean 口径，没有查看生产实现。

## R11 主干影响清点

**支持但须加限定。**

**主干直接引用。** 固定 `origin/main=10a716ed31bc2134305d66f6c89575d5a1a89ca7`，其 formal_math 与开工清点的 af10c43f 同树。对 Git 对象提取的现役 Lean 声明排除注释、字符串，按定义头及证明体内的四个标识符归属汇总。完整的**逐名、逐行、逐词**清单：[声明逐项](logs/声明逐项.md)，可运行 `scripts/主干清点.py`。直接命中 42 项；三份 Proofs 表内是“直接提到”的声明，不等于需要改动的证明数：

| 类别和文件（相对于 formal_math） | 声明数 | 要分开的作用 |
|:---|---:|:---|
| Chan/Defs/Level/CarryNine.lean | 6 | RestartPolicy、CarryNineParams、CarryNineParams.default、nineAt、nineEnd?、carryNineRule。前两项分别定义或引用重启类型。 |
| Chan/Proofs/CanonicalTowerExistence.lean | 18 | 带参数和默认特化的三段下界、确定性、存在与唯一、sameLevel 委托、CanonicalUniqueSpec、闭合实例、正例与活性。 |
| Chan/Proofs/CanonicalTowerHistory.lean | 7 | :268 defaultCarryRule 是历史比较用缩写；其余六项是旧全起点口径的参数反例、存在与充要分界。该缩写另被同文件的旧塔反例和具体塔使用，但这些不是四个名字的直接命中。 |
| Chan/Proofs/InterfaceLaws.lean | 11 | nineAt 的前缀、嵌入、对偶；carry 的五律、总合取、默认特化、同级委托。 |
| ChanTest、ChanExplore、Chan/Audit | 各 0 | 当前提交没有上述四个标识符的直接代码命中。不能用被审目录新增的 ChanExplore 文件冒充主干命中。 |

这张表不是 42 项全要修改。主干没有一个选择器会自动把全包的 `carryNineRule CarryNineParams.default` 改派到另一条规则；B-4 明说没有默认求解器。若另立默认，宜保留老参数化规则、历史反例及其证明，新建受锁的候选定义和必要的默认入口，在代表**新默认**的特化、委托和取数点使用新规则；不能用改旧参数常量去模拟需要读取 past 的状态机。陈述参数化的旧证明保留其原意。

**statement-lock.json。** 当前 3,424 条；锁不是“名字提到就变”。验证器 `verification/auditor/Auditor/EnvGates.lean:32,77,105,232` 锁 Chan.Defs、Chan.Hypotheses、Chan.Audit.Literal、ChanChallenge；定义记录本体与类型，定理记录类型不记录证明，引用按常量名称编码。当前没有 cleanSplitRule 及其状态机条目。若保留原定义、在受锁模块新增洁净规则，再令调用处选它，**必改值的既有条目为零**；新增条目包括进入该层的 cleanNineAt、CleanSplitState 及构造子/消去器、step/walk/evalCleanSplitState、cleanSplitClass/Score/Confirmed、cleanSplitRule 和相关生成声明，若新增默认别名也有新键。只需定义层的运行依赖，不应把见证、对照规则、统计器或整份探索模块搬入锁层；受锁定义不能依赖未锁的 ChanExplore 或 Chan.Proofs。若原位改 `Chan.Defs.Level.carryNineRule` 的本体，此**同名键**的锁值会变，其他定义如实际改其本体亦同理；改 `Chan.Defs.Level.CarryNineParams.default` 的值则改对应键，但非候选所需。`nineAt`、`RestartPolicy`、`RestartPolicy.afterNine` 和参数结构不因三分自动变锁；Proofs 三文件不入这个锁。逐名锁键现存表在 `logs/主干清点.log`。没有拟合并补丁，不能报新增自动生成键的最终清单或杜撰一次锁差分。

**冻结记录。** formalization.yaml:87、279、1972 与 HISTORY.md:5、8、35 分别为 B-1（三规则独立、封顶与升级分开、途径二）、B-4（默认参数也在新旧规范存在性对照内）、B-32（固定局部规范、任意九段参数及其委托的唯一性）。两份台账没有单独逐字列出“#2320 裁定三”四个默认值；不能把 B-1 对 #2320 **裁定一**的引用报成裁定三。实际冻结证据是 CarryNine.lean:12,38 至 39,141 至 144，以及 #2320 证据提交 a7d769b328f57665d87c38ca66f4930b87511f2a 的 RULINGS.md §0.3、§3.4 至 §3.6（`logs/冻结原件.md`、`logs/票2320.txt`）。单段脱核、止于第九段、允许首段并搜索前导，K=9；三凸包不交时九段截为普通块。原 B1 说的是**一个升级块**止于 s+9；新规则只保留整个九段组的结束与重启边界，内部增两块尾，不宜写成冻结记账完全未变。裁定文档在历史分支，不能反写。

**三票哪些数据要重算。** 以下是把新数称作“默认”时需要替换的读数，不否定旧数据在旧档上成立。依据为 `logs/票2477.txt`、`logs/票2479.txt`、`logs/票2493.txt` 和下列同级作者、独审报告。

* **#2477。** `fm-pre-2477-nocap/REPORT.md` §1.1、3.3、4.2 和 `fm-pre-2477-audit/AUDIT.md`：换掉来自 C9 规范塔的上层输入，就要重核其三类行为的可达、对应见证与候选格，重算 10 万条漂移样本的 C9 行（上层长至少七 11,537，含首核 11,535，离线/在线分歧 405/302）及交替、接缝条件读数。SL0 的 21 段全量和纯 noCap 行不随之变化。第二步 `fm-pre-2477-step2/REPORT.md` §4，连同 `fm-pre-2477-audit2/AUDIT.md`：所有用 C9 生成第 1 层的切面（含 BTC 原 15 段上层、随机 C9 行）要重取；与 **完整 C9 胜者**的比较即使在固定外部输入上也要按新规则重评，短域相同可据 R4 或 fresh 条件沿用。固定原始段列或 C0 塔上的裸 earlyTimingPullback 不是 C9 胜者；在同一段列的 89,490/100,000，以及七个无上限候选对 C0 的 23/100,000、23/329、BTC 后缀 25/126，不是九段默认的频率。
* **#2479。** `fm-pre-2479-extreme/REPORT.md` §2.2、3.1 至 3.3，`fm-pre-2479-audit/AUDIT.md`：24 类在 C9 规范底层全可达的对应见证，以及 C9 专属的全奇却断强缝、含偶失交替与共端等塔例，要区分“新的规则仍产这些切点”与“旧例确实存在”；≤8 段的同塔可直接沿用 R4，长例可用实际行无三分的证据，不必全表盲重跑。192 标签中 24 可行、168 不可能、6 个逆向是对几何域的分类，并非 C9 的发生率；noCap、同级深度 0 的 24/10 类、通用粗化定理和抽象小转大关系不因换默认而改。
* **#2493 现行、准入门。** `fm-pre-2493-measure/REPORT.md` §1.2、2.2 至 2.3、3.3 至 3.4、4 及 `fm-pre-2493-measure-audit/AUDIT.md`：C9 基线和以它为底的筛选、否决、改标签各臂，要更新完成块数、逆向与平端、外缘、方向交替、成核、深度、相同塔、可构帧、门后覆盖与升级保留数及 BTC 的“15 块、5 逆向”。首层**无门总覆盖段数**因展开保留首末边界可按 R4 沿用；各门或上层不可照搬。§4.1 默认实际访问的九段母窗若按合回后的原窗口计，分母及三子核真值可精确沿用；若改数实发块/上层窗则须重定分母。原始全滑窗三组真假和 §4.3 原始首三段有无核不由规则决定。
* **#2493 双类单元与双轨。** `fm-pre-2493-units/REPORT.md` §3.3、4.1 至 4.3 及 units-audit：更新扩展、前导、九段见证表的主干 carryDef 参照和“能否并回主干”的判词。例如纯九段原 [0,9] 会变 [0,3,6,9]；七段扩展的首行可沿用 R4。两设计自有的六条规则和标签核不因改参照而改变。`fm-pre-2493-dual/REPORT.md` §2.2、3.4、5.1a、5.2、5.3 及 dual-audit：C9 的平端率、方向相邻对、塔深、L1/L2 成核，zZone、classifyTrend、第三类离开/在线返回、切点、DivFrame，全枚举/随机/BTC及其具体见证涉及新塔的均需重新归属；旧值例为同批 10 万条 70,223、43、139（若看破坏或块尾坐标则 134）、31，全层可构帧 21,024。相同粗化区间下成核不读方向的定理、无上限表 5.1b 及双轨修改 Seg 时的锁差，不是换九段默认的读数。

## R12 五句结论

**支持但须加限定。**

1. **S1：支持但须加限定。替换为：**“若 cleanSplitRule 规范塔每个已完成层及塔顶的每个同核九段窗口均满足 nineAt 且三个三段组分别成核，则它与 regroupRule、dropRule 的规范塔逐层同切点。”只需检查洁净塔；不能只查底层，也不能在一般层省略 nineAt（R5、R6）。
2. **S2：支持但须加限定。替换为：**“对确实访问并满足 nineAt 的洁净九段，若按 033:16 将这九段本身显式表示为三个次级走势重合的更大中枢，现行单块没有独自呈现该结构，而从相应一致起始状态处理此窗的洁净三分、重组及跳窗规则可产生三个粗化单位并在上一层成核。”这不等于断言当前行情已淘汰现行，或把上层成核当作上层已经结块；若三条走法在此前已分离，它们也未必访问同一个窗口。
3. **S3：支持但须加限定。替换为：**“正文约束成枢要有重叠、划分要保证已成立的中枢，却没有规定某个三段子窗不成核时应保留、等待还是跳窗；三条规则均有八项结构性质的证据，并有规范见证使三者给出两两不同的结果。”不同的是处置原则和所列见证，不是一个对每条任意历史都两两不同的定理。两条旧候选的规则级证据来自第一步，具体塔见 R5。
4. **S4：不支持。可引用的较窄结论：**“在 fresh 且当前块首未触发洁净九段时，候选对每个候选尾的 rank、confirmed 与现行相同；在共同底层上，规范第 0 行只展开访问到的洁净升级块，合回恰等于现行。”没有给定改动距离和比较域，更无最小性证明；无条件的接口相等已有 R2 的七段反例。
5. **S5：支持但须加限定。替换为：**“在价位 0 至 15 的 60 段随机严格交替共端折线、各层采用各自规则并取首段方向的主批次中，塔深至少二由 7,407/100,000 增至 90,781/100,000；换种子的配对复算中 20,910/25,000 条由一层变为至少两层。”作者边际数的差是 83,374 条，配对转移数不能用“洁净更深”的 83,377 条直接代替（其中可能含二至三）；在本批现行深度仅一、二而且没有反向转移，故一至至少二恰为 83,374。短域全量无人发生此变化，23 段反例方向相反。

## 审计人没有核的

没有评价旧包或生产引擎，没有把第一步两条对照规则的全部一般证明搬到第二步命名空间，没有为本步提出的新规则作教义裁定。独立数值复算限 R4 至 R8 的指定见证、四档短全量及 25,000 条换种子样本；BTC 用了本次重编通过的已给段列内核见证，没有从原始行情重新抽段。R11 是只读影响清单，没有替换默认、试编主干或生成新锁，没有替三张下游票重跑数据。

本报告及可复算的脚本、日志按镜像分支 `wip/fm-pre-research-mirror` 下的 `pre-research/fm-pre-2476-audit2/` 归档。提交标识由同步脚本返回后补记于本地末行。

镜像提交 SHA：1ecd999fedbf3fedbb7dfa0c7436ccdd11b98ffe
