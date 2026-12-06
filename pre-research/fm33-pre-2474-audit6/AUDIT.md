# 票 #2474 第六步独立审计

开工时本目录不存在，无此前第六步独审结果可沿用。判例期望取自第四、第五步独审，严格版的旧证明与 #2500 终态取自对应独审，均在相应项标出；本轮量化、编译及反例数据另行生成。票面及历次审计回报留于 logs/issue-body.json、logs/issue.txt。

|项|结果|要点|
|:--|:--|:--|
|R1|支持但须加限定|六个新增证明模块干净；独立枚举草稿有 partial。|
|R2|支持但须加限定|V12b 桥限 Type 0；九个定义仅内部注释有差异。|
|R3|支持但须加限定|一般定理成立；真实取笔还缺双向几何的通用证明。|
|R4|支持|补丁 26/26；旧主配置 19/26。|
|R5|支持但须加限定|第 12 项有两种已证幸存者，主干兼容性不是原文裁决。|
|R6|支持但须加限定|只排除了裸递归；一般包含有闭边界依据，严格 SegLand 尚缺通证。|
|R7|支持但须加限定|1 至 9 笔 29,264 处差异全部可归类；一致域为充分条件。|
|R8|不支持|20 行不是 6 改 14 同；按作者表本身是 9 改 11 同口径。|
|R9|支持但须加限定|当前主干干净应用，锁 5/0/31；文档至少两处把坐标或时钟说错。|
|R10|支持但须加限定|两引理同源码双边通过；非法笔表有同向相邻段，先后不构成证明依赖。|
|R11|支持但须加限定|S1、S5 需限定，S2、S4 支持，S3 不支持。|

## R1 重编与卫生

以只读主检出 Git 对象 0e3f7ebcc228008d3c5a83478e91869aad74fb2b 为基准，scripts/checkfiles.py 按路径读取 git archive 文件内容逐字节比较：基线两个目录合计 956/956，研究目录内同名主干文件 67/67 一致（logs/base-files.log）。检出缓存的 origin/main 与开工时远端 refs/heads/main 都是 10a716ed31bc2134305d66f6c89575d5a1a89ca7；限定 formal_math 的 Git 差异为空，故此更新不改变研究基线或补丁。
    
由空 .lake/build 起步，复制研究源码，包依赖只链接只读 packages，Lean 4.36.0、autoImplicit=false、warningAsError=true；用 scripts/env.sh 在受限进程构建 ChanTest.Step6Verify 及全部传递依赖，六个目标模块全部编过，见 logs/rebuild.log、logs/rebuild.exit。没有编译 Mathlib 源文件。scripts/Scan.lean 不按声明名前缀筛选，而按环境登记的所属模块逐个取 thmInfo，调用 collectAxioms。依次 219, 258, 41, 150, 74, 134 条，合计 876；按 _private. 前缀 459 条，其余含自动生成项。逐条公理名在 logs/axioms.log，均在 propext、Classical.choice、Quot.sound 内。
    
六个模块、补丁整文件及 Patched26 的九个禁用词全无匹配。不能把这个结论扩大到整个实验草稿：Step6EnumFull.lean:100,307、Step6Random.lean:101 使用 partial，均是实验分类或枚举程序，不是所证定理和补丁的依赖。受信门自动生成的 _unsafe_rec 等名称也不等于作者在源码声明 unsafe。

## R2 对象身份

第五步 V12b 的对象桥限于 Type 0，量化任意笔表和起点，不要求合法性；桥的值是整张工作行表。补丁的主配置桥在任意 Type u 上比较整张 Segment 表，无链、几何或起点前提。非主配置四桥只要 cfg ≠ .main，不限制方向、前后笔表或下标。陈述如下。
ChanExplore/SegLandBase.lean:172

```lean
theorem traceSegLand_eq_v12b {Q : Type} [LinearOrder Q] (pens : List (Pen Q)) (start : Nat) :
    traceSegLand pens start = traceV12b pens start
```

ChanExplore/SegLandPatchEquiv.lean:595

```lean
theorem patched_segmentTrace_main_eq_segLandTrace (pens : List (Pen P)) (start : Nat) :
    segmentTrace .main pens start = FM33.SegLand.Main.segLandTrace pens start
```

ChanExplore/SegLandPatchEquiv.lean:207

```lean
theorem patched_segmentBreak_eq_base_of_ne_main (cfg : SegRuleConfig) (h : cfg ≠ .main)
    (d : Dir) (before after : List (Pen P)) :
    segmentBreak cfg d before after = Chan.Defs.Base.segmentBreak cfg d before after
```

ChanExplore/SegLandPatchEquiv.lean:231

```lean
theorem patched_nextSegment_eq_base_of_ne_main (cfg : SegRuleConfig) (h : cfg ≠ .main)
    (i : Nat) (pens : List (Pen P)) :
    nextSegment cfg i pens = Chan.Defs.Base.nextSegment cfg i pens
```

ChanExplore/SegLandPatchEquiv.lean:262

```lean
theorem patched_segmentTrace_eq_base_of_ne_main (cfg : SegRuleConfig) (h : cfg ≠ .main)
    (pens : List (Pen P)) (start : Nat) :
    segmentTrace cfg pens start = Chan.Defs.Base.segmentTrace cfg pens start
```

ChanExplore/SegLandPatchEquiv.lean:270

```lean
theorem patched_parseSegments_eq_base_of_ne_main (cfg : SegRuleConfig) (h : cfg ≠ .main)
    (pens : List (Pen P)) (start : Nat) :
    parseSegments cfg pens start = Chan.Defs.Base.parseSegments cfg pens start
```
独立字节比较 scripts/identity.py、logs/identity.log：从 def 到末行，8/9 完全相同。segmentTrace 在补丁的 where 下多两段局部文档串，逐行差异只有这四行注释。与第五步独审核过的 fm33-pre-2474-step5/NEW4/ChanExplore/Step5Variants.lean 比，定义 V12b 的文件亦逐字节相同。九个声明的可执行正文相同，不能说含注释逐字相同。比较对象是另外命名空间内的声明，并非同一个 Lean 常量。

## R3 四项一般定理

ChanExplore/SegLand.lean:1577

```lean
theorem segLand_rawValidAll (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    RawValidAll pens (runSegLand pens start)
```

ChanExplore/SegLand.lean:688

```lean
theorem segLand_stable_append (pens extra : List (Pen P)) (start : Nat)
    (ch : (pens ++ extra).IsChain links) (hg : ∀ d, geometry d (pens ++ extra)) :
    confirmedRows (traceSegLand pens start) <+: confirmedRows (traceSegLand (pens ++ extra) start)
```

ChanExplore/SegLandBase.lean:1258

```lean
theorem segLand_deterministic (pens : List (Pen P)) (start fuel : Nat)
    (hf : (pens.drop start).length ≤ fuel) :
    walkLand (start + ·) (pens.drop start) fuel = traceSegLand pens start
```

ChanExplore/SegLandBase.lean:1455

```lean
theorem segLand_wellformed (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hstart : start ≤ pens.length) :
    let rs := traceSegLand pens start
    (∀ r ∈ rs, 3 ≤ 3 + r.seg.more.length ∧ (3 + r.seg.more.length) % 2 = 1 ∧
      start ≤ r.seg.firstPen ∧ r.seg.firstPen + 3 ≤ r.endVertex ∧
      (r.endVertex - r.seg.firstPen) % 2 = 1 ∧ r.endVertex ≤ pens.length) ∧
    rs.IsChain (fun r₁ r₂ => r₁.endVertex = r₂.seg.firstPen ∧ r₁.seg.a.dir ≠ r₂.seg.a.dir) ∧
    (∀ r ∈ rs.head?, r.seg.firstPen = start) ∧
    (∀ r ∈ rs.dropLast, r.seg.endedBy.isSome)
```

P : Type u，任意 u，实例为 LinearOrder P。RawValidAll 量化工作摘要的每一行，其原笔切片能由 segmentOfPens 重建，不排除开放尾段。良构还包括工作段与原切片的长度、奇偶、界内、原坐标连续、相邻方向相异、首行起点及非末行已确认。这两个陈述同时要求 H（相邻交接的是同一分型对象）、G（两方向 geometry）与合法起点。稳定锁已确认行的前缀，H、G 要求于**追加后的整链**；工作行版不要求起点界，Segment 版 patched_main_confirmed_stable 另需旧链起点合法。确定性是足够燃料时同一工作输入与规范轨迹相等，只要求剩余长度 ≤ fuel，不要 H 或 G。它们不是四个前提完全相同的命题，也不是给原 K 线追加后重新取笔的稳定性。

真实入口在 Chan/Defs/Base/Instance.lean:54 至 57，segmentBase 将 klineNormalize 的结果交 parsePens，再把笔表和调用方指定的 start 交 parseSegments。默认 start=0 总合法，显式 start 没有界证书。Pen.lean:279 至 284 将 penPivots 的非空结果交 connectPivots。第二步的研究模块 fm33-pre-2474-stability/NEW4/ChanExplore/ComboStable.lean:912 的 connectPivots_chain 对任意分型列表无条件成立。借它直接分类 parsePens 的两种结果，独审 scripts/Premises.lean 已实编，见 logs/premises.exit。共端可得，不能报作主干自带定理。

该研究模块 :930 的 connectPivots_geometry 却要求分型列已是 ValidPenPair r bars 链；Closed.lean:50 的 connected_valid_forward 亦取这个前提。主干 Pen 类型的间距和异类证书不是价格方向证书。逐查主干内容模块及此前各步对 penPivots、parsePens、ValidPenPair、geometry 的声明与调用，未找到 penPivots 输出总满足该关系，亦未找到直接给任意 parsePens 输出双向几何的定理。检索记录 logs/{pipeline-search,pivot-grep}.log。缺的是这个一般桥，并非观察到真实管线违反几何；给本次固定链则能逐笔验：scripts/Premises.lean 在 79 上图以旧笔规则解析，验证 H、G、start=0，并与 R4 的两段确认、一段开放配合排除空真。因此不能声称 segmentBase 在任意 K 线输入已继承四性质；燃料确定性不受该缺口影响。

## R4 判例

用第四步独审 D3Table 的 26 个期望字面值与同期 Table2474Input 的有理数顶点组表，独立生成点 K 线并通过真实旧笔规则取笔。生成脚本 scripts/fixtures.py，执行源码 scripts/Grid.lean；基准与打补丁的主干分别执行同一文件，均未导入作者的 Patched26。比较半开起止笔号与终结种类，不比较整条 Row。日志 logs/grid-{research,formal_math}.log。另外对两份实际实现各自的 26 行结果生成内核等式，scripts/Kernel_{research,formal_math}.lean、logs/kernel-{research,formal_math}.exit 均通过。九格与第五步独审 AUDIT.md:54 起及 drafts/Witnesses.lean 逐格一致。

|输入|旧主配置|补丁主配置及期望|证据层|
|:--|:--|:--|:--|
|81_2a|同右|0→9 O|实图|
|81_2b|同右|0→9 O|派生|
|81_2c|同右|0→9 O|派生|
|81_2d|同右|0→9 O|正文讨论改图|
|81_2e|同右|0→9 O|派生|
|81_2f|同右|0→9 O|派生|
|81_2g|0→9 O|0→3 F；3→6 N；6→9 O|正文讨论改图|
|81_2h|同右|0→3 F；3→6 N；6→9 O|派生|
|81_2i|同右|0→3 F；3→6 N；6→9 O|派生|
|79_upper|0→11 O|0→3 N；3→8 N；8→11 O|实图|
|79_lower|0→11 O|0→3 N；3→10 O|实图|
|79_lower_mod|0→11 O|0→3 N；3→8 N；8→11 O|正文讨论改图|
|79_upper_nt1|0→11 O|0→3 N；3→8 N；8→11 O|派生|
|79_upper_nt2|0→11 O|0→3 N；3→8 N；8→11 O|派生|
|81_1a|同右|0→9 O|实图|
|81_1b|同右|0→9 O|派生|
|81_1c|同右|0→9 O|派生|
|81_1d|同右|0→9 O|正文讨论改图|
|81_1e|同右|0→9 O|派生|
|81_1f|同右|0→9 O|派生|
|81_1g|0→9 O|0→3 F；3→6 N；6→9 O|正文讨论改图|
|81_1h|同右|0→3 F；3→6 N；6→9 O|派生|
|81_1i|同右|0→3 F；3→6 N；6→9 O|派生|
|78_52|同右|0→9 O|派生|
|67_28_up|同右|0→3 N；3→6 O|派生|
|67_28_down|同右|0→3 N；3→6 O|派生|

N 为无缺口确认，F 为第二种确认，O 为开放。旧版错第 79 课五格及第 81 课两张 g，共七格；其中五格属于有正文依据的九格。

## R5 第12项

ChanExplore/SegLandRelations.lean:62

```lean
theorem step_confirm_strength (d : Dir) (tip base L : P) (p : Pen P)
    (hL : advances d.flip base L = false) :
    let e := p.stop.pivot.extreme
    (advances d.flip base e = true →
      (p.start.pivot.extreme ≠ tip ∧ advances d.flip L e = true) ∨
      (p.start.pivot.extreme = tip ∧ advances d.flip base e = true)) ∧
    (((p.start.pivot.extreme ≠ tip ∧ advances d.flip L e = true) ∨
      (p.start.pivot.extreme = tip ∧ advances d.flip base e = true)) →
      advances d.flip L e = true)
```

ChanExplore/SegLandRelations.lean:283

```lean
theorem observeTieBase_noGap_eq_main_of_allTies (d : Dir) (f : Pen P) (xs : List (Pen P))
    (i j : Nat) (hc : (f :: xs).IsChain links) (hg : geometry d (f :: xs)) (hr : f.dir ≠ d)
    (hties : AllRevStartAtTip d f.start.pivot.extreme xs) :
    observeTieBase d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs =
      observeBreak d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs
```

ChanExplore/SegLandRelations.lean:176

```lean
theorem observeTieBase_noGap_eq_observeTieL_of_noTieInGap (d : Dir) (f : Pen P) (xs : List (Pen P))
    (i j : Nat) (hc : (f :: xs).IsChain links) (hg : geometry d (f :: xs)) (hr : f.dir ≠ d)
    (hnt : NoTieInGap d f.start.pivot.extreme f.stop.pivot.extreme f.stop.pivot.extreme xs) :
    observeTieBase d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs =
      observeTieL d .noGap f.start.pivot.extreme f.stop.pivot.extreme i [elem f j] [] false false xs
```

第一条比较单步布尔确认，含 L 的不变式；后两条是无缺口观察器，从指定初栈、两个锁存为 false 开始，在共端、反向首笔及该方向几何下成立。AllRevStartAtTip 与 NoTieInGap 是各自的充分条件，不是三种完整轨迹的全局强弱链。“间隙”按谓词是破 L 但不破 base，**可含 base 本身**，不是报告 §2.2 所称两端均开的区间。

独立实现 scripts/model.cpp.txt，读数 logs/enum.log。上行 [0,1,0,2,0,2,1,2,0]，并列笔落至 0，等于原 base 而低于收窄后的 1。主干与 SegLand 均只有 0→7 O；SegMin 给 0→3 N、3→8 O，与重新内核编译的 witness_A_gap8 同。全量整数价位 0 至 5，两方向，严格锯齿相邻不等，1 至 9 笔，每张顶点表一次，起点 0，比较含开放尾段的 (起,止,终类) 列：SegLand ≠ 主干 29,264/1,002,748，SegLand ≠ SegMin 12,488/1,002,748，SegMin ≠ 主干 41,752/1,002,748。分长度的全部分子分母见 R7。

SegMin 的 segMin_rawValidAll、segMin_stable_append、segMin_deterministic、segMin_wellformed 和 score_r2_segMin 见前一步源码及第五步独审 R4、R5；其 26 格同样满分。071:32 说“先破了第一笔的结束位置”，未在经过同侧并笔后、起价又与假设顶点并列的这组输入上对 base 和 L 作区分。兼容旧门给 V12b 一个工程理由，不能淘汰 V12a。在所定判法下二者并列，应保留参数与已证的一致域。

## R6 第14项

两种单次版本在 score_r2_segLand 与 score_r2_segLandStrict 都是 4/4、5/5、17/17。递归版同样 26/26，却在 15 笔反例失败。独立折线模型 scripts/model.cpp.txt 实算 [4,3,4,1,5,2,4,1,5,3,8,7,8,3,4,1]，裸递归给 0→3 N、3→8 N、8→15 O。末段原前三笔区间是 [3,5]、[3,8]、[7,8]，最大下界 7 > 最小上界 5，虽在工作列成段，原切片不能成段。单次闭版给 0→3 N、3→12 N、12→15 O；与本轮重编的 witness_B_sweepBad15 相合。剔除对象是这里的 reduceB 递归，不是所有多次并入；若对第二次及以后的原切片复验、失败时保留原可行决定，就已是另一算法，不能以本例判死，也没有据此证明其余性质。

闭版与双端严格版在我穷举的 1,002,748 条链上都无原切片坏行、已确认三元组无追加一步回写（scripts/bounds.py、logs/bounds.log）；作者的 1 至 11 笔和长链抽样日志也未报这两版反例。第五步独审 R10 在 **SegMin 底** 对严格版重建四证明，本步 SegLand 底的严格版只给特定一致域定理，九笔共享底端见证已经证明域外并非恒等。有限实测与条件等价不能把四证明跨底移植。故闭版已达一般证明门；严格版是未被实测淘汰的备选，不是该底上已证并列者。也不能以缺证本身推断为假。

从博文正本逐行取证，包含候选行与正文界留在 evidence/blog-lines.md。下列均在界前，不是行首注，摘录不含行内编者注。

* 062:28（正文界 36）：“也就是一K线的高低点全在另一K线的范围里”。一般 K 线范围包含，支持按闭区间理解。
* 065:18（正文界 56）：“用[di,gi]记号第i根K线的最低和最高构成的区间”。闭区间记法。摘引在行内娇注之前。
* 065:26（正文界 56）：“同样道理，gn>=gn-1与dn<=dn-1不可能同时成立。”。上文假设是相邻两根不包含；在这一假设下排除两个非严格比较同时成立，故反向说明只要有一端等而另一端在内，就是包含。此处不靠末尾括注；:24 的“应去掉等于号”是行内注，不当正文。
* 067:20（正文界 62）：“关于特征序列，把每一元素看成是一K线，那么，如同一般K线图中找分型的方法，也存在所谓的包含关系，也可以对此进行非包含处理。”。把 K 线处理引向特征列；不引末尾娇注。
* 071:42（正文界 46）：“但假设的转折点后的顶分型的元素，是可以应用包含关系的。”。约束适用对象和分界，不重定边界。
* 077:34（正文界 92）：“如果没有包含关系，3个K线就可以决定一个分型”。是分型前处理；:54 的相等可保留说的是同性质分型，不是区间包含。
* 078:54（正文界 64）：“对于第二种情况的第二特征序列的分型判断，必须严格按照包含关系的处理来”。“严格按照”说的是必须遵守规则，不是两端改用严格不等。
* 079:60（正文界 130）：“34、56、78，其中前两者可以进行包含关系处理，因此可以合并为36”。说明具体并首动作。
* 079:64（正文界 130）：“下图，由于9-10是78的包含关系，所以可以认为线段二延伸到了10”。说明具体并确认笔效果；此格在两个端点均严格在内时即成立。

所以，若问题是 K 线和标准特征列的**区间包含**，正文支持闭，而不支持双端严格；若问题是 SegLand 的**确认笔编辑**是否必须在共端并列时执行，079:64 未给区分两种编辑的判例。前者给闭版正当理由，不能省掉从特征元素处理到改变笔表的这一步推论。

在主干，路径是 Chan/Defs/Order/Bar.lean:18 至 19（不是报告所写 Base/Bar.lean）→ Chan/Defs/Base/Kline.lean:33 至 36（“端点相等也算”，引 062:28）→ Segment.pushFeature 的双向 hasInclusion。editConfirmOnce 只查前者含后者，是同一基本关系的单向使用。HISTORY.md:7 与 formalization.yaml 的 B-3:180 至 184、207 将 K 线包含的非严格口径写入台账。其所列 075:105 是问题；答句在 075:107：“只要有一端相同，那必然是包含，两端相同那更是了，所以如果不是包含关系的，都必然不需要考虑相等关系。”在该课正文界 :54 后，仅为二级旁证。

## R7 分歧归因

独立模型用原始顶点索引保存工作列，每次定向到上行后重新求同侧闭包含栈、观察时钟与胜者，再把保留的顶点送到下一段。枚举每个合法后继，不用作者的计数或分类代码。比较对象与 R5 相同。对每个分歧逐一关掉扫描改动、同笔优先、时钟、首笔并入、确认笔并入，并另切严格边界；以实际输出是否改变判原因。这个短域所有差异都由单项消融辨清，无须给多因设优先级。代码 scripts/model.cpp.txt，logs/enum.log。

|笔数|顶点表数|Land ≠ 主干|Land ≠ Min|Min ≠ 主干|
|--:|--:|--:|--:|--:|
|1|30|0|0|0|
|2|110|0|0|0|
|3|380|0|0|0|
|4|1,342|0|0|0|
|5|4,706|0|0|0|
|6|16,544|0|0|0|
|7|58,112|0|0|0|
|8|204,182|2,872|2,552|5,424|
|9|717,342|26,392|9,936|36,328|

总数 1,002,748，分歧 29,264。单因 F_scan 15,448、F_absorb 0、C_strict 4,554、C_bndEq 9,212、S 50、T 0、多因 0、未归类 0；四个非零数之和为 29,264。等端导致的 9,212 计作边界选择，不计为正文强制。作者的全域 11 笔与随机长链表有另一个分母；本表不是对其全部逐数背书。定理比较的是更强的整张 Segment 列表，不是计数所比的三元组；AgreePathLand 沿执行路径，GlobalAgreeLand 要求全局后缀满足条件，均为充分条件，不能倒推相等时必未触发某因。

ChanExplore/SegLandRelations.lean:1415

```lean
theorem segLandTrace_eq_main_of_agreePath (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length)
    (hap : AgreePathLand (pens.drop start) (pens.drop start).length) :
    segLandTrace pens start = segmentTrace .main pens start
```

ChanExplore/SegLandRelations.lean:1424

```lean
theorem segLandTrace_eq_main_of_globalAgree (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain links) (hg : ∀ d', geometry d' pens) (hs : start ≤ pens.length)
    (hga : GlobalAgreeLand pens) :
    segLandTrace pens start = segmentTrace .main pens start
```

## R8 20项登记表

采用第三步独审 R8、第五步独审 R10 的同一套行号。作者 §4.1 的六条是**改动组**，不是 §4.4 的六个行号。按 §4.4 含“补齐”“随…引入”的标法，2、4、7、10、11、13、14、17、20 共九行改。余十一行多指局部门或接口不变，而非给同一原始输入整条轨迹仍不变。

|号|结论|在实际补丁上核到的边界或见证|
|--:|:--|:--|
|1|同|segmentBreak 的分界前标准化与后侧起栈分开，不跨界。|
|2|改|仅恢复原 base 突破门，79 上图退为 0→11 O；V2 在 79 五格均偏离。真实正文格是上、下、下改。|
|3|同|第二特征栈由同向笔按反向合并，不因后来补缺而重新判第一种。|
|4|改|仅恢复先撤回，81 图一 g、图二 g 都退为 0→9 O。不是由两张原画 a 逼出。|
|5|同接口|Segment.toSeg 仍取原覆盖。直接发布工作段不是同一接口语义：79 上第二段，工作高 11，原高 12。|
|6|同门，不同调用|segmentOfPens 判据本身未改；新代码先验工作段再验原切片，后验失败会略行。R3 的前提下有零丢行桥。这是调用行为变化，非门函数变化。|
|7|改|旧主干在同链 11 笔时已确认 0→7 N，追加第 12 笔改为 0→3 N；item7_main_rewrite_12pen。不是说旧实现不确定。|
|8|同|分界前 pushFeature 合并方向仍取候选原段方向。|
|9|同|左末标准特征与后原首笔当下比，点接触无缺口；确认次序另列于 4。|
|10|改|仅不并首笔，79 上变 0→3 N、3→10 O，漏切 8；79 上、下改、上甲乙区分该开关，后两格是派生。|
|11|改，派生于 10|前缀首笔处方传给下一工作列。cutAtLand 的定位/应用有证，但冻结与传递的具体实现无单独“非这样必错”的内核见证。|
|12|同局部门|只就起价并列时严格破原 base 而言同旧门；两种算法处理整条带并列链的输出不必同。另一已证选择见 R5。|
|13|改|仅取消确认笔并入，79 下误得 0→3 N、3→8 N、8→11 O，不是正文的两段。|
|14|改，派生于 13|增加包含方向、等号与次数约定。9 笔区分闭/严格，15 笔否决本次裸递归。均不推出闭且恰好上限一次是唯一。|
|15|同|第二种确认后没有 10、13 两项编辑；不等于第二种确认结果不变。|
|16|同|两栈各自的方向、转折锁存与双信号确认同。创新极值和锁存的同笔优先不同，见 4。|
|17|改|最早前缀优先取代最小切点优先。将选择顺序单独换回，13 笔见证的首确认从前 12 笔 0→7 N 回写为 0→3 F。否决这种按位置选，不证明时钟算法是唯一稳定调度。|
|18|同|首个工作顶点是调用方的 start，越界时空，不搜索极点。|
|19|同局部规则|工作列无赢家时取最长合法奇数段。工作列可因编辑改变，投回原列后的开放段不能说逐点不变；R4 第 79 课有实数差异。|
|20|改，适配层|旧实现直接消费原笔；新实现用 pos 把改变后的工作坐标投回原切片。原跨度、极值是要求，shift 表达式与跳行写法不是被单独证明唯一的实现。|

**“不改就错”的证据强度。** 第 2、4、10、13 项用当步九个补丁定义各自只关一个决策，见 scripts/ablations.py 生成的 scripts/Ablations.lean 的 Probe2、Probe4、Probe10、Probe13，均以 decide +kernel 重证以上具体输出。Probe17 在原前缀集合上改为按切点排序，内核重现已确认段回写（logs/ablations.exit）。原范围组用 item5_d3_row_vs_segMinTrace_high 及 segLand_lesson79_actual_highs 验错的是丢真实高点；第 14 项以 witness_B_sweepBad15 验错的是具体递归。不存在每个附属实现细节各自被判例或一般定理唯一钉死的六份证据。作者混淆的是分组、可观测要求和具体写法，不是这几个实际反例的内核结果。

## R9 补丁

在 10a716ed31bc2134305d66f6c89575d5a1a89ca7 的 git archive 中，git apply --check 后实际应用，Segment.lean 与作者给的整文件 cmp 相等。单文件补丁不含语句锁或台账。用固定版 verification/auditor 源码在独审目录构建 fm_audit，枚举此检出的 60 个内容模块（evidence/manifest.json），在本次全量重编的 olean 上执行 env，60 模块 green，无 finding、零构建告警；见 logs/patched-build.log、logs/auditor-build.log。scripts/locks.py 按受信 runner/run.py:2463 的序列化规则与检出自带的锁逐名逐值比，旧 3,424，新 3,455；下列是实测锁，不是比较源码行数。

```text
改 5
Chan.Defs.Base.nextSegment
Chan.Defs.Base.nextSegment.match_1
Chan.Defs.Base.nextSegment.match_3
Chan.Defs.Base.segmentBreak
Chan.Defs.Base.segmentTrace
删 0

增 31
Chan.Defs.Base.atTimeMain
Chan.Defs.Base.atTimeMain.match_1
Chan.Defs.Base.atTimeMain.match_3
Chan.Defs.Base.atTimeMain.match_5
Chan.Defs.Base.atTimeMain.match_7
Chan.Defs.Base.editConfirmOnce
Chan.Defs.Base.editConfirmOnce._f
Chan.Defs.Base.editConfirmOnce._sunfold
Chan.Defs.Base.editConfirmOnce._unsafe_rec
Chan.Defs.Base.editConfirmOnce.match_1
Chan.Defs.Base.editConfirmOnce.match_3
Chan.Defs.Base.editConfirmOnce.match_5
Chan.Defs.Base.editConfirmOnce.match_7
Chan.Defs.Base.markFirstAbsorb
Chan.Defs.Base.markFirstAbsorb._f
Chan.Defs.Base.markFirstAbsorb._sunfold
Chan.Defs.Base.markFirstAbsorb._unsafe_rec
Chan.Defs.Base.nextSegment.match_5
Chan.Defs.Base.observeBreakMain
Chan.Defs.Base.observeBreakMain._f
Chan.Defs.Base.observeBreakMain._sunfold
Chan.Defs.Base.observeBreakMain._unsafe_rec
Chan.Defs.Base.segmentTrace.walkMain
Chan.Defs.Base.segmentTrace.walkMain._f
Chan.Defs.Base.segmentTrace.walkMain._sunfold
Chan.Defs.Base.segmentTrace.walkMain._unsafe_rec
Chan.Defs.Base.segmentTrace.walkMain.match_1
Chan.Defs.Base.segmentTrace.walkMain.match_3
Chan.Defs.Base.splicePen?
Chan.Defs.Base.splicePen?._proof_1
Chan.Defs.Base.splicePen?._proof_2
```

**文档串。** scripts/docs.py 以实际声明绑定文档，逐项列在 logs/docs.log。47 次旧引文出现按次序、含前导空格及结束符的内容、所附声明均相同（包括 walk）。071:38 和 079:58 仍说明 nextSegment 的指定起点和候选；065:48 仍说明旧 walk 的三笔下限。旧引文仍在本来的议题下，不能把保存原文误认为原文也指定了新增调度、编辑和并列参数。以下按文档串内各句的含义核实：

|声明|核实结果|
|:--|:--|
|BreakConfirmRule|无缺口主路径先撤回，再判标准列转折或并列破 base，成立。“其余配置沿用原始首笔终点突破”仅对走旧观察器的无缺口 thirdPenBreaksFirst 臂成立。anyThreePens 的后两笔不越顶门也限无缺口，有缺口仍看双信号。把合成的新规则笼统标成“正文”过强。|
|PivotRule|指定起点、奇数枚举、首次前缀同刻取短及非主顺序成立。extremeVertex 的新极值门只筛确认候选，开放回退不查此门。|
|SegRuleConfig、SegRuleConfig.main|配置是二元组，各分支由它分派，并非四个可独立设置的开关；列出的主配置走法与实现相符。|
|FeatureElem、featureSeq|特征索引按当前工作列计，合并保留端头归属；zipIdx offset 后过滤反向笔不打乱次序。最终原坐标由 walkMain 的 pos 恢复，不是 featureSeq 自行恢复。|
|observeBreak|两栈、旧的先撤回、第二种不必回补成立。无缺口并非只要破 base 即确认，还要是反向笔，且 turned 或起价并列。|
|observeBreakMain|两个分支的同笔先后次序和不要求补缺口成立。精确定义是反向且“转折已锁存 **或** 起价并列且破 base”，不是对任意畸形栈无条件执行“起价相等只能看 base”；闭式读法的入口条件见 R5。081:20 是读者所写，:22、:24 是作者认可；归属正确，例子不等于全部算法原句。|
|segmentBreak|先分侧、左末及新首判缺口、旧臂分派成立；还需后侧前三笔方向、共交与 leftTip 突破门。|
|splicePen?|保起换止、异类分型和间隔检查成立。**“原始首 K 线间隔至少 3”错误**：比较 LocalFractal.first，计合并后序列，不是原始 K 线下标。对照 Fractal.lean:35 至 47、54 至 56。应说“两分型在合并 K 线序列上的首下标相差至少 3”。|
|markFirstAbsorb|从指定游标记最后符合侧向或等价的反向笔，遇确认停止；生产调用初始 i=1、last=0，返回后侧全列的零基偏移。079:60 只证具体并入。|
|editConfirmOnce|从 j 起取 a、夹笔、b，用 a.contains b，拼接**成功**才净删 2，失败原样；次数至多一次，无递归吞并。函数为定位 j 而递归仍属正常。079:64 是实图例，不是等边或次数公理。|
|atTimeMain|该前缀中取较短合格候选，元组的第 1、2、4、5 项说明正确。**第 3 项实际是 rest.length，即本前缀的后侧末笔下标**。只有胜者第一次确认的最短前缀上才是确认时刻；裸函数随意给更长前缀不成立。scripts/Clock.lean 在同一链取 6、8 笔时段长都为 3，返回下标分别为 2、4，内核通过（logs/clock-check.exit）。宇宙多态成立。|
|nextSegment|两种竞序、指定起点而非全局极值、最长合法开放回退均符实现。单次调用只出一段，不承载后续工作列编辑。|
|segmentTrace、walkMain|确认消费至少三工作笔，开放行无后继；按 pos 投回、原切片不成则跳过、非主走旧 walk 均成立。第一种且编辑条件成立才传约化余列，不是每次确认都要并两笔。|

**§5.6 台账逐句。** 建议稿不是补丁已改文件。

* B-6 第一部分的“笔表加起点、标准特征判缺口、分界两侧不跨界”支持。第二部分的竞序、第一种两种基准、原切片重建是实现事实；“确认后执行两项并入”须改为“第一种确认后按条件尝试两项并入”；复用的是基本单向 contains，特征列取其对称闭包。三非主结果不变获 R2 支持，anyThreePens 无缺口不一定调用 observeBreak。K 线跳空处理是项目选择，064:26 另列突然逆势缺口当段，故不能说是原文唯一法。字面靶 b6_case1IgnoreBoundaryBanEquivLiteral 确只比较受限情形下同一原分界位置有无顶分型（PenAndSegment.lean:294 至 298）。最后的“已裁”只能在正式裁定合入后登记。
* B-9 第一部分的主配置先后次序正确；非主是保留原来的**各自路径**，不是每个输入都进 observeBreak。切点、实际包络、标准化端点三对象有别。两个 standardized…Literal 量化字面段/笔，不调用 segmentTrace；其反例不能当主线断链证据。对 :631 改称独立字面模型合实，segTakeThroughNewExtreme 包含首根创新极值笔而后截停；这个模型在多个字面靶间可共享，但与主线不同。见 OrderAndCenter.lean 的同名定义及 :857 起。
* B-2 第一部分把否证收回编码 071:32 的字面模型，不推给主线，支持。三段共交、相邻同向笔重叠按数据判定，不保证任意输入恒真；b2_upTripleNoBreakPriorLow 的充分条件还含相连、方向为上/下/上（OrderAndCenter.lean:470），并非裸价格不等式。建议 :90、:99 若改，也应保留对象与这些前提，不能声称本补丁已证明主线有字面反例。

## R10 与2500衔接

**复用的是 #2500 提供的那张笔表，不是自造另一反例。** 从 fm-pre-2500-design-audit/scripts/TraceCounter.lean 取原顶点 [9,5,8,4,12,5,9,7,11,4,6,1]、原取笔函数及对下标 4 的 moveHead。scripts/Counter.lean 在 #2500 终态叠加本步后以内核验出：每个元素仍为合法 Pen，但整个列表不共端；起点 0 输出两条 Segment，半开切片 [0,3)、[8,11)，方向都是下。中间不是连续原切片。parseSegments 的输出方向却是下、上，入口的方向整形不能当作原轨迹本来交替。见 logs/counter.log、logs/counter.exit。

主配置的已证版本如下，非主则只需 cfg ≠ .main：我用旧版证明里的 ofBreak、next_spec、walk_ok，将后两者限制在非主分支，得到任意笔表和任意起点的 nonmain_alternates，三个配置一次覆盖；见 scripts/Arms.lean、logs/arms.exit。
    
ChanExplore/SegLandPatchEquiv.lean:636

```lean
theorem patched_main_wellformed (pens : List (Pen P)) (start : Nat)
    (ch : pens.IsChain FM33.links) (hg : ∀ d', FM33.geometry d' pens) (hs : start ≤ pens.length) :
    let ss := segmentTrace .main pens start
    (∀ s ∈ ss.head?, s.firstPen = start) ∧
    ss.IsChain (fun s₁ s₂ => s₁.firstPen + 3 + s₁.more.length = s₂.firstPen ∧ s₁.a.dir ≠ s₂.a.dir) ∧
    (∀ s ∈ ss, s.firstPen + 3 + s.more.length ≤ pens.length) ∧
    (∀ s ∈ ss.dropLast, s.endedBy.isSome = true)
```

**原封不动直接叠加会坏在哪里。** scripts/init.sh 把指定 bridge-new 复制到 build/bridge/formal_math 与 build/combo/formal_math。第六步补丁在当前主干可直接应用，但在 #2500 终态不能原样 git apply（logs/init.log，第 254 行附近的 hunk）。三方对照只有同一个插入缝：#2474 的局部 walkMain 和 #2500 的顶层 alternateRanges_ends_inside。先接完 where 内的 walkMain，再放顶层声明；scripts/overlay.py 保留双方代码。#2500 的 Segment.toSeg、alternateRanges、parseSegments.go 原样保留。

组合后原版 Chan/Proofs/RealEndpoints.lean 的**直接报错声明**有两个（logs/combo.log）：
1. 私有 next_spec，:94 至 103。unfold nextSegment 后不再是无条件 findSome? 加 orElse 的旧表达式；.main 新分派使 found、cases 等步骤对不上。walk_ok 调用这个引理，原证明链因此不可交付；编译器没有把 walk_ok 单列成第三个直接错误。
2. 公开 parse_records_exact，:186。无法把旧 walk_ok 得到的 walk 链改写成任意 cfg 的 segmentTrace 链，因为主配置走 walkMain。对原句而言还有上述实质反例，不能只修 tactic。ofBreak 的前门仍排除错误首方向；后面的价格、塔、背驰帧等部分没有因这两个错误而需要削弱陈述。

**解耦实编。** 用同一个 scripts/Integration.lean 在 bridge-new 和合并后的 Segment 上分别实编，均退出 0（logs/lemma-{bridge,combo}.exit）。下面是实际通过的全部源码。第一条允许任意传入方向与段列。第二条除链交替外，还要表头方向与 d 匹配；公开 parseSegments 正是用头段方向作 d。若直接传反方向，单元素链也交替，但其首方向会被改写。第二条证明复用 #2500 原 go_ok 的归纳，不展开任何选段步骤。

```lean
import Chan.Defs.Base.Segment
namespace Audit6
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {P : Type _} [LinearOrder P]
def fields (x : Seg P) := (x.entry,x.exit,x.range,x.source)
theorem keep_fields (d : Dir) (xs : List (Seg P)) :
    (parseSegments.go d xs).val.items.map fields = xs.map fields := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    change fields {x with dir := d} :: _ = fields x :: _
    exact congrArg (List.cons (fields x)) (ih d.flip)
theorem equal_of_chain (xs : List (Seg P)) (d : Dir)
    (ha : xs.IsChain (fun a b => a.dir ≠ b.dir))
    (hh : ∀ a ∈ xs.head?, a.dir = d) :
    (parseSegments.go d xs).val.items = xs := by
  induction xs generalizing d with
  | nil => rfl
  | cons a rest ih =>
    have had := hh a (by simp)
    have hn : ∀ b ∈ rest.head?, b.dir = d.flip := by
      cases rest with
      | nil => simp
      | cons b bs =>
        simp only [List.head?_cons, Option.mem_some_iff]
        have hne := (List.isChain_cons_cons.mp ha).1
        rw [had] at hne
        cases hd : d <;> cases hb : b.dir <;> simp_all [Dir.flip]
    have tail := ih d.flip ha.tail hn
    change { a with dir := d } :: (parseSegments.go d.flip rest).val.items = a :: rest
    rw [tail]
    cases a
    dsimp only at had
    subst had
    rfl
end Audit6
```

作为下游验证，将组合副本 RealEndpoints 的整个 ParseExact 小节换成这两个引理，保留其它证明体与测试。全套 3,658 个构建任务成功，包含 ChanTest.Fm2500RealEndpoints（logs/combo-decoupled-all.log）。这是给定 bridge-new 的 61 个内容模块；其中缺当前主干的 Chan.Proofs.ScanLoopTight，并非将其删除。另将当前主干该文件在组合环境独立实编，退出 0（logs/combo-scan.exit）。完整实验源码在 scripts/Decoupled.lean；原模块开头对旧 parse_records_exact 的介绍属于应随拆分改掉的旧文案，不是新定理。

**两票的实际接缝。** 语义职责可解耦，不能照搬两个旧补丁文件。#2474 改 segmentBreak、nextSegment、segmentTrace 及辅助函数；#2500 改同一文件的端价投影和 parseSegments.go。Instance.lean 不需改源码。第六步文本补丁只带 Segment.lean，statement-lock.json、HISTORY.md、formalization.yaml 是落地时要同步的文件；B-9 的端点、包络、真实切段与字面否证必须合写，B-6、B-2 是本票的其它行。比对 #2500 独审 bridge-new-lock.json 给出的锁与组合受信审计输出（scripts/jointlocks.py、logs/jointlocks.log）：两票改动的锁**键名交集为空**。组合共 3,492 锁，对本票基准改 49、删 2、增 70；先 #2500 则再改 5、删 0、增 31，先 #2474 则再改 44、删 2、增 39。此数绑定实测组合，不要覆盖整份 JSON 或把锁数当作 CI 结论。

若 #2500 先落，#2474 要重定位上述补丁缝，按新端价出口更新自己的 M4 比较桥：旧 segLandParseSegments 只把 range/source 交 alternateRanges，不能直接证明现在的真实 entry/exit。保持 SegLand 的轨迹及有前提交替结论，在新基线上重算锁和 B-9。若 #2474 先落，#2500 保留已有 walkMain，接入终端转换，仅用这两个通用引理，不能带回旧 parse_records_exact；重算锁和 B-9，并复核任何依赖旧投影的桥。建议按证明职责拆分而非指定谁必须先合入，第六步本身没有完成任何一票的生产落地。

## R11 五句结论

|句|结果|可直接采用的表述及依据|
|:--|:--|:--|
|S1|支持但须加限定|SegLand 在 4 张实图、5 个正文讨论的改图及 17 个派生回归格上全部符合各自期望；旧主配置仅 19/26，错在第 79 课五格和第 81 课两张 g。见 R4。|
|S2|支持|在给定的合法笔链与起点条件下四项均有一般定理，旧主配置的 12 笔反例否决已确认段的延拓稳定；稳定约束追加后的整链而非重新解析 K 线，确定性指足量燃料，精确前提及管线缺口见 R3、R8。|
|S3|不支持|判例或结构性质可淘汰具体旧规则，不能推出六组写法各自唯一。第 12 项两种门均通过 26 格及四证明；第 14 项只淘汰不复验的那种递归。区间包含有闭边界依据，双端严格在 SegLand 底仍缺四项一般证明。见 R5、R6、R8。|
|S4|支持|就四个公开入口的行为而言，非主三个配置在任意输入上逐点等于基准；定义体、文档和锁当然有修改。见 R2。|
|S5|支持但须加限定|在实核 origin/main 的 60 个既有内容模块上，本补丁零告警编过，受信语句锁改 5、删 0、增 31；不能外推为未合入的 #2500 证明也原样兼容。见 R9、R10。|

## 审计人没有核的

执行命令与证据入口见 REPRO.md；各次编译退出码汇总于 logs/checks.log。未重跑作者 1 至 11 笔全量与 12 至 24 笔随机长链；独立枚举的价域、长度和分母见 R5、R7。未为 SegLand 的双端严格版本或其他递归版本补一般证明，未证明任意 penPivots 输出的几何桥。未运行生产引擎、旧形式包或远端 CI；没有作教义裁定或合入决定。

镜像分支为 wip/fm-pre-research-mirror，本地文末登记本报告完成版的推送回执。

镜像提交 SHA：`97945d29ffecb85b5ab116a436d20fb8f1d44184`。
