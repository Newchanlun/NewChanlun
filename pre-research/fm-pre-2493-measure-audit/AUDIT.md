# #2493 现行方向与准入门独审

## 一、总评

审计基线为 `405fb24662acd41e689149b9f3dd318ab6b2e6e9`。逐项结论如下。

## 二、R1 至 R9 逐项

### R1　支持，但须限定对拍范围

在空的私有产物目录按原参数清编，Lean 4.36.0，警告视为错误。7 个研究模块、26 个主干依赖与公理审计入口共 34 个模块通过；不是声称重建整个主仓。8 个源文件剥离嵌套注释后九类禁词零命中。审计程序按导入模块索引遍历环境的全部 thmInfo，不按名字前缀筛，1,187 项中 377 个名字含 `_private`，传递公理并集为 propext、Classical.choice、Quot.sound。56 个随附主干文件逐个与该提交 GitHub raw 响应直接比较，相同。见 logs/build.log、hygiene.log、bytecompare.log。

重新编译的 C++ 生成了与样本表逐字节一致的 50 条记录组。CrossCheck 的汇总命题是 `allSamples.all checkSample = true`；每条输入按三种规则、五种变体，核对全塔原始切点、深度、L0 覆盖数、有无 L1 核、有无 L0 逆向块、L0 九段升级数。样本是按分支特征挑的，不是 750 条独立折线。没有核对 zZone、各类信号、整塔逆向计数，也没有证明 C++ 与 Lean 对所有输入等价。EQ_OK 核的是程序自己的两个统计量，不是第二套 Lean 预言机。

### R2　支持，但必须保留同一段表、同一历史

五个被问声明全在固定主干。Signal/Phase.lean:21至29、36至39 的价格证书要求段内且上行 entry ≤ exit、下行 exit ≤ entry；等价端点允许。Dynamics/Divergence.lean:46至64 的 DivFrame.observed 更把每段的范围绑到原始闭跨度的极值，把 entry、exit 分别绑到同一历史的 source.first、source.last。不是研究者额外加的。对真正绑定的底层端点，只要严格反向，哪怕只有一段，整张表就不能装进该帧。研究一般定理 PartAConsumers:548 用的是当层输入首段 zigStart 和末段 zigEnd，在严格底层折线上正是原价；失去共端的高层不宜再将这两个凸包端称为原始历史端点。

实际接口是 Rule.coarsen → Stage.ascend → realize → LevelTower.stages? → Decomposition.ofTowerStage?（Level/Tower.lean:23至62；Signal/Phase.lean:92至106）。最后一步把 stage.items、marks 原样交给外部 certify，失败可返回 none，成功也不改方向。另给的 closingDir? 是底层收笔方向，不替换 Seg.dir。DivAnalysis 是调用方提供的「深度、历史到可选 DivFrame」函数；查固定树内 Lean 声明，没有自动把每座规范塔转成该分析器的主干实现（logs/callers.txt）。因此是两个真实主干接口在指定数据上不能无损接合，不是 Lean 理论自相矛盾，也不是 Rust 实盘的观测。

A6 定理对任意 rule、深度 1 的固定历史 hA6Pre ++ hA6Tail、任意 f，若 f.stage.steps 等于指定的 ysA6CurrQ，推出 False。第 2 号段标上，原价 12 到 6。A7 对另一固定历史、指定段表同理。不是「每条规则都会切出这座塔」，也不是「这个历史不存在任何帧」。A6:1247 与 A7:1362 对分析器另有前提：若返回帧，必须返回这张表；因为只能返回 none，trendEndClassify 经 confirmedCase? 失败，ConsolDiv 系列经 Option.any 为假。直接求 consolWindowPair 需要帧，现行一侧根本无函数入参。净方向一侧展示的是实验 anyBlockRule 与构造的帧，A6 有 reverseThird 真值；A7 只证明两窗存在，没有证明净方向 ConsolDiv 为真。原报告中「任何分析器上恒假」不能原样引用。

### R3　支持，但须区分窗口分类与规范塔的实际成交块

27 段见证的底层是严格交替共端 Zigzag。PartAConsumers:689至737 核内验证默认九段塔的 ValidDecomp 与 IsLocalCanonical。L0 原始切点为 0,3,6,10,13,17,20,23,26，尾余一段；L1 原始切点为 0,10。对照固定切分、范围、来源和两枢窗口 [0,3)、[5,8)，使用研究函数 relabelStageNet。**作者实际一次改了两段**：编号 2 的 [6,10) 从上改下，编号 4 的 [13,17) 从下改上，后者在两枢之间。本审另证仅改编号 2 也足够，见 formal_math/AuditOne.lean 与 logs/one.log。

现行前枢外缘 [0,48]、后枢 [30,44]，relPos 为 expansionUp，expandsWith 真，classifyTrend 为 none。仅改单段后前枢为 [0,24]，后枢不动，relPos 为 separatedUp，expandsWith 假，classifyTrend 为 some uptrend。none 不是名叫「扩展」的分类标签；扩展是另一个谓词的结果。两边使用合法的 Finished 对象，但其窗口是第 1 层 [0,8)，与规范塔下一行实际切出的 [0,3) 不同。证成的是同一可达层数据上主干谓词的受控翻转，未证生产自动选出该 Finished，也未证净方向是判行情对错的真值标签。

原文核对：固定树 docs/chanlun/text/blog 的 020:52 在第 94 行正文界之前；行首不是编者注，以下逐字引文内亦无行内注：「为方便起见，以后都把这些与中枢方向一致的次级别走势类型称为Z走势段」，同一行规定「n遍历中枢中所有Zn。」固定主干 Center/Center.lean:67至76 用首段方向筛覆盖段来计算 Z 段凸包。由此可知，编号 2 不再入选后，高点 48 不再参与。原文规定了取哪些段，并未在这里把每一粗化块的方向定义成净变化。

### R4　支持，但须区分段列、账本、力度三个输入

以下是重编求值，不是以构造样例的注释代替结果。底层均为严格 Zigzag，现行侧 ValidDecomp 与 IsLocalCanonical 为真；净方向侧是固定 L0 切点后改标的段列，未声称仍是一座主干首向规范塔。

|抽查|现行侧|净方向侧|范围|
|:--|:--|:--|:--|
|默认九段 23 段，第三类破坏|thirdAt 上为真，departureIndex 为 some 3，destroyed 真|假、none、假|PartAConsumers:764，回试块 [18,22) 实由 8 到 10|
|无上限 26 段，在线切块|firstOnlineBreakOrExpand? 为 some (4,false)，向下离开 some 3|均为 none|同文件 811；默认九段产生的 23 段底例上，第 1 层另调用无上限 rank 也从 some 0 变 none|
|第三买与震荡点|isThirdBuy 真；另例震荡买假、卖真|假；震荡买真、卖假|同文件 831至872：手配 marks=[0]、空 completed、用凸包端点作价格证书；不是同源历史的 DivFrame|
|第一、第二卖点|第一卖假，第二强度 none，第二卖假|第一卖真，强度 some intermediate，第二卖真|同文件 907至995：36 段实塔段列，另配任意块均给分的 anyBlockRule、指定账本、恒真力度判断。收笔方向在两边取同一塔|
|走势形成前瞻|TrendFormingProspect 向上、切点 6 为真|假|同文件 1002至1035；30 个价格点即 29 段，窗口 [0,4)，[18,25) 逆向|

因此不能把这个表当作所有生产买卖点的端到端误报或漏报清单。未见 A4 为六种一二三类买卖点及其全部镜像逐个给出实盘分析器见证。
