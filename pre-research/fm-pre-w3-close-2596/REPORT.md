# BLOCK

草稿提交 `f24aa75701db70461ba8df3f2118cfb72a72dc4a`，文件 SHA-256 `3f8f02873310de6e1649bc18930df4847ab6e64eb6b6af6801011076e2c68090`。被核主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`，与 #2621 合入头有相同的 `formal_math` 子树 `610942d8f906f1b06d19ac3b4ede003baf2c56b5`。OrbStack Linux 在只读依赖上使用 Lean 4.36.0，重新编译 52 个本仓依赖模块；逐名比对草稿点出的 87 个不同声明，连同计数涉及的其余定理和辅助映射，在独立导入文件中执行 125 个全限定 `#check @`，全部成功。见同目录 `Check.lean`、`签名.txt`、`边界.lean`、`边界.log`。两次只读绑定已卸载。

## 逐行核对

| 草稿行 | 判定 | 决定性证据 |
|---|---|---|
| 3、7、19、32 | 提交与 PR 正确 | #2600、#2607、#2617、#2620、#2621 均已合入，合入提交依次为 `703d9e2`、`47b8cdd`、`dd7932d`、`a6d3534`、`37cb70a`。 |
| 11 | 确实给出 | 单射、值域包含与逐值满射共同得到恰为四值；四状态穷尽。 |
| 12 | 确实给出 | 对每个状态，在老笔规则与自然数价格下存在无包含输入；草稿的存在断言不要求对每个规则可达。 |
| 13 | 确实给出 | 六种改变与四种保持分开，三条跳转见证与有条件的一步定理不冲突。闭包和延伸方向均带前后有值、追加后整列无包含及一步结构条件。十个实例取老笔和自然数，实例定理不额外见证 `oneEvent091`。持续性只要求追加前有值、追加后整列无包含。与 B-7 第 548 行的订正文义一致。 |
| 14 | 数学结论有据，来源阶段须分开 | [立项初稿](https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7483369313)只有两条从构造出发；[冻结记录](https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7483823169)明确另两条由主控新增。从无包含推出禁格的全称命题被否定，不是所有输入都违例。四条正向签名以整个追加后序列为规范化输出、前后状态有值为前提；两个原始时钟反例均由延伸跳到反向构造。 |
| 15 | 确实核过 | [#2617 非作者复审](https://github.com/Newchanlun/NewChanlun/pull/2617#issuecomment-7496147747)沿用公开同题检查通过结论；AltBasics 中的私有翻转引理不属于第一组的公开同题。 |
| 23、24 | 确实给出 | 三个构造声明是结局类型、可选结局、构造中布尔值；两个阶段声明是三值类型和固定起点的可选阶段。 |
| 25 | 确实给出 | 所列 17 个名字恰为 17 条公开定理。其中 8 条谈结局与构造中，另 9 条谈各阶段判别、起点、在界内保持有值及转移。完成指向同侧事件，失败指向反侧；中间吸收只到段表末。 |
| 26 | 确实给出 | `outcomeEq` 和 `rhythmEq` 分别先 `Option.map outF`、`Option.map rhF` 再与主干逐点相等，`insideEq` 为布尔值直接相等。四条互逆律加这三条等价，共 7 条；不是代码或所有中间函数相等。 |
| 27 | 确实给出 | 四条具体见证分别检验成功失败边界、同一切点换观察起点、越界与非一类起点等分支、相触而非严格三类买点。 |
| 28 | 只给出区间和边沿 | 分型版作为本批对照，不新增正确。两个签名分别只返回区间与价格；B-27 也只登记区间和边沿。若用「够用」概括整句 `108:18`，会遗漏 B-36 对项目选定站稳条件的反例。应把对定义够用说清，而非扩大本票。 |
| 32、36 | 确实给出 | 三轮分别是固定最近点、只给两个具名策略、开放选择函数。前两轮各自文件封闸通过但策略口径未满足，第三轮修文档后冻结。两个构造子为 `latestPoint`、`active choose`；`latestActive` 是具名活动策略。 |
| 37 | 带前提，比草稿弱 | 成功换起点才谈不变性；与固定读取器比较的是策略选中的起点，不能取原分解一律比较。从先前或当下一类点起到段末才保证有值。`faithful_unique_of_not_both_active` 的原概括正确。两条无重叠定理在指定切点比较两个选项，不证策略相等，也不保证存在起点。内核另验：`extended` 切点 18，最近点读底而原固定起点无值；切点 0 满足 `NoOverlap`，两策略起点均无值。表示定理是固定分解与力度下的充要条件。 |
| 38 | 九个点名均存在，一处结论对象错置 | `stranded` 第一个时间窗说枢不再是最近枢；第二个时间窗说起于 8 的买侧构造到末端仍为 `forming`。结局属于构造，不属于首枢。其余判例均是特定样本，完整原始读数在替换行。总共 10 条，第十个未点名的声明是 `Four.points`。 |
| 40 | 前半正确，后半不符 | 三组有最终结论；[第一轮报告第 34 行](https://github.com/Newchanlun/NewChanlun/blob/9a8613bbd9d509a588640030856d8b399e53cabf/pre-research/fm-pre-w3-l0-penstate/REPORT.md#L34)原有“不可证报告（4 条，均已证实陈述为假）”。无最终未决项不等于没有过报告。 |
| 44 | 阶梯顺序正确，移植来源列窄 | [第二、三组读数](https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7494184486)把 7 条等价定理指向对撞稿、4 条见证指向封闸独审稿，不能把所有移植都归于反例先行或设计评审。 |
| 48 至 58 | 十行各格通过 | 下表列出五张票读数与已发布结论；冻结合计 273，冻结内移植或照抄 68，表外另有 11。 |
| 60 | 通过 | 第一级 4 条失败均有内核反例，未升档；第二轮另冻结带规范化前提的新陈述并证出全部 4 条。 |
| 61 | 尝试数正确，通过数应明写 | 第二、三级均没有需要进入的条目，因此每级尝试 0、通过 0，无通过率分母。 |
| 62 | 不符 | 四组读数各有 7、3、3、1 条在同一级第二次才证出，即 14 条；201 条成功中另 187 条在第一次证出，不能把 4 条始终未证出的原命题也说成第一次证出。 |
| 63 | 通过 | 冻结前撤换的原签名不计尝试；冻结后的替代陈述，以及另行冻结的反例见证，各依其所在行计数。[第一组冻结](https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7483823169)与[#2593 甲组冻结](https://github.com/Newchanlun/NewChanlun/issues/2593#issuecomment-7483660688)有原始例子。 |
| 67 | 通过 | #2620 的实际差分及主干 B-7、B-27 登记相符；#2607 先登记固定起点五个声明，#2620 再登记整段六声明与笔状态三项。#2590 至 #2593 的结论与关票评论均说明无各自另外的台账改动，#2600、#2617 也确未改两份台账。 |

## 阶梯逐项复算

同一冻结陈述的级内重试不增加“尝试条数”。表中末列为成功项中第二次证出的条数。

| 读数与对账 | 冻结 | 一级尝试 | 一级通过 | 一级未证 | 冻结内移植或照抄 | 一级第二次才证出 |
|---|---:|---:|---:|---:|---:|---:|
| [#2590 ](https://github.com/Newchanlun/NewChanlun/issues/2590#issuecomment-7484247040) · [结论](https://github.com/Newchanlun/NewChanlun/issues/2590#issuecomment-7497199837) | 56 | 56 | 56 | 0 | 0 | 7 |
| [#2591 ](https://github.com/Newchanlun/NewChanlun/issues/2591#issuecomment-7484248464) · [结论](https://github.com/Newchanlun/NewChanlun/issues/2591#issuecomment-7497201039) | 27 | 27 | 27 | 0 | 0 | 3 |
| [#2592 甲](https://github.com/Newchanlun/NewChanlun/issues/2592#issuecomment-7484654240) · [结论](https://github.com/Newchanlun/NewChanlun/issues/2592#issuecomment-7497202122) | 32 | 27 | 27 | 0 | 5 | 3 |
| [#2592 乙](https://github.com/Newchanlun/NewChanlun/issues/2592#issuecomment-7493691913) · [结论](https://github.com/Newchanlun/NewChanlun/issues/2592#issuecomment-7497202122) | 3 | 0 | 0 | 0 | 3 | 0 |
| [#2593 甲](https://github.com/Newchanlun/NewChanlun/issues/2593#issuecomment-7484187828) · [结论](https://github.com/Newchanlun/NewChanlun/issues/2593#issuecomment-7497203330) | 18 | 18 | 18 | 0 | 0 | 0 |
| [#2593 乙](https://github.com/Newchanlun/NewChanlun/issues/2593#issuecomment-7488097279) · [结论](https://github.com/Newchanlun/NewChanlun/issues/2593#issuecomment-7497203330) | 40 | 39 | 39 | 0 | 1 | 1 |
| [#2596 第一组第一轮](https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7484765227) · [冻结](https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7483823169) | 17 | 17 | 13 | 4 | 0 | 0 |
| [#2596 第一组第二轮](https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7489350250) · [冻结](https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7485586502) | 4 + 6 | 4 | 4 | 0 | 6 | 0 |
| [#2596 第二、三组](https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7494184486) · [冻结](https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7485156251) | 17 | 17 | 17 | 0 | 0 | 0 |
| [#2596 后续](https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7497917756) · [冻结](https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7497526433) | 43 + 10 | 0 | 0 | 0 | 53 | 0 |
| 合计 | 273 | 205 | 201 | 4 | 68 | 14 |

#2596 第一组首轮已证的 13 条全在第一次，见同目录原始报告的逐条表。冻结内总数按版本计：273 = 205 + 68，不是去重后的命题数。第二、三组表外的 7 + 4 不再计入冻结合计。

## 待办与验收

第一组的四项待办都有定理、见证或公开同题核验。第二、三组的八步确有材料；草稿只写两个 PR 号与等价结论，没有把对撞、独审、锁差分、七步及非作者核验对回验收第二条。这是关票评论漏对，不是仓库缺证，也不是必须逐链接复述每条历史。按同目录《逐句替换》第 19 行补齐。后续节点的[第三轮对撞](https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7497364732)、[封闸](https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7497526433)、[锁加 36 项与定义 PR](https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7499127453)、[证明 PR](https://github.com/Newchanlun/NewChanlun/issues/2596#issuecomment-7500726675)也齐全。#2296 两次入锁前预告可回查 [五声明](https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7485341681)、[六声明](https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7497536511)。验收第三条的 0 次尝试足以推出 0 次通过，但按票面补出两个数最清楚。

## 观察

`091:34` 的六种连接与四种保持不可再合称十种原文连接。现稿第 13 行已经分开。第 38 行没点名 `Four.points` 本身不是虚报见证数量，补进替换行是为使 10 条可逐条追溯。无须改业务分支或补证明。完整原句与整行可贴替换文本见同目录 `逐句替换.md`。
