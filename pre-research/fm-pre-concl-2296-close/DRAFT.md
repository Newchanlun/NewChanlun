## 冻结收尾结论（2026-12-08）：声明基线已封，票面三条验收不是全满足

记录人：#2293 主控（Claude Fable 5.2）。本票在 2026-12-07 经用户同意收窄为「证明阶段的声明基线」（[范围评论](https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7483850385)）。当时定的关票前三件事已做完，非作者封闸复核在主干 `dacdab9ead1f96e4abd55bf39a8cc9207fd17d37` 上裁定 `PASS`。按票面原文，三条验收依次是满足、部分满足、不满足；没有满足的部分由 #2598 承接。是否关票由票主定，本结论只报事实与去向。

### 一、基线

- 提交：主干 `dacdab9ead1f96e4abd55bf39a8cc9207fd17d37`。
- 声明锁：`formal_math/statement-lock.json`，3564 条，SHA-256 `20b6a9b35e37a6682d9355c8f33116b5f5c092883f99bd533ebb784541ecff9b`。
- 冻结的字节：上述声明锁；`formal_math/Chan/Defs/`、`formal_math/Chan/Hypotheses/`、`formal_math/Chan/Audit/Literal/` 的源码；`formal_math/formalization.yaml` 与 `formal_math/HISTORY.md`。
- 此后改受锁声明的陈述或定义体，一律走 `decl` 角色的 PR 与非作者声明评审；证明层（`Chan/Proofs/`、`ChanTest/`、`ChanExplore/`、`ChanDyn/`）在这条基线之下做，不改它。
- 不在基线内：全节点蓝图与 `ChanChallenge` 的业务清单。票面目标把它们列为冻结对象，现在都没有，见第六节。

### 二、关票前三件事

1. 二类买卖点入口：[#2597 结论](https://github.com/Newchanlun/NewChanlun/issues/2597#issuecomment-7486101150)。现行 `Chan.Defs.Signal.secondStrength?`、`isSecondBuy`、`isSecondSell` 的陈述与定义体不改，限定为已有本级一类点之后的子入口；没有本级一类点时的入口，候选并列登记，本次不新增受锁声明。限定文字由 PR #2606（合入提交 `dacdab9ead1f96e4abd55bf39a8cc9207fd17d37`）写进三者的文档串与台账 B-10，声明锁零差分。
2. 候选只落地了一部分的口径与 `F2`：PR #2601（合入提交 `a4984f9c1204ea7bc6bc12c4c78be0175323e3f0`），逐条见[该评论](https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7486215327)。`F2` 的处置是维持现状。
3. 声明封闸：第一次审阅（主干 `4f151271be6c716cac7cea797d02f02b5a54b4cd`，[记录](https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7484524913)）裁定 `BLOCK`，唯一阻塞项是 `Chan.Defs.Base.parseSegments` 的一处引文归属，已由 PR #2601 订正。复核（主干 `dacdab9ead1f96e4abd55bf39a8cc9207fd17d37`）裁定 `PASS`，见第七节。

### 三、票面三条验收的现状

出处是[封闸审计](https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7482176753)（主干 `2a84466a7c39fa2648c9824e885c6e912e8103cd`）。审计之后，主干上改到声明锁、`formal_math/Chan/Defs/`、`formal_math/Chan/Hypotheses/`、`formal_math/Chan/Audit/` 与两份台账的提交是 PR #2595、#2601、#2606 三个，都只改文档串与台账文字，不改变下面三条的判定。

1. 架构与领域覆盖：满足。差额是没有全节点蓝图及声明映射，M20 没有业务模块，M21 的 `ChanChallenge` 只有构建锚。
2. 原典漏洞的机检反例与严格修复：部分满足。46 组里，按 `Chan/Audit/` 与 `Chan/Defs/` 两个目录计，反例与修复都有的 6 组，只有修复的 22 组，只有反例的 2 组，两者都没有定位到的 2 组，性质上不适用的 14 组；30 组的实际审核状态为空而目标是「已分离」。
3. 三个零、全部机械门禁与声明独审封闸：不满足。审计点名的是：字面层有声明用自由布尔作输入（例如 B-16 的 `DivergenceObs`，填三个布尔值即可构造所称分离）；有界终结的桥接定理把关键完成条件放在前提里；十六道机械门禁里第 7 至 10 道已按 #2312 的用户裁定改为报告，第 12 道没有定位到作业，第 5 道没有正式对象。其中声明独审一项，审计记的差额是 PR #2451 的验收之后有 197 个锁键变化而没有受审；这 197 个键现已由第七节的两次封闸审阅覆盖。其余几项没有变。

### 四、冻结输入第一类十四条的处置

编号同[冻结输入汇总](https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7471485952)第一类。十四条都不改受锁声明。前十二条的现状以封闸审计「乙」的逐条结论为准，这里只写处置。

| 号 | 事项 | 处置 |
|---:|:---|:---|
| 1 | 连接段读哪个方向量 | 现行不改（逐段读起笔）。其他读法并列登记，原文未定。 |
| 2 | 触边段读哪个方向量 | 现行不改（在线与后继确认都读起笔）。其他读法并列登记；不承诺在线成立后下一段一定确认。 |
| 3 | `F2` | 维持现状：`Decomposition` 的收笔字段与 `Seg` 不改，塔上性质的定理自带提取等式或衔接条件。另两种做法登记为未采用的候选（台账 B-4）。 |
| 4 | 四条恒假结论 | 作为已证事实登记，不改规则定义。要证明一类点可达，换到有见证的规则与输入。 |
| 5 | 创新极值的参照集 | 现行不改，不在 `Chan/Defs` 增加参照集参数。四种读法并列登记，原文未指定唯一参照集。 |
| 6 | 内部反转支 | 现行不改。现行调用下入枢窗为空，内部反转只能经再离窗返回；重叠标签的优先次序没有一般参数，登记为部分待选（台账 B-18）。 |
| 7 | 区间套右端点钉在当下 | 不新增受锁谓词。现行不担保每层右端都在当下。 |
| 8 | 有界终结的界 | 现行不改（跨层统一界）。按层界与指定层界不进 `Chan/Defs`；不能由单层活性推出跨层统一时限。 |
| 9 | 二类点入口 | 见第二节第 1 件。 |
| 10 | U-3 出核用端点还是极值 | 现行不改。两个开关只在独立模板 `BreakoutRetest` 上，没有接到正式一买与三卖的共同接口，登记为部分待选（台账 B-11）。 |
| 11 | 十二段例的单层让位 | 未启用，不称已有并列候选（台账 B-4）。 |
| 12 | 九段表示 | 普通九段的两套规则并列。扩展升级的上层表示按 #2476 的裁定是所评候选均未通过、问题仍未解决；途径二是否排除反向跳空、能否使用超过九段的前枢，仍待取舍（台账 B-1）。 |
| 13 | 带缺省值的参数位置 | 没有另行裁定。基线照现行签名冻结；改缺省值会改声明锁，须走 `decl` 角色的 PR。 |
| 14 | 力度的默认实例 | 不设默认力度（#2322 已裁）。 |

#2597 另留五件原文未定的事（没有本级一类点时的锚；回试破锚点极值又无盘整背驰时是否仍算二类点；认定的操作级别与观察起点；没有先导中枢时的强弱分档与跳开时的标尺；正深度多段块上反弹段与回试段的读法），都是登记，不是基线的一部分。

### 五、十六个声明的使用条件

第一次封闸审阅把 194 个现存差异键裁为 177 个适合、16 个带备注可以、1 个不适合（已订正）。16 个带备注声明的备注是使用条件，证明阶段引用这些声明时照此使用。以下照录审阅报告的表，未改写。

> |备注|完整声明名|使用条件|
> |:---|:---|:---|
> |甲1| `Chan.Defs.Level.IsLocalCanonical`、`Chan.Defs.Limits.CanonicalUniqueSpec` |塔顶只查起点 0。存在且唯一的是合法局部规范塔的切点，不是非空性或规则质量。接口律不成立可空真；满足接口律也可以只产生空塔。|
> |乙1| `Chan.Defs.Alt.Seg.entry`、`Chan.Defs.Alt.Seg.exit`、`Chan.Defs.Level.BlockRule.coarsen`、`Chan.Defs.Signal.DirectedEndpoints.directed` |抽象段只保证端价在包络内。粗化传首入口、末出口；证书绑定后方向不等式可导出。区间适配器可代填极值。要说实测或真实共端，另给行情来源或共端前提。|
> |乙2| `Chan.Defs.Base.parseSegments.go` |保留范围、来源、入口、出口，按传入首向整成交替；不对任意列表保留原方向。主配置要与原段映射相等，须带笔链条件。|
> |乙3| `Chan.Defs.Dynamics.DivGeometry.leaveAt`、`Chan.Defs.Dynamics.DivGeometry.consolWindowPair` |方向读端价次序，端价相等时没有净方向。主确认从枢起点出发时入窗为空，不是所有输入与两窗口都为空；内部反转与 U-3 不可用该接口代裁。|
> |丙1| `Chan.Defs.Base.observeBreakMain`、`Chan.Defs.Base.segmentTrace` |锁存器从合法扫描产生；直接传两个真值不证明行情已确认。主配置改写下一步的工作笔表，已确认前缀的稳定性不保证开放尾段或任意追加后的笔输入不变。|
> |丁1| `Chan.Defs.Level.cleanSplitRule` |洁净九段三分为并列表示，不替换默认。上层成核不是上层成块；与默认档逐候选相等须从 fresh 且非洁净升级出发。|
> |戊1| `Chan.Defs.Level.sameLevelSearchLeadRule` |可吸收前导并切出块，不是生成一类点的存在定理。低层委托、目标层搜首核、上层停止；目标深度 0 或 1 在报告所述深度 1 提取域均已有恒假定理。|
> |己1| `Chan.Hypotheses.DivReturnsToCenterHyp` |只冻结带判据的经验假设。判据须独立、在线且非空真才有解释力；恒假判据空真，捕获后件的判据能循环自证，真实盘整与趋势判据各有反模型。结论是后来越沿，不保证离散落核。|
> |庚1| `Chan.Audit.Literal.b7_penDecompUniqueLiteral`、`Chan.Audit.Literal.b7_penOnlineStateAlwaysSomeLiteral` |只冻结已证伪的字面命题作为否证靶，不得冻结为公理或正面待证目标。不同首端与相同首端都有唯一性反例；状态必有值有非空反例。|

审阅另指出锁值没变而语义随依赖联动的声明（例如 `Chan.Defs.Level.IsCanonical`、`Chan.Defs.Signal.Endpoints`、`Chan.Defs.Base.segmentBase`、`Chan.Defs.Dynamics.DivGeometry.consolWindows`），以及三个删除键的去向（`Chan.Hypotheses.DivReturnsToCenterStmt` 到 `DivReturnsToCenterHyp` 不是等价改名）。逐键裁定与这两部分在报告 `封闸审阅.md` 里。

### 六、带进证明阶段的义务与另票承接的差额

- 已登记为命题或规格、主干还没有证明的义务：照[冻结输入汇总](https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7471485952)第二类，本结论不重列。那份汇总以主干 `7e2a35d9e7` 为准；其后入库的结果（笔预算与六组不变量经 PR #2571，方向读取的定理与见证经 PR #2576）以各自票的结论为准。这些义务在蓝图里只能以规格、假设或待证义务的身份出现。
- 不挡本票、由 #2598 承接的七项：46 组机检反例与修复补齐；30 组审核状态登记；字面层自由布尔与自由数值输入的对照；全节点蓝图与声明映射；`ChanChallenge` 的业务清单；十六道机械门禁的现状登记；有界终结桥接定理的归属。
- #2597 研究与独审的定理、见证的入库：#2604。
- W3 线程在基线之上新增受锁声明的事（#2596，PR #2607，五个声明，只增不改）由它自己的声明评审承接，不在本结论的范围内。

### 七、封闸记录

- 历史上第一次正式的非作者声明验收是 PR #2451（头 `06e305cdcf64fa42abc6e916f07ee5dea053743f`，声明锁 3424 条）。其后改过锁的 PR 是 #2488、#2512、#2518、#2522、#2528、#2537、#2540、#2569，共 197 个差异键（新增 143、删除 3、同名变值 51）。
- 第一次封闸审阅（`gpt-6.2-astra`，`xhigh`，主干 `4f151271be6c716cac7cea797d02f02b5a54b4cd`）：`BLOCK`，阻塞项一处。
- 封闸复核（`gpt-6.2-astra`，`xhigh`，主干 `dacdab9ead1f96e4abd55bf39a8cc9207fd17d37`）：`PASS`。阻断条件是封闭清单五条，核的是：声明锁相对上次受审提交是否逐键相同；三个声明目录剥除注释与文档串后的源码是否逐字节相同；`parseSegments` 的引文归属是否已订正；PR #2601 与 PR #2606 改动的句子是否与声明、裁定相符；七步闸门是否通过。五条都通过；七步闸门总退出码 0，核得 132 个模块、3564 条锁行。复核另记一条清单外的观察：`formal_math/Chan/Defs/Signal/Phase.lean` 第 76 行的文档串仍写「是否收紧本字段留给 #2296 冻结时定」，而台账 B-4 已登记维持现状；这句旧文字没有被本票的 PR 改到，已转记到 #2598，随下一个改该文件的 `decl` PR 订正。证明阶段按台账 B-4 使用该字段。
- 档位：第一次审阅的报告写「总计划 §3.6 指定 #2296 正式封闸用 `max`」，依据的是证据分支上 2026-11-25 的旧副本。该条已于 2026-12-02 经用户改定为独审与封闸一律 `xhigh`，封闸与独审的区别是阻断清单更严。复核按现行条文做，没有用 `max`。上一条[转录评论](https://github.com/Newchanlun/NewChanlun/issues/2296#issuecomment-7484524913)末句说的「档位问题另行处理」即指此。

### 未核实

- 没有对整包声明做任意逻辑等价形式下的「零自由布尔、零结论入前提、零平凡存在唯一」核查；审计只报告了查到的实例。
- 封闸两次审阅核的是差异键与改动的句子，不是逐字重审全部 3564 条锁行与两份台账的全文。
- 没有核过从同一原始 K 线重建塔、两级账与力度分析器之后各候选入口的在线性与镜像等变（见 #2597 结论的未核实一节）。
- 100 对盲写对撞判为等价的定义对没有 Lean 证明，裁定不补证；分离路径是否最短没有核过。
- GitHub 托管环境上 `formal-math` 工作流不是必需检查；七步闸门的读数都来自 Mac 上 Orb 的独立运行。

### 证据

- 封闸审计：分支 `wip/fm-pre-research-mirror` 提交 `c0b5fc9289ed89dd1a59c8eb5ca220a1c1f244ae` 的 `pre-research/fm-pre-2296-seal-audit/`。
- 第一次封闸审阅：同分支提交 `3fe347463a765ac3c6c9ca6d3a2c469a3fecce8f` 的 `pre-research/fm-pre-2296-seal-review/`。
- 封闸复核：同分支提交 `0dc1e5cb568261cdae424739f20fb6b4a5b1f524` 的 `pre-research/fm-pre-2296-seal-final/`。
- PR #2595（`4f151271be6c716cac7cea797d02f02b5a54b4cd`）、PR #2601（`a4984f9c1204ea7bc6bc12c4c78be0175323e3f0`）、PR #2606（`dacdab9ead1f96e4abd55bf39a8cc9207fd17d37`）；#2597 结论。
