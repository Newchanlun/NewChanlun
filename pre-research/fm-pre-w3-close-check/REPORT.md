# W3 四票关票评论独立核对

#2590 BLOCK；#2591 BLOCK；#2592 BLOCK；#2593 BLOCK。阻断的是这版评论。四票已有的证明与见证不需要重做。

四份草稿取自 `a0c91b541e8a7ecb6db8bc0158ada4f42d4c1bf8`，SHA-256 全部与任务书相符，见 `inputs.sha256`。直接从主干 `dd7932dbf7db4ed7eda2ef49ecd91b632c0df1c7` 的 Git 对象导出 `formal_math`，树为 `1bbcfd433405168e0e75740bff0a38ccd597fd22`。[PR #2600](https://github.com/Newchanlun/NewChanlun/pull/2600) 的合入提交 `703d9e2c18c6b604016e41f6fcc149f0f4abe38e` 是该主干的祖先；[PR #2617](https://github.com/Newchanlun/NewChanlun/pull/2617) 的合入提交就是该主干。

在 OrbStack Linux 的 Lean 4.36.0 上，从外部模块按真实全限定名编译了 `PublicChecks.lean` 的 121 条 `#check @…`。它们包括表内用来作证的定理、见证及讨论用的定义和字段。完整签名见 `signatures.log`。另行做了两个反向检查：`prefix.log` 是照导语字面给基础定义套用证明命名空间时的错误；`private.log` 是乙组私有名不可导入的错误。`Consequences.lean` 的例证均通过；项目构建产物为 60 MiB，只读依赖已卸载。

## 四份末句的同一处替换

原句：「本票不需要台账登记。」

替换：「本票的证明 PR 不改台账。需要更新 `formalization.yaml` 或 `HISTORY.md` 的登记，由 `decl` 角色在 FM-12 至 FM-15 四票的收尾 PR 中合批处理。」

四票验收末条只确定有登记需求时谁来做，没有作出四张票逐票免登记的结论。尤其是 [#2590 合入记录](https://github.com/Newchanlun/NewChanlun/issues/2590#issuecomment-7487601037) 与 [#2591 合入记录](https://github.com/Newchanlun/NewChanlun/issues/2591#issuecomment-7487602511) 都明说：「票暂不关：涉及台账登记的收尾随 W3 的台账批次做。」把这两票的已记处置改报为免登记，按 (c) 阻断。#2592、#2593 仅凭验收末条不能证明必须改账，也不能证明免登记，故本句在这两票记观察；它们各有下列独立阻断项。

## #2590：BLOCK

| 票面项 | 声明存在 | 是否给出 | 签名核对 |
|---|---|---|---|
| 1. 两区间的公共价位 | 是 | 是 | 存在同一价位，同时满足两组闭区间不等式；端点版是两条交叉不等式。 |
| 2. 多区间的公共价位 | 是 | 是 | 同一点须在头项和每个余项内；端点版与两两重叠版均量化整表。`overlapsList?` 对空表为假。 |
| 3. 最小包络 | 是 | 是 | 分别证明包住头项、每个余项，任何其他这样的包络都包住它。 |
| 4. 五种相对位置 | 是 | 是 | `relPos_holds` 给存在，`relPos_eq_of_holds` 给唯一；`RelPos` 恰有五个构造子。 |
| 5. 量化保持重叠，不必保持缺口 | 是 | 是 | 保持方向正确；常值映射分别消灭向上、向下缺口。`mapBar_gap_reflect` 确为从像上的向上缺口推出原向上缺口。 |
| 6. 交区间成员 | 是 | 是 | 在交区间构造所需的重叠证据下，点在交内当且仅当在两个区间内。 |
| 7. 三段相接、单价相触 | 是 | 是 | 价序 `2,3,0,1` 给出相邻重叠而无三段公共点；两段相触的唯一公共价是 1。另一个三段例的唯一公共价是 2。 |

折线特例确在 #2593 第 6 项。[第一级记录](https://github.com/Newchanlun/NewChanlun/issues/2590#issuecomment-7484247040)是冻结 56、证出 56，含 51 条定理与 5 条见证。没有漏掉待证项，没有不可证报告。

除四票共有末句外，须改导语 (c)。照导语补前缀会得到不存在的名字，例如 `Chan.Proofs.OrderIntervals.relPos`；真实名字为 `Chan.Defs.Order.relPos`。表内证明和见证本身全部公开。

原句：「没有写命名空间的名字都在 `Chan.Proofs.OrderIntervals` 下。」

替换：「下表省略前缀的定理名均在 `Chan.Proofs.OrderIntervals` 下；区间运算、`RelPos.Holds` 和 `Quantizer.mapBar` 在 `Chan.Defs.Order` 下，见证已写全名。」

## #2591：BLOCK

| 票面项 | 声明存在 | 是否给出 | 签名核对 |
|---|---|---|---|
| 1. 确认关于前缀单调 | 是 | 是 | 对任意追加的尾部仍然已确认，前缀版还给出读数相等。 |
| 2. 确认后修订为零 | 是 | 是 | 对地址表中每个键的读数已确认时，整个测量等于 `⟨0, none⟩`，两个字段都覆盖。 |
| 3. 合法延拓与有限候选 | 是 | 是 | 与票面一样给定 `PendingCandidates` 实例，成员与可实现值双向对应。`values` 是列表；可用实例的无重复证据直接构造精确的有限集合。 |
| 4. 非因果函数反例 | 是 | 是 | 在 `History Unit` 上读整段长度，每个延迟 `k` 均不满足延迟因果性。 |
| 5. 修订无界例或上界 | 是 | 两者均给出 | 对每个 `n` 可选择旧历史和地址表，一次追加恰改写 `n` 项；固定地址表时不超过表长。 |
| 6. 延迟单调、有限样本版、极限唯一 | 是 | 是 | 从较小延迟推到较大延迟；前两种性质可限制到任意样本。极限稳定给出一个起点，使从该处起的每个有限窗口都稳定，并确定唯一极限值。 |

[第一级记录](https://github.com/Newchanlun/NewChanlun/issues/2591#issuecomment-7484248464)是冻结 27、证出 27。六项齐全。唯一阻断及逐句替换是上面的台账末句。

## #2592：BLOCK

| 票面项 | 声明存在 | 是否给出 | 签名核对 |
|---|---|---|---|
| 1. 对偶是对合 | 是 | 是 | 两次取对偶后通过 `embUndual` 换回，所得区间等于原区间；另有单射性。 |
| 2. 严格换价保持六种关系 | 是 | 是 | 重叠用已有的 `InterfaceLaws.mapBarEmb_overlaps`，其余五条均为所需的当且仅当。对偶保包含，互换两个缺口方向及两个严格升降方向。 |
| 3. 小模型及其与压缩的关系 | 是 | 是 | `common_bar_model` 对原表自身使用，就给出 `m ≤ 2n` 的逐项取像等式。`compress_sameOrderType` 保序型；固定格归约须先有同序型判定等价及小格全称成立。区间格是 `Fin (2*n+1)`；段表固定方向和跨度骨架，格是 `Fin (4*n)`。 |
| 4. 非自然谓词的反例 | 是 | 是 | `Fin 4` 上的表 `[[2,2]]` 有严格低于其低点的价位；压缩后没有。 |

[甲组读数](https://github.com/Newchanlun/NewChanlun/issues/2592#issuecomment-7484654240)：32 条中 27 条第一级证出、5 条移植。[乙组读数](https://github.com/Newchanlun/NewChanlun/issues/2592#issuecomment-7493691913)：3 条均移植。无数学待证项遗漏。

1. 导语的默认前缀把 `dualBar`、`SmallModel.compress` 也指向证明模块，实际都在 `Chan.Defs.Path`；`Fin` 是根命名空间的类型。(c)
   - 原句：「没有写命名空间的名字在 `Chan.Proofs.SymmetryBasics` 下（PR #2600）；段表版在 `Chan.Proofs.SmallModelSegs` 下（PR #2617）。」
   - 替换：「省略前缀的区间表定理名均在 `Chan.Proofs.SymmetryBasics` 下（PR #2600），段表定理在 `Chan.Proofs.SmallModelSegs` 下（PR #2617）；定义 `dualBar` 和 `SmallModel.compress` 在 `Chan.Defs.Path` 下。」
2. 设计归属与票史不符 (c)。[非作者评审前的立项稿](https://github.com/Newchanlun/NewChanlun/issues/2592#issuecomment-7481575487) 已以 `SameOrderType` 写归约；[冻结记录](https://github.com/Newchanlun/NewChanlun/issues/2592#issuecomment-7483955044) 把共同小表回嵌证书、自然性桥、反面见证及宇宙层修正归给设计评审。归约定理的外层签名不是单表取像等式，但 `BarImage` 的定义正是这个等式，不能让读者以为原目标没证。
   - 原句：「说明：小模型定理的陈述是「端点序型相同」这一等价关系上的归约，不是票面起点方案里「原表等于小表逐项取像」的字面形式；改写出自非作者的设计评审（https://github.com/Newchanlun/NewChanlun/issues/2592 上的冻结评论）。」
   - 替换：「立项稿已按端点序型写归约；非作者设计评审补入共同小表的回嵌证书、自然性桥和反面见证，并将原价格域放宽到任意宇宙层。把 `common_bar_model` 用在原表自身，便得到票面要求的逐项取像等式，所用小域为某个 `Fin m`，其中 `m ≤ 2 * n`。固定的 `Fin (2 * n + 1)` 用于全称检查，不要求整个搜索格嵌回原价格域。」

台账末句按共有替换改写。

## #2593：BLOCK

| 票面项 | 声明存在 | 是否给出 | 签名核对 |
|---|---|---|---|
| 1. 切点链诱导层状族 | 是 | 是 | `nestedCuts_laminar` 给出整个块族的 `Laminar`；其余两条给切点继承与跨层块的相离或包含。 |
| 2. 多级地址唯一 | 是 | 是 | 返回块号当且仅当该块覆盖该位置，同层覆盖块至多一个；无覆盖时为 `some none`，不是每个位置在每层都必有块。 |
| 3. 每块至少三段的计数界 | 是 | 按已披露前提给出 | `ThreeFold` 给相邻两行的三倍界；指数界还要求首行每块跨度至少 3，指数为 `r+1`。深度界另要求该行非空。 |
| 4. 对合、长度、相邻反向 | 是 | 是 | 双对偶经 `embUndual` 还原。两种变换的结果都是 `AltSeq`；将相邻方向定理分别用于这两个结果即可。 |
| 5. 折线判据 | 是 | 按冻结范围给出 | 已证相邻与三段重叠、成核，以及给定中心的局部第三类买卖事件；完整窗口延伸与正式事件定位明确移交 FM-20。 |
| 6. 三段交等于首末交 | 是 | 是 | 两对端点分别相等，无须先假定交非空；公共交存在也有单独的等价定理。 |
| 7. 来源跨度与形态 | 是 | 是 | 任意改来源不变的是所列方向、值域、端价方向、折线端点等形态；另以同一严格保序映射重标全部下标，给出先后关系等价及同方向同值域。 |
| 8. 两个反例 | 是 | 首项引用不全，次项给出 | `O1` 以底层交替为前提，对按首段方向粗化的切点行给奇偶判据，不自行给出一个偶数非末块实例。主干有切点 `[0,4,7]`、上层方向 `[.down,.down]` 的具体见证。第二个反例有真实共端、首段入口严格在值域内部、三段有公共交且末出口低于首入口。 |

[甲组](https://github.com/Newchanlun/NewChanlun/issues/2593#issuecomment-7484187828)冻结 18、第一级证出 18；[乙组](https://github.com/Newchanlun/NewChanlun/issues/2593#issuecomment-7488097279)冻结 40，照抄冻结证法的 1 条是 `nonzigzag_endpoint_criterion_fails`，余 39 条均由第一级证出。「39 条计入第一级」与「39 条公开定理」不是同一批：前者包括私有引理，后者包括照抄证明的公开反例。未发现需要新增业务定理的空缺。

1. 第 8 项第一个反例，草稿漏写 `Alternating xs` 与粗化口径，又用条件通则承接具体见证 (b)。[冻结评论](https://github.com/Newchanlun/NewChanlun/issues/2593#issuecomment-7487296377)确曾建议直接引用，归属没有错；主干另有可直接引用的见证。
   - 原句：「第一个：按非作者反例先行的判断直接引用主干已有的 `ChanTest.Fm10bParity.O1`（上层交替当且仅当非末块长为奇数），不另立定理。」
   - 替换：「第一个反例见 `ChanTest.SameLevelSearchLeadWitnesses.witness_odd_lead_nonfinal_upper_same_dir7`：七段交替折线按切点 `[0,4,7]` 以首段方向粗化后，上层两段均向下。一般判据见 `ChanTest.Fm10bParity.O1`：在底层方向交替、以首段方向粗化时，上层交替当且仅当每个非末块都是奇数长。」
2. 草稿末段确实点名了一个非公开声明，按本次逐名规则 (a) 记录。`AltBasics.lean:38` 是 `private theorem`，外部以 `Chan.Proofs.AltBasics.dir_flip_flip` 查询报 `Unknown identifier`；公开同题定理在 `DirectionReadersStructure.lean:91`。草稿对私有性和[先前独审放行](https://github.com/Newchanlun/NewChanlun/pull/2617#issuecomment-7496147747)的叙述都是真实的，不是主干缺证明。
   - 原句：「乙组冻结清单里的 `dir_flip_flip` 入库为文件内私有引理（与主干 `Chan.Proofs.DirectionReadersStructure.dir_flip_flip` 同题，独立核验放行）。」
   - 替换：「乙组冻结的方向翻转两次还原律以文件内私有引理入库，独立核验已放行；外部可引用的同题定理是 `Chan.Proofs.DirectionReadersStructure.dir_flip_flip`。」

台账末句按共有替换改写。第 8 项补入现成见证后，「没有未决项」就同时有逐行的公开依据。

## 编译过的推论

见同目录 `Consequences.lean` 的完整可执行片段，及 `consequences.log`。其中 `∃! k, k.Holds a b`、候选集的精确 `Finset`、单表逐项取像、两种变换后相邻段反向、底层交替时偶数非末块排除上层交替，均已由 Lean 验证。
