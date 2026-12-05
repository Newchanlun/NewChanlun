# 票 #2476 研究报告：九段与级别递归、升级在上一层的表示及两种升级判据

> 对应议题：`Newchanlun/NewChanlun#2476`
> 基准主干提交：`d30836a667445adfa75ea4193db4a38af032f03f`
> 工作目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-2476-nine/`
> 同步镜像分支：`wip/fm-pre-research-mirror`（目录 `pre-research/fm-pre-2476-nine/`）

## 一、结论汇总

1. **A 项（旧教义候选 `dropRule`）**：已按主干 `.chanlun/definitions/zhongshu.md` §4.4 至 §4.7 实现为 `BlockRule`（`NEW4/ChanExplore/DropNine.lean`）。已由 Lean 内核证明其满足规则级唯一占优（`DeterministicRule`）、合法块至少三段（`MinThree`）、顶层仅查起点 0 的规范塔存在且唯一（`TopZeroUnique`），以及全部五项 `InterfaceLaws`（`contracts`、`seeded`、`orderInvariant`、`mirrorInvariant`、`stable`）。
2. **B 项（四候选性质表与原文判例）**：
   - 四个候选（`carryNineRule CarryNineParams.default`、`splitNineRule`、`regroupRule`、`dropRule`）中，`carryNineRule CarryNineParams.default`、`regroupRule` 与 `dropRule` 均满足全部 8 项结构性质；`splitNineRule` 满足其中 7 项，仅在末窗不成核时违背 `InterfaceLaws.seeded`（内核反例 `k3dWitness`）。
   - 四处原文引处（`059:56`、`057:42`、`096:62`、`033:16`）经四步核对后，均未在文本中给出可唯一还原全部线段端点的数字序列，故不造数；`057:32` 与 `057:42` 已基于原文给出的硬数值约束（`z1.core.lo = 4087` 且 `s5.range.hi ≤ 4077`）证出全称符号定理 `lesson57_not_nine_extension`（第 56 段严格脱离核，不走九段同核通道）；其余三处作定性对照。其中 `059:56` 与 `096:62` 位于各自博文 `---------↑正文---------` 之后（属缠师当日解盘补记），`057:42` 与 `033:16` 位于正文界之前且无注。
   - 按「由数学决定」的判法：在定性对照上，`carryNineRule CarryNineParams.default` 在九段延伸后不产生上层中枢，与 `033:16`、`059:56`、`096:62` 不合；`splitNineRule` 在结构性质上违背 `InterfaceLaws.seeded`；`regroupRule` 与 `dropRule` 均通过全部 8 项结构性质，但在末窗不成核的 1% 至 2% 场景下各有取舍（前者延至 11 段保上层 3 段，后者在 9 段截断并丢弃不成核尾窗），故二者之间不应由本票替原文独断，应作为候选保留并明确分歧条件。
3. **C 项（四候选在第 0 层以上的关系）**：已证无九段窗口时四候选在所有层（L0、L1、L2 及更高层）完全一致（`c_noNine_tower_all_four_eq`）；在洁净九段域（凡九段同核窗口均满足 `nineAt` 且中末子窗皆成核）上，`splitNineRule`、`regroupRule`、`dropRule` 在所有层完全一致（`c_clean_tower_all_levels_eq`）。同时给出全部 6 对候选在第 1 层切点行（`cuts[1]?`）上的最短分歧内核见证（`c_all_six_pairs_l1_divergence_witnesses`）：`carry` 与其余三者在 13 段（`0..5`）分歧，`split` 与 `regroup`/`drop` 在 13 段（`0..5`）分歧，`regroup` 与 `drop` 在 15 段（`0..6`）分歧。
4. **D 项（两种升级判据的一致域）**：已形式化「按定义构造」（`ConstructiveUpgrade`，锚 `017:38` 正文与 `017:762` 公告复习）与「按延续定理排除」（纯几何窗版 `ExpansionPairWindow` 与现行带 9 段帽 `Path2Window`，锚 `020:44`、`020:58`）。已证长度小于 9 时构造恒为假（`d_constructive_false_of_lt_nine`），给出双向充分条件定理（`d_sufficient_expansion_imp_constructive`、`d_sufficient_odd_adjacent_core_disjoint_imp_expands`）与双向最短内核见证（`d_bidirectional_shortest_witnesses`：扩展成立而构造不成立最短为 7 段 `dExpOnly7`，且即使长度达到 9 段仍有凸包分离反例 `dPath2FailGe9`；构造成立而无扩展最短为 9 段 `k6Pure9` 与 `k6General9`）。在全枚举范围内，途径二触发块中约 46% 至 68% 拿不出三组构造（长度 9 至 14 时），序列级并集不一致率在 63.6% 至 89.2% 之间。
5. **E 项（途径二扩展在上层的表示）**：已证任意途径二块长至少为 7（`e_path2_min_len_seven`），从而把所有途径二块一律拆成 3 个上层段的 `BlockRule` 在算术上必然违背 `MinThree` 与 `InterfaceLaws.seeded`（`e_no_minThree_triSplit_of_lt_nine`）。给出正面二段候选 `expandTwoRule`（途径二按前后两枢切为 `[i, n0)` 与 `[n0, j0)` 两块），全部 8 条性质已获内核证明，但单次途径二只产出 2 个上层段，尚需第 3 个上层段重叠才在上层成核（15 段 `expandTwoDepth2Witness15` 已达深度 2）。同时给出反面强三拆候选 `expandThreeRule`（切为 `[i, k0)`、`[k0, n0)`、`[n0, j0)`），精确证伪其违背 `MinThree`、`seeded`（7 段 `dExpOnly7`）与 `stable`（13 段 `expandThreeStableCounter13`）。
6. **F 项（枚举范围）**：主对比与 D 项全枚举覆盖 17 个域共 267,037,340 条交替共端序列（`0..5` 的 6 至 8 段、`0..4` 的 9 至 14 段、`0..5` 的 9 至 13 段、`0..6` 的 9 至 11 段），辅以 `vmax = 6`（12 至 16 段）定向搜证；G 项全枚举覆盖 26 个域共 267,086,102 条序列。共抽取 191 条代表样本（主枚举 155 条 + G 项 36 条）与 Lean 内核逐条对拍，分歧数为 0。
7. **G 项（偶数长块与第 1 层方向交替，对接 #2477）**：全部四个候选（以及 `expandTwoRule`）在第 0 层均会切出偶数长块，且各自的第 1 层段列均不保证方向交替。已由 Lean 证明充要桥接定理（`g_l1_alternates_iff_nonlast_blocks_odd` 与 `g_tower_l1_alternates_iff`）：在 `CoarseDirPolicy.firstSegment` 下，第 1 层段列严格方向交替当且仅当第 0 层每一个非末块长度都是奇数。已证精确算术下界：段数不超过 4 时四候选必无偶数长块（`g_no_even_block_of_len_le_four`），5 段 `gEvenBlock5` 达到下界；段数不超过 7 时四候选的第 1 层段列必然方向交替（`g_no_l1_non_alt_of_len_le_seven`），8 段 `gNonAlt8` 达到下界；`expandTwoRule` 则在 7 段 `dExpOnly7` 即提前破坏第 1 层交替。全枚举 267,086,102 条序列上，充要桥接定理零反例（`iffMis = 0`）。

## 二、`dropRule` 的条文对照表与所做选择

本节对照主干固定提交 `d30836a667445adfa75ea4193db4a38af032f03f` 的 `.chanlun/definitions/zhongshu.md` §4.3 至 §4.7（只读参考 `rust/src/theta_v0/classifier/recursive_tower.rs`），列出 `NEW4/ChanExplore/DropNine.lean` 的逐条映射与未说清处所作的实现选择。

### 2.1 条文到 Lean 对照表

| 旧教义条款 | 原条文要点（`zhongshu.md`） | Lean 实现位置（`DropNine.lean`） | 对齐状态与说明 |
|---|---|---|---|
| §4.3 扩展（中心定理二后半） | 前后同级别中枢核分离、波动区间相交构成高级别中枢 | `dropClass` 第 92 行（`earlyTimingPullback xs seed j && blockExtWithin 9 (xs.extract i j)`） | 复用现行 `Chan/Defs/Level/CarryNine.lean` 途径二判据 |
| §4.4（S-4）升级阈值 | 总段数满 9（3 段本体 + 6 段延伸），硬判据、不可配置 | `stepDropState` 第 51 行、`dropClass` 第 89 至 91 行（`cap := seed + 9`，查 `(Center.window? xs seed cap).isSome`） | 严格固定阈值 9，无额外可调参数，不叠加 `nineAt` 的三凸包交筛选 |
| §4.4 ③ 零波动前置 | 援引 `032:165`，没有波动的段不参与升级计数；旧教义注明本仓未实现 | `Center.window?` 沿段索引直接计数 | 未额外剔除 `lo = hi` 退化段（与现行 `Chan/Defs` 及 `recursive_tower.rs` 一致；底层 `Zigzag` 相邻端点严格不等自动非退化） |
| §4.5（附①）满 9 优先于中心定理一 | 延伸满 9 段立即升级，不再按中心定理一继续判延伸 | `dropClass` 第 90 至 91 行与第 93 行（满 9 段即走重切分支，不再向第 10、11 段延伸） | 严格对应，满 9 即截断 |
| §4.6（附②）数全部段数 | 阈值 9 数全部段数，不数同向 `Zn` | `seed + 9` 按 `xs` 全部段索引计 9 段 | 严格对应 |
| §4.7（Z-4）每 3 段重切与重算核 | 按每 3 段切成本级子中枢，各自按自身三段重算核；算不出核（条文写 `ZD ≥ ZG`）的子窗不产出 | `stepDropState` 第 53 至 57 行，对 `[s+3, s+6)` 与 `[s+6, s+9)` 分别调用 `Center.CanSeedCenter`；首窗 `[s, s+3)` 由 `firstSeedFrom` 恒成核 | 核心语义对应；端点采用 `Chan/Defs` 的闭区间 `ZD ≤ ZG` 而非条文字面严格开区间 `ZD < ZG`（见选择 6） |
| §4.7 上级涌现 | 「本级重切 + 上级涌现」，零跨级注入，上一级用同一套判据自己认 | `dropRule : BlockRule` 不区分层深 `k`，`LevelTower` 在每一层自动复用同一 `dropRule` | 严格对应 |

### 2.2 条文未说清处的实现选择

1. **超过 9 段时怎么切**：条文写「≥9 段升级时按每 3 段切成 `k` 个本级子中枢」，未规定流式在线扫描里何时截断。`dropRule` 采取「满 9 段即刻截断重切」：只要 `(Center.window? xs seed (seed + 9)).isSome` 为真，就立即把 `[seed, seed + 9)` 按 3+3+3 结算，之后状态进入 `.ready (seed + 9)` 从 `seed + 9` 重新起扫，单次升级只处理这 9 段，不把后续第 10、11、12 段合并到本次升级里。这是为了对齐 §4.5「满 9 段优先于中心定理一」并保证 `InterfaceLaws.stable`（前缀延拓后已确认升级块不被改写）。
2. **算不出核的尾窗 `[s+6, s+9)` 在本级与上一级如何记**：条文只说「算不出核的子窗不产出」，未定义在无空洞切点塔 `LevelTower` 中该三段如何安置。`dropRule` 采取「不产出且跳过内部重扫，按无空洞切点并作下一块前导」：
   - 当中窗成核而末窗不成核（`c1 = true, c2 = false`，底层 `Zigzag` 上唯一的失败分支，如 `k3dWitness`）：本级先产出 `[i, s+3)`，再产出 `[s+3, s+6)`，随后状态转 `.ready (s + 9)`，跳过 `[s+6, s+9)` 不在其内部重扫起核。若序列在 `s + 9` 后不再形成新块（如 9 段 `k3dWitness`），本级切点止于 `[0, 3, 6]`，末 3 段留在待分尾，上一级只看到 2 个段（不足 3 段不成上层中枢）；若 `s + 9` 之后形成新块并结束于 `e`（如 13 段 `l1SplitVsRegroupDrop13` 切出 `[0, 3, 6, 12]`），则该块从前一切点 `s + 6` 记到 `e`，被丢弃的 3 段成为下一块的前导段，上一级看到的是把丢弃窗并入下一块后的粗化段，而不是独立的第 3 个子中枢。
   - 当中末两窗皆不成核（`c1 = false, c2 = false`，仅非共端上层可能）：本级只产出 `[i, s+3)`，状态直接转 `.ready (s + 9)`，跳过 6 段。
3. **中窗 `[s+3, s+6)` 算不出核而末窗 `[s+6, s+9)` 成核时如何记（`c1 = false, c2 = true`，仅非共端上层可能）**：中窗不产出，状态置 `.emit2 (s + 9) (s + 9)`，把未成核的中窗并作末窗前导，产出第二块 `[s+3, s+9)`（长 6，内含末窗成核 `s + 6`，仍满足 `MinThree` 与 `seeded`）。
4. **前导段 `[i, seed)` 的归属**：与 `carryNineRule`、`splitNineRule`、`regroupRule` 保持一致，块首 `i` 到首个成核位置 `seed` 之间的不成核前导段并入第一产出块 `[i, seed + 3)`，保持无空洞切点且满足 `seeded`。
5. **途径一（满 9 段）与途径二（§4.3 扩展）的先后**：`dropClass` 先判 `(Center.window? xs seed (seed + 9)).isSome`，成立即走 9 段重切，否则才判 `earlyTimingPullback xs seed j && blockExtWithin 9 (xs.extract i j)`。由 `CommonLaws.window9_imp_no_earlyPullback_pub` 知，当 9 段窗口存在时，`j ≤ seed + 9` 上不可能出现 `earlyTimingPullback`，二者在 `≤ seed + 9` 内实际互斥，仅在 `j > seed + 9` 时九段截断优先于延后的途径二。
6. **子窗重算核的端点开闭口径**：`zhongshu.md` §4.7 原文写「算不出核心（`ZD ≥ ZG`）的子窗不产出」（严格开区间 `ZD < ZG` 才成核），而主干 `Chan/Defs/Center/Center.lean` 全包采用闭区间 `ZD ≤ ZG`（单点重叠亦成核）。`dropRule` 为在同一公理基座上与其余三个候选公平比较，复用 `Center.CanSeedCenter`（即 `ZD ≤ ZG`）。
7. **不附加 `nineAt` 三凸包公共交筛选**：条文 §4.4 至 §4.7 未要求在总段数满 9 之外另加三段凸包交筛选。在交替共端底层 `Zigzag` 上，九段同核自动蕴含三凸包有公共交（`Nine.lean` 已证），故此选择仅在非共端上层（第 1 层及以上）产生差异。

## 三、候选性质表

### 3.1 四候选结构性质对照表

注：规范塔采用 #2475 裁定的顶层仅查起点 0 口径（`IsTopZeroCanonical` / `TopZeroUnique`）；`InterfaceLaws` 五项均在任意 `List (Seg P)`（不要求方向交替）上全称量化。

| 性质 | `carryNineRule CarryNineParams.default` | `splitNineRule` | `regroupRule` | `dropRule` |
|---|---|---|---|---|
| 规则级唯一占优（`DeterministicRule`） | 成立：`PreTower.carry_det` | 成立：`ChanExplore.SplitNine.splitNine_det` | 成立：`ChanExplore.Regroup.regroup_det` | 成立：`ChanExplore.DropNine.drop_det` |
| 合法块至少三段（`MinThree`） | 成立：`PreTower.TopZero.carry_minThree` | 成立：`ChanExplore.SplitNine.splitNine_minThree` | 成立：`ChanExplore.Regroup.regroup_minThree` | 成立：`ChanExplore.DropNine.drop_minThree` |
| 顶层 0 规范塔存在与唯一（`TopZeroUnique`） | 成立：`PreTower.TopZero.z4_carry_all` | 成立：`ChanExplore.SplitNine.splitNine_topZeroUnique` | 成立：`ChanExplore.Regroup.regroup_topZeroUnique` | 成立：`ChanExplore.DropNine.drop_topZeroUnique` |
| `InterfaceLaws.contracts`（边界收缩） | 成立：`ChanExplore.CommonLaws.carryNine_contracts` | 成立：`ChanExplore.SplitNine.splitNine_contracts` | 成立：`ChanExplore.Regroup.regroup_contracts` | 成立：`ChanExplore.DropNine.drop_contracts` |
| `InterfaceLaws.seeded`（合法块含成核位置） | 成立：`ChanExplore.CommonLaws.carryNine_seeded` | **不成立**：反例见证 `splitNine_seeded_false_witness`（`k3dWitness`，末块 `[6, 9)` 不成核）；`splitNine_not_interfaceLaws` | 成立：`ChanExplore.Regroup.regroup_seeded` | 成立：`ChanExplore.DropNine.drop_seeded` |
| `InterfaceLaws.orderInvariant`（严格保序不变） | 成立：`ChanExplore.CommonLaws.carryNine_orderInvariant` | 成立：`ChanExplore.SplitNine.splitNine_orderInvariant` | 成立：`ChanExplore.Regroup.regroup_orderInvariant` | 成立：`ChanExplore.DropNine.drop_orderInvariant` |
| `InterfaceLaws.mirrorInvariant`（多空对偶不变） | 成立：`ChanExplore.CommonLaws.carryNine_mirrorInvariant` | 成立：`ChanExplore.SplitNine.splitNine_mirrorInvariant` | 成立：`ChanExplore.Regroup.regroup_mirrorInvariant` | 成立：`ChanExplore.DropNine.drop_mirrorInvariant` |
| `InterfaceLaws.stable`（已确认前缀稳定） | 成立：`ChanExplore.CommonLaws.carryNine_stable` | 成立：`ChanExplore.SplitNine.splitNine_stable` | 成立：`ChanExplore.Regroup.regroup_stable` | 成立：`ChanExplore.DropNine.drop_stable` |
| 五项合取 `InterfaceLaws` | 成立：`ChanExplore.CommonLaws.carryNine_interfaceLaws` | **不成立**：`ChanExplore.SplitNine.splitNine_not_interfaceLaws`（其余四项合取见 `splitNine_four_interface_laws`） | 成立：`ChanExplore.Regroup.regroup_interfaceLaws` | 成立：`ChanExplore.DropNine.drop_interfaceLaws` |

### 3.2 四处原文判例四步核对与对照表

所有引文均按固定主干提交 `d30836a667445adfa75ea4193db4a38af032f03f` 从 `docs/chanlun/text/blog/` 读取，并执行四步核对（① 行号、② 逐字、③ 在 `---------↑正文---------` 界之前且非行首注、④ 无行内注）。

#### 判例 1：`docs/chanlun/text/blog/059-第59课.md:56`

- **四步核对**：正文界在行 50（`---------↑正文---------`）。行 56 位于正文界**之后**（行 52 署名「缠中说禅：」、行 54 时间 `2007-06-14 15:33:09`，属缠师当日解盘补记，非读者提问、非行首注、无行内注）。
- **逐字引文**（行 56）：
  > 今天的走势没什么可讲的，昨天都已经描述得很清楚了。技术、心理、政策等压力，都需要在这里震荡消化。由于今天没完全补上缺口，因此该位置依然是短线的关键，当然，上面说的42-45的1分钟中枢，已经延伸9段，成为一个5分钟中枢了，后面具体的分析，在上面的文章里已经写了，就不再多说。深圳受到13700点的吸引，短线，能否站稳该线对大盘走向有极大的引导作用。
- **能否数字化**：不能。全文（含行 1 至 50 正文）只给出图表编号 42 至 45 与单点引用，未给出延伸 9 段各端点的价格数字；按要求不造数，仅作定性对照。
- **四候选定性对照**：
  - `carryNineRule CarryNineParams.default`：**不合**。9 段延伸块在上一层仅记成 1 个上层段，上一层没有中枢。
  - `splitNineRule`：**相合**。将 9 段拆为 3 个本级块，在上一层立即形成 3 段重合的上层中枢。
  - `regroupRule`：**在洁净九段上相合**（末窗成核时 9 段即拆成 3 块并在上层成中枢；末窗不成核时延至 11 段才升级，与字面恒在 9 段略有出入）。
  - `dropRule`：**在洁净九段上相合**（末窗成核时 9 段即拆成 3 块并在上层成中枢；末窗不成核时仅产出 2 块，上层暂不成中枢）。

#### 判例 2：`docs/chanlun/text/blog/057-第57课.md:42`（配 `:32`）

- **四步核对**：正文界在行 48（`---------↑正文---------`）。行 32 与行 42 均在正文界**之前**、非行首注、无行内注，四步全部通过。
- **逐字引文**（行 32 节选与行 42 全行）：
  > （行 32 末句）显然，这个的45、56，就构成了标准的次级别离开中枢与反抽中枢，而这1分钟中枢的区间是[4087，4122]，而56段只到了4077，所以这就是第三类卖点了。
  > （行 42 全行）显然，这10个线段，已经组成了一个更高级别的5分钟中枢，结合方式如下：（12+23+34）+（45+56+67）+（78+89+910），该中枢的区间是[4015，4122]。这一点其实由6这个第三类卖点的存在以及后面的背驰，就可以知道，这中枢级别的扩展，是必然的。
- **能否数字化与符号内核定理**：原文未给出 0 至 10 全部 11 个端点价格（仅给出 1 分钟中枢核心 `[4087, 4122]`、第 56 段高点 `4077` 与 5 分钟中枢区间 `[4015, 4122]`），故不能造出完整 10 段数值输入。但在不造任何缺失点位的前提下，Lean 内核已证全称符号定理 `ChanExplore.LevelRelations.lesson57_not_nine_extension`：凡满足 `Center.window? xs 1 4 = some z1`、`z1.core.lo = 4087`、`xs[5]? = some s5`、`s5.range.hi ≤ 4077` 的任意段列，必有 `¬ z1.extendsWith s5`、`Center.window? xs 1 10 = none` 与 `nineAt xs 1 = false`。
- **四候选对照**：
  - 符号定理表明，原文 `057:42` 并非 9 段同核延伸，而是「第 6 点三类卖点离开后的中枢扩展 + 3+3+3 结合」；四个候选在下标 1 处均不触发九段同核通道。
  - 若定性对照「扩展后由三组 3+3+3 构成 5 分钟中枢」：四个候选当前对途径二扩展都只记成单一上层块（不直接产出 3 个上层段），因此均未在途径二路径上于上一层当场形成中枢（途径二上层表示问题见第五节 E 项）。

#### 判例 3：`docs/chanlun/text/blog/096-第96课.md:62`

- **四步核对**：正文界在行 52（`---------↑正文---------`）。行 62 位于正文界**之后**（行 54 起为缠师 `2008-01-24 15:17:30` 每日解盘「4778点，多空抉择线」，非行首注、无行内注）。
- **逐字引文**（行 62）：
  > 技术上，如果你把今天13点40分前后当成所谓的1分钟第三类买点，那么至少你需要补习两个知识点，一个是线段分类中的第二种情况的处理问题，第二是如果线段延伸9段后，需要考虑的就不是1分钟中枢，而是5分钟中枢的问题，这里的次级别变成1分钟走势类型了。
- **能否数字化**：不能。原文无各线段端点数值，仅作定性对照。
- **四候选定性对照**：与 `059:56` 同型。`carryNineRule CarryNineParams.default` 上层无中枢，定性**不合**；`splitNineRule` 定性**相合**；`regroupRule` 与 `dropRule` 在洁净九段上**相合**（末窗不成核情形下与字面恒在 9 段成上层中枢存在上述边界差异）。

#### 判例 4：`docs/chanlun/text/blog/033-第33课.md:16`

- **四步核对**：正文界在行 52（`---------↑正文---------`）。行 16 在正文界**之前**、非行首注、无行内注，四步全部通过。
- **逐字引文**（行 16）：
  > 例如，5分钟级别的中枢不断延伸，出现9段以上的1分钟次级别走势。站在30分钟级别的中枢角度，3个5分钟级别的走势重合就形成了，而9段以上的1分钟次级别走势，每3段构成一个5分钟的中枢，这样也就可以解释成这是一个30分钟的中枢。这种情况，只要对中枢延伸的数量进行限制，就可以消除多义性，一般来说，中枢的延伸不能超过5段，也就是一旦出现6段的延伸，加上形成中枢本身那三段，就构成更大级别的中枢了。
- **能否数字化**：不能。纯理论定义条文，无具体价格数字，仅作定性对照。
- **四候选定性对照**：条文并列了两条要求：① 满 9 段构成更大级别中枢；② 每 3 段构成一个本级中枢。由预研已知（`k3dWitness`），九段同核时末三段可以不成中枢，两条字面要求在约 1% 至 2% 的序列上不可兼得：
  - `carryNineRule CarryNineParams.default`：**不合**（上一层只出 1 段，不成更大级别中枢）。
  - `splitNineRule`：**满足①但偏离②**（恒在 9 段拆 3 块并于上层成中枢，但末窗不成核时第三块不含本级中枢，违背 `seeded`）。
  - `regroupRule`：**守住②与上层成中枢，在末窗不成核处放宽①的段数**（升级在 9 或 11 段）。
  - `dropRule`：**守住 9 段截断与产出块必含中枢，在末窗不成核处放宽上层立即成中枢**（丢弃不成核子窗后仅出 2 块，不跨级硬凑第 3 块）。

## 四、每条定理的陈述原文

以下 96 条定理均为本次 `AuditAxioms.lean` 逐条通过公理核验（全部仅依赖标准公理 `{propext, Classical.choice, Quot.sound}` 之子集）的公开定理，陈述严格逐字摘自 `NEW4/ChanExplore/` 对应源文件，不作改写。

### 4.1 1. 现行默认档 carryNineRule CarryNineParams.default（含复用 + 新增五律）

#### (1) `PreTower.carry_det`（`NEW4/ChanExplore/Rules.lean:218`）

```lean
theorem carry_det : DeterministicRule D
```

#### (2) `PreTower.TopZero.carry_minThree`（`NEW4/ChanExplore/TopZero.lean:134`）

```lean
theorem carry_minThree : MinThree (carryNineRule CarryNineParams.default)
```

#### (3) `PreTower.TopZero.z4_carry_all`（`NEW4/ChanExplore/TopZero.lean:211`）

```lean
theorem z4_carry_all : TopZeroUnique (carryNineRule CarryNineParams.default) dir base
```

#### (4) `ChanExplore.CommonLaws.carryNine_contracts`（`NEW4/ChanExplore/CommonLaws.lean:1527`）

```lean
theorem carryNine_contracts (k : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!((carryNineRule CarryNineParams.default).rank k xs past i j).isSome ||
      decide (i < j ∧ j ≤ xs.length)) = true
```

#### (5) `ChanExplore.CommonLaws.carryNine_seeded`（`NEW4/ChanExplore/CommonLaws.lean:1541`）

```lean
theorem carryNine_seeded (k : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!((carryNineRule CarryNineParams.default).rank k xs past i j).isSome ||
      (decide (i + 3 ≤ j) && (List.range (j - i - 2)).any (fun n => Center.CanSeedCenter xs (i + n)))) = true
```

#### (6) `ChanExplore.CommonLaws.carryNine_orderInvariant`（`NEW4/ChanExplore/CommonLaws.lean:1604`）

```lean
theorem carryNine_orderInvariant {A B : Type u} [LinearOrder A] [LinearOrder B]
    (k : Nat) (xs : List (Seg A)) (f : OrderEmb A B) (past : List Nat) (i j : Nat) :
    (carryNineRule CarryNineParams.default).rank k (xs.map (Seg.mapEmb f)) past i j =
      (carryNineRule CarryNineParams.default).rank k xs past i j ∧
    (carryNineRule CarryNineParams.default).confirmed k (xs.map (Seg.mapEmb f)) past i j =
      (carryNineRule CarryNineParams.default).confirmed k xs past i j
```

#### (7) `ChanExplore.CommonLaws.carryNine_mirrorInvariant`（`NEW4/ChanExplore/CommonLaws.lean:1651`）

```lean
theorem carryNine_mirrorInvariant {A : Type u} [LinearOrder A]
    (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    (carryNineRule CarryNineParams.default).rank k (xs.map dualSeg) past i j =
      (carryNineRule CarryNineParams.default).rank k xs past i j ∧
    (carryNineRule CarryNineParams.default).confirmed k (xs.map dualSeg) past i j =
      (carryNineRule CarryNineParams.default).confirmed k xs past i j
```

#### (8) `ChanExplore.CommonLaws.carryNine_stable`（`NEW4/ChanExplore/CommonLaws.lean:1704`）

```lean
theorem carryNine_stable (k : Nat) (xs ys : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!((carryNineRule CarryNineParams.default).confirmed k xs past i j) || !(xs.isPrefixOf ys) ||
      (((carryNineRule CarryNineParams.default).rank k xs past i j).isSome &&
        (carryNineRule CarryNineParams.default).preferred k xs past i j &&
        decide ((carryNineRule CarryNineParams.default).rank k ys past i j =
          (carryNineRule CarryNineParams.default).rank k xs past i j) &&
        (carryNineRule CarryNineParams.default).preferred k ys past i j &&
        (carryNineRule CarryNineParams.default).confirmed k ys past i j)) = true
```

#### (9) `ChanExplore.CommonLaws.carryNine_interfaceLaws`（`NEW4/ChanExplore/CommonLaws.lean:1939`）

```lean
theorem carryNine_interfaceLaws : InterfaceLaws (carryNineRule.{u} CarryNineParams.default)
```

### 4.2 2. 单变量九段三分 splitNineRule（复用）

#### (10) `ChanExplore.SplitNine.splitNine_det`（`NEW4/ChanExplore/SplitNine.lean:1772`）

```lean
theorem splitNine_det : DeterministicRule splitNineRule.{v}
```

#### (11) `ChanExplore.SplitNine.splitNine_minThree`（`NEW4/ChanExplore/SplitNine.lean:1803`）

```lean
theorem splitNine_minThree : MinThree splitNineRule.{v}
```

#### (12) `ChanExplore.SplitNine.splitNine_topZeroUnique`（`NEW4/ChanExplore/SplitNine.lean:1838`）

```lean
theorem splitNine_topZeroUnique (dir : CoarseDirPolicy) (base : AltSeq P) :
    TopZeroUnique splitNineRule.{v} dir base
```

#### (13) `ChanExplore.SplitNine.splitNine_contracts`（`NEW4/ChanExplore/SplitNine.lean:1843`）

```lean
theorem splitNine_contracts (k : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!(splitNineRule.rank k xs past i j).isSome || decide (i < j ∧ j ≤ xs.length)) = true
```

#### (14) `ChanExplore.SplitNine.splitNine_seeded_false_witness`（`NEW4/ChanExplore/SplitNine.lean:1860`）

```lean
theorem splitNine_seeded_false_witness :
    evalTower splitNineRule k3dWitness.val = ([[0, 3, 6, 9]], [[(0, 2), (0, 3), (0, 3)]], false) ∧
    splitNineRule.rank 0 k3dWitness.val.items [3, 0] 6 9 = some 2 ∧
    splitNineRule.confirmed 0 k3dWitness.val.items [3, 0] 6 9 = true ∧
    Center.CanSeedCenter k3dWitness.val.items 6 = false ∧
    checkStageInterfaceLaws splitNineRule 0 k3dWitness.val.items k3dWitness.val.items
      ⟨id, fun _ _ => Iff.rfl⟩ [3, 0] 6 9 = false
```

#### (15) `ChanExplore.SplitNine.splitNine_not_interfaceLaws`（`NEW4/ChanExplore/SplitNine.lean:1870`）

```lean
theorem splitNine_not_interfaceLaws : ¬ InterfaceLaws splitNineRule.{0}
```

#### (16) `ChanExplore.SplitNine.splitNine_orderInvariant`（`NEW4/ChanExplore/SplitNineLaws.lean:472`）

```lean
theorem splitNine_orderInvariant (k : Nat) (xs : List (Seg A)) (f : OrderEmb A B)
    (past : List Nat) (i j : Nat) :
    splitNineRule.rank k (xs.map (Seg.mapEmb f)) past i j = splitNineRule.rank k xs past i j ∧
    splitNineRule.confirmed k (xs.map (Seg.mapEmb f)) past i j = splitNineRule.confirmed k xs past i j
```

#### (17) `ChanExplore.SplitNine.splitNine_mirrorInvariant`（`NEW4/ChanExplore/SplitNineLaws.lean:1025`）

```lean
theorem splitNine_mirrorInvariant (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    splitNineRule.rank k (xs.map dualSeg) past i j = splitNineRule.rank k xs past i j ∧
    splitNineRule.confirmed k (xs.map dualSeg) past i j = splitNineRule.confirmed k xs past i j
```

#### (18) `ChanExplore.SplitNine.splitNine_stable`（`NEW4/ChanExplore/SplitNine.lean:1892`）

```lean
theorem splitNine_stable (k : Nat) (xs ys : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!splitNineRule.confirmed k xs past i j || !(xs.isPrefixOf ys) ||
      ((splitNineRule.rank k xs past i j).isSome &&
        splitNineRule.preferred k xs past i j &&
        decide (splitNineRule.rank k ys past i j = splitNineRule.rank k xs past i j) &&
        splitNineRule.preferred k ys past i j &&
        splitNineRule.confirmed k ys past i j)) = true
```

#### (19) `ChanExplore.SplitNine.splitNine_four_interface_laws`（`NEW4/ChanExplore/SplitNineLaws.lean:1044`）

```lean
theorem splitNine_four_interface_laws {A B : Type u} [LinearOrder A] [LinearOrder B]
    (k : Nat) (xs ys : List (Seg A)) (f : OrderEmb A B) (past : List Nat) (i j : Nat) :
    let score
```

#### (20) `ChanExplore.SplitNine.s1c_topZero_tower_l0_collapse`（`NEW4/ChanExplore/SplitNine.lean:1585`）

```lean
theorem s1c_topZero_tower_l0_collapse (dir : CoarseDirPolicy) (base : AltSeq P)
    (tCarry : TopZeroDecomp (carryNineRule CarryNineParams.default) dir base)
    (tSplit : TopZeroDecomp splitNineRule dir base) :
    (tCarry.val.cuts = [] ↔ tSplit.val.cuts = []) ∧
    (∀ rowC restC rowS restS,
      tCarry.val.cuts = rowC :: restC →
      tSplit.val.cuts = rowS :: restS →
      rowS = expandNineSplits base.items rowC ∧
      collapseNineSplits base.items rowS = rowC)
```

### 4.3 3. 重切三块 regroupRule（复用）

#### (21) `ChanExplore.Regroup.regroup_det`（`NEW4/ChanExplore/Regroup.lean:578`）

```lean
theorem regroup_det : DeterministicRule regroupRule.{v}
```

#### (22) `ChanExplore.Regroup.regroup_minThree`（`NEW4/ChanExplore/Regroup.lean:609`）

```lean
theorem regroup_minThree : MinThree regroupRule.{v}
```

#### (23) `ChanExplore.Regroup.regroup_topZeroUnique`（`NEW4/ChanExplore/Regroup.lean:647`）

```lean
theorem regroup_topZeroUnique (dir : CoarseDirPolicy) (base : AltSeq P) :
    TopZeroUnique regroupRule.{v} dir base
```

#### (24) `ChanExplore.Regroup.regroup_contracts`（`NEW4/ChanExplore/Regroup.lean:652`）

```lean
theorem regroup_contracts (k : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!(regroupRule.rank k xs past i j).isSome || decide (i < j ∧ j ≤ xs.length)) = true
```

#### (25) `ChanExplore.Regroup.regroup_seeded`（`NEW4/ChanExplore/Regroup.lean:692`）

```lean
theorem regroup_seeded (k : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!(regroupRule.rank k xs past i j).isSome ||
      (decide (i + 3 ≤ j) && (List.range (j - i - 2)).any (fun n => Center.CanSeedCenter xs (i + n)))) = true
```

#### (26) `ChanExplore.Regroup.regroup_orderInvariant`（`NEW4/ChanExplore/RegroupLaws.lean:481`）

```lean
theorem regroup_orderInvariant (k : Nat) (xs : List (Seg A)) (f : OrderEmb A B)
    (past : List Nat) (i j : Nat) :
    regroupRule.rank k (xs.map (Seg.mapEmb f)) past i j = regroupRule.rank k xs past i j ∧
    regroupRule.confirmed k (xs.map (Seg.mapEmb f)) past i j = regroupRule.confirmed k xs past i j
```

#### (27) `ChanExplore.Regroup.regroup_mirrorInvariant`（`NEW4/ChanExplore/RegroupLaws.lean:1049`）

```lean
theorem regroup_mirrorInvariant (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    regroupRule.rank k (xs.map dualSeg) past i j = regroupRule.rank k xs past i j ∧
    regroupRule.confirmed k (xs.map dualSeg) past i j = regroupRule.confirmed k xs past i j
```

#### (28) `ChanExplore.Regroup.regroup_stable`（`NEW4/ChanExplore/Regroup.lean:1367`）

```lean
theorem regroup_stable (k : Nat) (xs ys : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!regroupRule.confirmed k xs past i j || !(xs.isPrefixOf ys) ||
      ((regroupRule.rank k xs past i j).isSome &&
        regroupRule.preferred k xs past i j &&
        decide (regroupRule.rank k ys past i j = regroupRule.rank k xs past i j) &&
        regroupRule.preferred k ys past i j &&
        regroupRule.confirmed k ys past i j)) = true
```

#### (29) `ChanExplore.Regroup.regroup_interfaceLaws`（`NEW4/ChanExplore/RegroupLaws.lean:1065`）

```lean
theorem regroup_interfaceLaws : InterfaceLaws regroupRule.{u}
```

### 4.4 4. A 项旧教义候选 dropRule（新增）

#### (30) `ChanExplore.DropNine.stepDropState_valid`（`NEW4/ChanExplore/DropNine.lean:134`）

```lean
theorem stepDropState_valid (xs : List (Seg P)) {st : DropState} {cur next : Nat}
    (hv : st.Valid xs cur) :
    (stepDropState xs st cur next).Valid xs next
```

#### (31) `ChanExplore.DropNine.walkDropState_valid_append`（`NEW4/ChanExplore/DropNine.lean:187`）

```lean
theorem walkDropState_valid_append (xs : List (Seg P)) (st : DropState) (l : List Nat) (i : Nat) :
    match l with
    | [] => st.Valid xs i → (walkDropState xs st [i]).Valid xs i
    | cur :: _ => st.Valid xs cur → (walkDropState xs st (l ++ [i])).Valid xs i
```

#### (32) `ChanExplore.DropNine.evalDropState_valid`（`NEW4/ChanExplore/DropNine.lean:203`）

```lean
theorem evalDropState_valid (xs : List (Seg P)) (past : List Nat) (i : Nat) :
    (evalDropState xs past i).Valid xs i
```

#### (33) `ChanExplore.DropNine.evalDropState_cons`（`NEW4/ChanExplore/DropNine.lean:228`）

```lean
theorem evalDropState_cons (xs : List (Seg P)) (past : List Nat) (i next : Nat) :
    evalDropState xs (i :: past) next = stepDropState xs (evalDropState xs past i) i next
```

#### (34) `ChanExplore.DropNine.stepDropState_of_prefix`（`NEW4/ChanExplore/DropNine.lean:238`）

```lean
theorem stepDropState_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {st : DropState} {cur next : Nat}
    (hne : stepDropState xs st cur next ≠ .invalid) :
    stepDropState ys st cur next = stepDropState xs st cur next
```

#### (35) `ChanExplore.DropNine.evalDropState_of_prefix`（`NEW4/ChanExplore/DropNine.lean:286`）

```lean
theorem evalDropState_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    (past : List Nat) (i : Nat)
    (hne : evalDropState xs past i ≠ .invalid) :
    evalDropState ys past i = evalDropState xs past i
```

#### (36) `ChanExplore.DropNine.drop_det`（`NEW4/ChanExplore/DropNine.lean:445`）

```lean
theorem drop_det : DeterministicRule dropRule.{u}
```

#### (37) `ChanExplore.DropNine.drop_minThree`（`NEW4/ChanExplore/DropNine.lean:477`）

```lean
theorem drop_minThree : MinThree dropRule.{u}
```

#### (38) `ChanExplore.DropNine.drop_topZeroUnique`（`NEW4/ChanExplore/DropNine.lean:523`）

```lean
theorem drop_topZeroUnique (dir : CoarseDirPolicy) (base : AltSeq P) :
    TopZeroUnique dropRule.{u} dir base
```

#### (39) `ChanExplore.DropNine.drop_contracts`（`NEW4/ChanExplore/DropNine.lean:535`）

```lean
theorem drop_contracts (k : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!(dropRule.rank k xs past i j).isSome || decide (i < j ∧ j ≤ xs.length)) = true
```

#### (40) `ChanExplore.DropNine.drop_seeded`（`NEW4/ChanExplore/DropNine.lean:546`）

```lean
theorem drop_seeded (k : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!(dropRule.rank k xs past i j).isSome ||
      (decide (i + 3 ≤ j) && (List.range (j - i - 2)).any (fun n => Center.CanSeedCenter xs (i + n)))) = true
```

#### (41) `ChanExplore.DropNine.evalDropState_mapEmb`（`NEW4/ChanExplore/DropNine.lean:602`）

```lean
theorem evalDropState_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (xs : List (Seg A)) (past : List Nat) (i : Nat) :
    evalDropState (xs.map (Seg.mapEmb f)) past i = evalDropState xs past i
```

#### (42) `ChanExplore.DropNine.dropClass_mapEmb`（`NEW4/ChanExplore/DropNine.lean:636`）

```lean
theorem dropClass_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    dropClass (xs.map (Seg.mapEmb f)) past i j = dropClass xs past i j
```

#### (43) `ChanExplore.DropNine.drop_orderInvariant`（`NEW4/ChanExplore/DropNine.lean:675`）

```lean
theorem drop_orderInvariant {A B : Type u} [LinearOrder A] [LinearOrder B]
    (k : Nat) (xs : List (Seg A)) (f : OrderEmb A B) (past : List Nat) (i j : Nat) :
    dropRule.rank k (xs.map (Seg.mapEmb f)) past i j = dropRule.rank k xs past i j ∧
    dropRule.confirmed k (xs.map (Seg.mapEmb f)) past i j = dropRule.confirmed k xs past i j
```

#### (44) `ChanExplore.DropNine.evalDropState_dual`（`NEW4/ChanExplore/DropNine.lean:684`）

```lean
theorem evalDropState_dual {A : Type u} [LinearOrder A]
    (xs : List (Seg A)) (past : List Nat) (i : Nat) :
    evalDropState (xs.map dualSeg) past i = evalDropState xs past i
```

#### (45) `ChanExplore.DropNine.dropClass_dual`（`NEW4/ChanExplore/DropNine.lean:718`）

```lean
theorem dropClass_dual {A : Type u} [LinearOrder A]
    (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    dropClass (xs.map dualSeg) past i j = dropClass xs past i j
```

#### (46) `ChanExplore.DropNine.drop_mirrorInvariant`（`NEW4/ChanExplore/DropNine.lean:757`）

```lean
theorem drop_mirrorInvariant {A : Type u} [LinearOrder A]
    (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    dropRule.rank k (xs.map dualSeg) past i j = dropRule.rank k xs past i j ∧
    dropRule.confirmed k (xs.map dualSeg) past i j = dropRule.confirmed k xs past i j
```

#### (47) `ChanExplore.DropNine.drop_stable`（`NEW4/ChanExplore/DropNine.lean:786`）

```lean
theorem drop_stable (k : Nat) (xs ys : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!dropRule.confirmed k xs past i j || !(xs.isPrefixOf ys) ||
      ((dropRule.rank k xs past i j).isSome && dropRule.preferred k xs past i j &&
        decide (dropRule.rank k ys past i j = dropRule.rank k xs past i j) &&
        dropRule.preferred k ys past i j && dropRule.confirmed k ys past i j)) = true
```

#### (48) `ChanExplore.DropNine.drop_interfaceLaws`（`NEW4/ChanExplore/DropNine.lean:981`）

```lean
theorem drop_interfaceLaws : InterfaceLaws dropRule.{u}
```

#### (49) `ChanExplore.DropNine.drop_representative_eval_check`（`NEW4/ChanExplore/DropNine.lean:996`）

```lean
theorem drop_representative_eval_check :
    evalTower dropRule k6Pure9.val = ([[0, 3, 6, 9]], [[(0, 1), (0, 1), (0, 1)]], false) ∧
    evalTower dropRule k3dWitness.val = ([[0, 3, 6]], [[(0, 2), (0, 3)]], false) ∧
    evalTower dropRule g2Regroup11.val = ([[0, 3, 6]], [[(0, 2), (0, 3)]], false) ∧
    evalTower dropRule g2Lead1Pure9.val = ([[0, 4, 7, 10]], [[(0, 3), (0, 1), (0, 1)]], false) ∧
    evalTower dropRule depth2Witness13.val = ([[0, 3, 6, 9, 12], [0, 9]], [[(0, 1), (0, 1), (0, 5), (2, 5)], [(0, 5)]], false) ∧
    evalTower dropRule nonZigzagWitness = ([[0, 3, 6, 9]], [[(0, 2), (2, 3), (0, 1)]], false)
```

### 4.5 5. B 项 057:42 约束 + C 项第 0 层及以上关系 + D 项两种升级判据（新增）

#### (50) `ChanExplore.LevelRelations.lesson57_not_nine_extension`（`NEW4/ChanExplore/LevelRelations.lean:34`）

```lean
theorem lesson57_not_nine_extension (xs : List (Seg Nat)) {z1 : Center Nat} {s5 : Seg Nat}
    (hw14 : Center.window? xs 1 4 = some z1)
    (hlo : z1.core.lo = 4087)
    (hs5 : xs[5]? = some s5) (hhi5 : s5.range.hi ≤ 4077) :
    ¬ z1.extendsWith s5 ∧
    Center.window? xs 1 10 = none ∧
    nineAt xs 1 = false
```

#### (51) `ChanExplore.LevelRelations.c_clean_stage_detBlocks_eq`（`NEW4/ChanExplore/LevelRelations.lean:527`）

```lean
theorem c_clean_stage_detBlocks_eq {k : Nat} {xs : List (Seg P)} {row : List Nat}
    (hclean : CleanNineStage xs)
    (hS : DeterministicBlocks splitNineRule k xs row = true) :
    DeterministicBlocks regroupRule k xs row = true ∧
    DeterministicBlocks dropRule k xs row = true
```

#### (52) `ChanExplore.LevelRelations.c_noNine_stage_carry_eq_split`（`NEW4/ChanExplore/LevelRelations.lean:609`）

```lean
theorem c_noNine_stage_carry_eq_split {k : Nat} {xs : List (Seg P)} {row : List Nat}
    (hno : NoNineWindowStage xs)
    (hS : DeterministicBlocks splitNineRule k xs row = true) :
    DeterministicBlocks (carryNineRule CarryNineParams.default) k xs row = true ∧
    expandNineSplits xs row = row
```

#### (53) `ChanExplore.LevelRelations.c_clean_tower_all_levels_eq`（`NEW4/ChanExplore/LevelRelations.lean:708`）

```lean
theorem c_clean_tower_all_levels_eq (dir : CoarseDirPolicy) (base : AltSeq P)
    (tS : TopZeroDecomp splitNineRule dir base)
    (tR : TopZeroDecomp regroupRule dir base)
    (tD : TopZeroDecomp dropRule dir base)
    (hclean : ∀ levels top, tS.val.stages? = some (levels, top) →
      (∀ entry ∈ levels, CleanNineStage entry.1.items) ∧ CleanNineStage top.items) :
    tS.val.cuts = tR.val.cuts ∧ tS.val.cuts = tD.val.cuts
```

#### (54) `ChanExplore.LevelRelations.c_noNine_tower_all_four_eq`（`NEW4/ChanExplore/LevelRelations.lean:760`）

```lean
theorem c_noNine_tower_all_four_eq (dir : CoarseDirPolicy) (base : AltSeq P)
    (tC : TopZeroDecomp (carryNineRule CarryNineParams.default) dir base)
    (tS : TopZeroDecomp splitNineRule dir base)
    (tR : TopZeroDecomp regroupRule dir base)
    (tD : TopZeroDecomp dropRule dir base)
    (hno : ∀ levels top, tS.val.stages? = some (levels, top) →
      (∀ entry ∈ levels, NoNineWindowStage entry.1.items) ∧ NoNineWindowStage top.items) :
    tC.val.cuts = tS.val.cuts ∧ tS.val.cuts = tR.val.cuts ∧ tS.val.cuts = tD.val.cuts
```

#### (55) `ChanExplore.LevelRelations.c_all_six_pairs_l1_divergence_witnesses`（`NEW4/ChanExplore/LevelRelations.lean:831`）

```lean
theorem c_all_six_pairs_l1_divergence_witnesses :
    -- 见证 1（13 段）：carry vs split / carry vs regroup / carry vs drop
    (evalTower (carryNineRule CarryNineParams.default) depth2Witness13.val).1 = [[0, 9, 12]] ∧
    (evalTower splitNineRule depth2Witness13.val).1 = [[0, 3, 6, 9, 12], [0, 9]] ∧
    (evalTower regroupRule depth2Witness13.val).1 = [[0, 3, 6, 9, 12], [0, 9]] ∧
    (evalTower dropRule depth2Witness13.val).1 = [[0, 3, 6, 9, 12], [0, 9]] ∧
    -- 见证 2（13 段）：split vs regroup / split vs drop
    (evalTower (carryNineRule CarryNineParams.default) l1SplitVsRegroupDrop13.val).1 = [[0, 9, 12]] ∧
    (evalTower splitNineRule l1SplitVsRegroupDrop13.val).1 = [[0, 3, 6, 9, 12], [0, 9]] ∧
    (evalTower regroupRule l1SplitVsRegroupDrop13.val).1 = [[0, 3, 6, 11]] ∧
    (evalTower dropRule l1SplitVsRegroupDrop13.val).1 = [[0, 3, 6, 12]] ∧
    -- 见证 3（15 段）：regroup vs drop（及 regroup vs split 反向）
    (evalTower (carryNineRule CarryNineParams.default) l1RegroupVsDrop15.val).1 = [[0, 9, 14]] ∧
    (evalTower splitNineRule l1RegroupVsDrop15.val).1 = [[0, 3, 6, 9, 14]] ∧
    (evalTower regroupRule l1RegroupVsDrop15.val).1 = [[0, 3, 6, 11, 14], [0, 11]] ∧
    (evalTower dropRule l1RegroupVsDrop15.val).1 = [[0, 3, 6, 14]]
```

#### (56) `ChanExplore.LevelRelations.d_constructive_false_of_lt_nine`（`NEW4/ChanExplore/LevelRelations.lean:902`）

```lean
theorem d_constructive_false_of_lt_nine (xs : List (Seg P)) {l r : Nat} (hlt : r - l < 9) :
    ConstructiveUpgrade xs l r = false
```

#### (57) `ChanExplore.LevelRelations.d_sufficient_expansion_imp_constructive`（`NEW4/ChanExplore/LevelRelations.lean:967`）

```lean
theorem d_sufficient_expansion_imp_constructive (z : Zigzag P) {l r a b c s1 e1 s3 e3 : Nat}
    {z1 z3 : Center P}
    (hr : r ≤ z.val.items.length)
    (hsplit : ValidTriSplit (r - l) (a, b, c))
    (hz1 : Center.window? z.val.items s1 e1 = some z1)
    (h1in : l ≤ s1 ∧ e1 ≤ l + a)
    (hmid : hasSeedIn z.val.items (l + a) (l + a + b) = true)
    (hz3 : Center.window? z.val.items s3 e3 = some z3)
    (h3in : l + a + b ≤ s3 ∧ e3 ≤ r)
    (hexp : expandsWith z1 z3 = true) :
    ConstructiveUpgrade z.val.items l r = true
```

#### (58) `ChanExplore.LevelRelations.d_sufficient_odd_adjacent_core_disjoint_imp_expands`（`NEW4/ChanExplore/LevelRelations.lean:1081`）

```lean
theorem d_sufficient_odd_adjacent_core_disjoint_imp_expands (z : Zigzag P) {l a b : Nat}
    {z1 z2 : Center P}
    (ha_odd : a % 2 = 1)
    (hz1 : Center.window? z.val.items l (l + a) = some z1)
    (hz2 : Center.window? z.val.items (l + a) (l + a + b) = some z2) :
    overlaps z1.zZone.hull z2.zZone.hull ∧
    (¬ overlaps z1.core z2.core → expandsWith z1 z2 = true)
```

#### (59) `ChanExplore.LevelRelations.d_bidirectional_shortest_witnesses`（`NEW4/ChanExplore/LevelRelations.lean:1162`）

```lean
theorem d_bidirectional_shortest_witnesses :
    -- 正向 1（7 段，绝对最短）：扩展成立，构造不成立
    (Path2Window dExpOnly7.val.items 0 7 = true ∧
     ExpansionPairWindow dExpOnly7.val.items 0 7 = true ∧
     ConstructiveUpgrade dExpOnly7.val.items 0 7 = false ∧
     HasConstructiveIn dExpOnly7.val.items = false) ∧
    -- 正向 2（9 段，块长 ≥ 9 凸包分离）：扩展成立，构造仍不成立
    (Path2Window dPath2FailGe9.val.items 0 9 = true ∧
     ExpansionPairWindow dPath2FailGe9.val.items 0 9 = true ∧
     ConstructiveUpgrade dPath2FailGe9.val.items 0 9 = false ∧
     HasConstructiveIn dPath2FailGe9.val.items = false) ∧
    -- 反向 1（9 段，九段同核型）：构造成立，无任何两枢扩展
    (ConstructiveUpgrade k6Pure9.val.items 0 9 = true ∧
     ExpansionPairWindow k6Pure9.val.items 0 9 = false ∧
     HasExpansionPairIn k6Pure9.val.items = false) ∧
    -- 反向 2（9 段，非九段同核且两途径皆不触发）：构造成立，无扩展且无九段同核
    (ConstructiveUpgrade k6General9.val.items 0 9 = true ∧
     ExpansionPairWindow k6General9.val.items 0 9 = false ∧
     HasExpansionPairIn k6General9.val.items = false ∧
     (Center.window? k6General9.val.items 0 9).isSome = false)
```

### 4.6 6. E 项途径二上层表示候选（新增）

#### (60) `ChanExplore.ExpandUpper.firstPath2Split?_isSome_eq_earlyTimingPullback`（`NEW4/ChanExplore/ExpandUpper.lean:121`）

```lean
theorem firstPath2Split?_isSome_eq_earlyTimingPullback (xs : List (Seg P)) (s j : Nat) :
    (firstPath2Split? xs s j).isSome = earlyTimingPullback xs s j
```

#### (61) `ChanExplore.ExpandUpper.firstPath2Split?_spec`（`NEW4/ChanExplore/ExpandUpper.lean:145`）

```lean
theorem firstPath2Split?_spec {xs : List (Seg P)} {s j k n : Nat}
    (h : firstPath2Split? xs s j = some (k, n)) :
    s + 3 ≤ k ∧ k + 1 ≤ n ∧ n + 3 ≤ j ∧ j ≤ n + 9 ∧ j ≤ xs.length ∧
    (Center.window? (xs.take j) n j).isSome = true ∧
    (Center.window? xs n j).isSome = true ∧
    Center.CanSeedCenter xs n = true ∧
    earlyTimingPullback xs s j = true
```

#### (62) `ChanExplore.ExpandUpper.e_path2_min_len_seven`（`NEW4/ChanExplore/ExpandUpper.lean:217`）

```lean
theorem e_path2_min_len_seven {xs : List (Seg P)} {s j : Nat}
    (hep : earlyTimingPullback xs s j = true) :
    s + 7 ≤ j
```

#### (63) `ChanExplore.ExpandUpper.e_no_minThree_triSplit_of_lt_nine`（`NEW4/ChanExplore/ExpandUpper.lean:228`）

```lean
theorem e_no_minThree_triSplit_of_lt_nine {i j : Nat} (hlt : j - i < 9) :
    ¬ ∃ e1 e2 : Nat, i + 3 ≤ e1 ∧ e1 + 3 ≤ e2 ∧ e2 + 3 ≤ j
```

#### (64) `ChanExplore.ExpandUpper.firstPath2Trigger?_spec`（`NEW4/ChanExplore/ExpandUpper.lean:233`）

```lean
theorem firstPath2Trigger?_spec {xs : List (Seg P)} {i s k n j : Nat}
    (h : firstPath2Trigger? xs i s = some (k, n, j)) :
    j ≤ xs.length ∧ s + 3 ≤ k ∧ k + 1 ≤ n ∧ n + 3 ≤ j ∧ j ≤ n + 9 ∧
    blockExtWithin 9 (xs.extract i j) = true ∧
    firstPath2Split? xs s j = some (k, n) ∧
    (Center.window? xs n j).isSome = true ∧
    Center.CanSeedCenter xs n = true ∧
    earlyTimingPullback xs s j = true
```

#### (65) `ChanExplore.ExpandUpper.firstPath2Split?_mapEmb`（`NEW4/ChanExplore/ExpandUpper.lean:257`）

```lean
theorem firstPath2Split?_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (xs : List (Seg A)) (s j : Nat) :
    firstPath2Split? (xs.map (Seg.mapEmb f)) s j = firstPath2Split? xs s j
```

#### (66) `ChanExplore.ExpandUpper.firstPath2Trigger?_mapEmb`（`NEW4/ChanExplore/ExpandUpper.lean:286`）

```lean
theorem firstPath2Trigger?_mapEmb {A B : Type u} [LinearOrder A] [LinearOrder B]
    (f : OrderEmb A B) (xs : List (Seg A)) (i s : Nat) :
    firstPath2Trigger? (xs.map (Seg.mapEmb f)) i s = firstPath2Trigger? xs i s
```

#### (67) `ChanExplore.ExpandUpper.firstPath2Split?_dual`（`NEW4/ChanExplore/ExpandUpper.lean:294`）

```lean
theorem firstPath2Split?_dual {A : Type u} [LinearOrder A]
    (xs : List (Seg A)) (s j : Nat) :
    firstPath2Split? (xs.map dualSeg) s j = firstPath2Split? xs s j
```

#### (68) `ChanExplore.ExpandUpper.firstPath2Trigger?_dual`（`NEW4/ChanExplore/ExpandUpper.lean:339`）

```lean
theorem firstPath2Trigger?_dual {A : Type u} [LinearOrder A]
    (xs : List (Seg A)) (i s : Nat) :
    firstPath2Trigger? (xs.map dualSeg) i s = firstPath2Trigger? xs i s
```

#### (69) `ChanExplore.ExpandUpper.firstPath2Split?_of_prefix`（`NEW4/ChanExplore/ExpandUpper.lean:347`）

```lean
theorem firstPath2Split?_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {s j : Nat} (hj : j ≤ xs.length) :
    firstPath2Split? ys s j = firstPath2Split? xs s j
```

#### (70) `ChanExplore.ExpandUpper.firstPath2Trigger?_of_prefix`（`NEW4/ChanExplore/ExpandUpper.lean:354`）

```lean
theorem firstPath2Trigger?_of_prefix {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {i s k n j : Nat} (h : firstPath2Trigger? xs i s = some (k, n, j)) :
    firstPath2Trigger? ys i s = some (k, n, j)
```

#### (71) `ChanExplore.ExpandUpper.firstPath2Trigger?_gt_len_of_none`（`NEW4/ChanExplore/ExpandUpper.lean:364`）

```lean
theorem firstPath2Trigger?_gt_len_of_none {xs ys : List (Seg P)} (hp : xs.isPrefixOf ys = true)
    {i s k n j : Nat}
    (hnone : firstPath2Trigger? xs i s = none)
    (hsome : firstPath2Trigger? ys i s = some (k, n, j)) :
    xs.length < j
```

#### (72) `ChanExplore.ExpandUpper.expandTwo_minThree`（`NEW4/ChanExplore/ExpandUpper.lean:650`）

```lean
theorem expandTwo_minThree : MinThree expandTwoRule.{u}
```

#### (73) `ChanExplore.ExpandUpper.expandTwo_det`（`NEW4/ChanExplore/ExpandUpper.lean:659`）

```lean
theorem expandTwo_det : DeterministicRule expandTwoRule.{u}
```

#### (74) `ChanExplore.ExpandUpper.expandTwo_topZeroUnique`（`NEW4/ChanExplore/ExpandUpper.lean:978`）

```lean
theorem expandTwo_topZeroUnique (dir : CoarseDirPolicy) (base : AltSeq P) :
    ∃ a : TopZeroDecomp expandTwoRule.{u} dir base,
      ∀ b : TopZeroDecomp expandTwoRule.{u} dir base, a.val.sameCuts b.val
```

#### (75) `ChanExplore.ExpandUpper.expandTwo_contracts`（`NEW4/ChanExplore/ExpandUpper.lean:984`）

```lean
theorem expandTwo_contracts (k : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!(expandTwoRule.rank k xs past i j).isSome || decide (i < j ∧ j ≤ xs.length)) = true
```

#### (76) `ChanExplore.ExpandUpper.expandTwo_seeded`（`NEW4/ChanExplore/ExpandUpper.lean:998`）

```lean
theorem expandTwo_seeded (k : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!(expandTwoRule.rank k xs past i j).isSome ||
      (decide (i + 3 ≤ j) &&
        (List.range (j - i - 2)).any (fun n => Center.CanSeedCenter xs (i + n)))) = true
```

#### (77) `ChanExplore.ExpandUpper.expandTwo_orderInvariant`（`NEW4/ChanExplore/ExpandUpper.lean:1072`）

```lean
theorem expandTwo_orderInvariant {A B : Type u} [LinearOrder A] [LinearOrder B]
    (k : Nat) (xs : List (Seg A)) (f : OrderEmb A B) (past : List Nat) (i j : Nat) :
    expandTwoRule.rank k (xs.map (Seg.mapEmb f)) past i j = expandTwoRule.rank k xs past i j ∧
    expandTwoRule.confirmed k (xs.map (Seg.mapEmb f)) past i j = expandTwoRule.confirmed k xs past i j
```

#### (78) `ChanExplore.ExpandUpper.expandTwo_mirrorInvariant`（`NEW4/ChanExplore/ExpandUpper.lean:1136`）

```lean
theorem expandTwo_mirrorInvariant {A : Type u} [LinearOrder A]
    (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    expandTwoRule.rank k (xs.map dualSeg) past i j = expandTwoRule.rank k xs past i j ∧
    expandTwoRule.confirmed k (xs.map dualSeg) past i j = expandTwoRule.confirmed k xs past i j
```

#### (79) `ChanExplore.ExpandUpper.expandTwo_stable`（`NEW4/ChanExplore/ExpandUpper.lean:1385`）

```lean
theorem expandTwo_stable (k : Nat) (xs ys : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!expandTwoRule.confirmed k xs past i j || !(xs.isPrefixOf ys) ||
      ((expandTwoRule.rank k xs past i j).isSome &&
       expandTwoRule.preferred k xs past i j &&
       decide (expandTwoRule.rank k ys past i j = expandTwoRule.rank k xs past i j) &&
       expandTwoRule.preferred k ys past i j &&
       expandTwoRule.confirmed k ys past i j)) = true
```

#### (80) `ChanExplore.ExpandUpper.expandTwo_interfaceLaws`（`NEW4/ChanExplore/ExpandUpper.lean:1551`）

```lean
theorem expandTwo_interfaceLaws : InterfaceLaws expandTwoRule.{u}
```

#### (81) `ChanExplore.ExpandUpper.expandTwo_witness_eval`（`NEW4/ChanExplore/ExpandUpper.lean:1567`）

```lean
theorem expandTwo_witness_eval :
    (evalTower (carryNineRule CarryNineParams.default) dExpOnly7.val).1 = [[0, 7]] ∧
    (evalTower expandTwoRule dExpOnly7.val).1 = [[0, 4, 7]] ∧
    (evalTower (carryNineRule CarryNineParams.default) expandTwoDepth2Witness15.val).1 = [[0, 7, 11, 14]] ∧
    (evalTower expandTwoRule expandTwoDepth2Witness15.val).1 = [[0, 4, 7, 11, 14], [0, 11]]
```

#### (82) `ChanExplore.ExpandUpper.expandThree_contracts`（`NEW4/ChanExplore/ExpandUpper.lean:1814`）

```lean
theorem expandThree_contracts (k : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!(expandThreeRule.rank k xs past i j).isSome || decide (i < j ∧ j ≤ xs.length)) = true
```

#### (83) `ChanExplore.ExpandUpper.expandThree_orderInvariant`（`NEW4/ChanExplore/ExpandUpper.lean:1889`）

```lean
theorem expandThree_orderInvariant {A B : Type u} [LinearOrder A] [LinearOrder B]
    (k : Nat) (xs : List (Seg A)) (f : OrderEmb A B) (past : List Nat) (i j : Nat) :
    expandThreeRule.rank k (xs.map (Seg.mapEmb f)) past i j = expandThreeRule.rank k xs past i j ∧
    expandThreeRule.confirmed k (xs.map (Seg.mapEmb f)) past i j = expandThreeRule.confirmed k xs past i j
```

#### (84) `ChanExplore.ExpandUpper.expandThree_mirrorInvariant`（`NEW4/ChanExplore/ExpandUpper.lean:1953`）

```lean
theorem expandThree_mirrorInvariant {A : Type u} [LinearOrder A]
    (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    expandThreeRule.rank k (xs.map dualSeg) past i j = expandThreeRule.rank k xs past i j ∧
    expandThreeRule.confirmed k (xs.map dualSeg) past i j = expandThreeRule.confirmed k xs past i j
```

#### (85) `ChanExplore.ExpandUpper.expandThree_det`（`NEW4/ChanExplore/ExpandUpper.lean:1962`）

```lean
theorem expandThree_det : DeterministicRule expandThreeRule.{u}
```

#### (86) `ChanExplore.ExpandUpper.expandThree_dExpOnly7_eval`（`NEW4/ChanExplore/ExpandUpper.lean:2305`）

```lean
theorem expandThree_dExpOnly7_eval :
    (evalTower expandThreeRule dExpOnly7.val).1 = [[0, 3, 4, 7]] ∧
    expandThreeRule.rank 0 dExpOnly7.val.items [0] 3 4 = some 2
```

#### (87) `ChanExplore.ExpandUpper.expandThree_not_minThree`（`NEW4/ChanExplore/ExpandUpper.lean:2311`）

```lean
theorem expandThree_not_minThree : ¬ MinThree expandThreeRule.{0}
```

#### (88) `ChanExplore.ExpandUpper.expandThree_not_seeded`（`NEW4/ChanExplore/ExpandUpper.lean:2317`）

```lean
theorem expandThree_not_seeded :
    checkStageInterfaceLaws expandThreeRule.{0} 0 dExpOnly7.val.items dExpOnly7.val.items
      (OrderEmb.strict id strictMono_id) [0] 3 4 = false ∧
    ¬ InterfaceLaws expandThreeRule.{0}
```

#### (89) `ChanExplore.ExpandUpper.expandThree_not_stable`（`NEW4/ChanExplore/ExpandUpper.lean:2351`）

```lean
theorem expandThree_not_stable :
    let xs
```

### 4.7 7. G 项偶数长块与第 1 层方向交替（新增）

#### (90) `ChanExplore.ParityAlt.g_l1_alternates_iff_nonlast_blocks_odd`（`NEW4/ChanExplore/ParityAlt.lean:140`）

```lean
theorem g_l1_alternates_iff_nonlast_blocks_odd (base : AltSeq P) {row localCuts : List Nat}
    {upper : Stage P}
    (hasc : (Stage.bottom base).ascend .firstSegment row = some (localCuts, upper)) :
    upper.items.IsChain (fun a b => a.dir ≠ b.dir) ↔
      ∀ k (hk : k + 2 < row.length), (row[k + 1] - row[k]) % 2 = 1
```

#### (91) `ChanExplore.ParityAlt.g_tower_l1_alternates_iff`（`NEW4/ChanExplore/ParityAlt.lean:197`）

```lean
theorem g_tower_l1_alternates_iff {r : BlockRule} {base : AltSeq P}
    (t : LevelTower r .firstSegment base)
    {s0 upper : Stage P} {row : List Nat} {rest : List (Stage P × List Nat)} {top : Stage P}
    (hst : t.stages? = some ((s0, row) :: rest, top))
    (hupper : upper = match rest with | [] => top | p :: _ => p.1) :
    upper.items.IsChain (fun a b => a.dir ≠ b.dir) ↔
      ∀ k (hk : k + 2 < row.length), (row[k + 1] - row[k]) % 2 = 1
```

#### (92) `ChanExplore.ParityAlt.g_no_even_block_of_len_le_four`（`NEW4/ChanExplore/ParityAlt.lean:473`）

```lean
theorem g_no_even_block_of_len_le_four {xs : List (Seg P)} (hlen : xs.length ≤ 4)
    (k : Nat) (past : List Nat) (i j sc : Nat) :
    ((carryNineRule CarryNineParams.default).rank k xs past i j = some sc → (j - i) % 2 = 1) ∧
    (splitNineRule.rank k xs past i j = some sc → (j - i) % 2 = 1) ∧
    (regroupRule.rank k xs past i j = some sc → (j - i) % 2 = 1) ∧
    (dropRule.rank k xs past i j = some sc → (j - i) % 2 = 1)
```

#### (93) `ChanExplore.ParityAlt.g_no_l1_non_alt_of_len_le_seven`（`NEW4/ChanExplore/ParityAlt.lean:534`）

```lean
theorem g_no_l1_non_alt_of_len_le_seven (base : AltSeq P) (hlen : base.items.length ≤ 7)
    {row localCuts : List Nat} {upper : Stage P}
    (hasc : (Stage.bottom base).ascend .firstSegment row = some (localCuts, upper)) :
    (DeterministicBlocks (carryNineRule CarryNineParams.default) 0 base.items row = true →
      upper.items.IsChain (fun a b => a.dir ≠ b.dir)) ∧
    (DeterministicBlocks splitNineRule 0 base.items row = true →
      upper.items.IsChain (fun a b => a.dir ≠ b.dir)) ∧
    (DeterministicBlocks regroupRule 0 base.items row = true →
      upper.items.IsChain (fun a b => a.dir ≠ b.dir)) ∧
    (DeterministicBlocks dropRule 0 base.items row = true →
      upper.items.IsChain (fun a b => a.dir ≠ b.dir))
```

#### (94) `ChanExplore.ParityAlt.g_shortest_even_block_5`（`NEW4/ChanExplore/ParityAlt.lean:641`）

```lean
theorem g_shortest_even_block_5 :
    gEvenBlock5.val.items.length = 5 ∧
    (evalTower (carryNineRule CarryNineParams.default) gEvenBlock5.val).1 = [[0, 4]] ∧
    (evalTower splitNineRule gEvenBlock5.val).1 = [[0, 4]] ∧
    (evalTower regroupRule gEvenBlock5.val).1 = [[0, 4]] ∧
    (evalTower dropRule gEvenBlock5.val).1 = [[0, 4]] ∧
    (evalTower expandTwoRule gEvenBlock5.val).1 = [[0, 4]]
```

#### (95) `ChanExplore.ParityAlt.g_shortest_l1_non_alt_8`（`NEW4/ChanExplore/ParityAlt.lean:651`）

```lean
theorem g_shortest_l1_non_alt_8 :
    gNonAlt8.val.items.length = 8 ∧
    (evalTower (carryNineRule CarryNineParams.default) gNonAlt8.val).1 = [[0, 4, 7]] ∧
    (evalTower splitNineRule gNonAlt8.val).1 = [[0, 4, 7]] ∧
    (evalTower regroupRule gNonAlt8.val).1 = [[0, 4, 7]] ∧
    (evalTower dropRule gNonAlt8.val).1 = [[0, 4, 7]] ∧
    l1AlternatesBool gNonAlt8.val [0, 4, 7] = false ∧
    ∃ upper, (Stage.bottom gNonAlt8.val).ascend .firstSegment [0, 4, 7] = some ([0, 4, 7], upper) ∧
      upper.items.map Seg.dir = [.down, .down] ∧
      ¬ upper.items.IsChain (fun a b => a.dir ≠ b.dir)
```

#### (96) `ChanExplore.ParityAlt.g_mechanism_witnesses`（`NEW4/ChanExplore/ParityAlt.lean:690`）

```lean
theorem g_mechanism_witnesses :
    (evalTower (carryNineRule CarryNineParams.default) gLeadNineNonAlt10.val).1 = [[0, 10]] ∧
    (evalTower splitNineRule gLeadNineNonAlt10.val).1 = [[0, 4, 7, 10]] ∧
    (evalTower regroupRule gLeadNineNonAlt10.val).1 = [[0, 4, 7, 10]] ∧
    (evalTower dropRule gLeadNineNonAlt10.val).1 = [[0, 4, 7, 10]] ∧
    l1AlternatesBool gLeadNineNonAlt10.val [0, 4, 7, 10] = false ∧
    (evalTower dropRule l1SplitVsRegroupDrop13.val).1 = [[0, 3, 6, 12]] ∧
    (evalTower dropRule l1RegroupVsDrop15.val).1 = [[0, 3, 6, 14]] ∧
    (evalTower expandTwoRule dExpOnly7.val).1 = [[0, 4, 7]] ∧
    l1AlternatesBool dExpOnly7.val [0, 4, 7] = false
```


## 五、C、D、E、F、G 各项

### 5.1 C 项：四个候选在第 0 层及以上的关系

1. **全塔一致域定理（覆盖第 0 层、第 1 层及任意更高层）**：
   - 无九段窗口单层与全塔等价（`c_noNine_stage_carry_eq_split`、`c_noNine_tower_all_four_eq`）：若 `splitNineRule` 规范塔在每一已完成层与顶层均无九段同核窗口（`NoNineWindowStage`），则四个候选（`carry`、`split`、`regroup`、`drop`）在所有层（L0、L1、L2 等）切点行逐层完全相等。
   - 洁净九段单层与全塔等价（`c_clean_stage_detBlocks_eq`、`c_clean_tower_all_levels_eq`）：若 `splitNineRule` 规范塔在每一层与顶层均满足 `CleanNineStage`（凡九段同核窗口必满足 `nineAt` 且中末两子窗皆成核），则 `splitNineRule`、`regroupRule`、`dropRule` 三者在所有层切点行逐层完全相等。
   - 既有第 0 层归并定理（`s1c_topZero_tower_l0_collapse`）：在任意交替段列上，`carryNineRule CarryNineParams.default` 与 `splitNineRule` 的第 0 层切点行把九段三分合并回去后逐位相同。
2. **全部 6 对候选在第 1 层切点行（`cuts[1]?`）上的最短分歧内核见证**（`c_all_six_pairs_l1_divergence_witnesses`）：

| 候选对 | 最短 L1 切点分歧见证 | 段数与价位域 | 两候选整塔切点对比 |
|---|---|---|---|
| `carry` vs `split` | `depth2Witness13`：`[0,1,0,1,0,1,0,1,0,5,4,5,2,3]` | 13 段，`0..5` | `carry`: `[[0,9,12]]`；`split`: `[[0,3,6,9,12],[0,9]]` |
| `carry` vs `regroup` | `depth2Witness13`：`[0,1,0,1,0,1,0,1,0,5,4,5,2,3]` | 13 段，`0..5` | `carry`: `[[0,9,12]]`；`regroup`: `[[0,3,6,9,12],[0,9]]` |
| `carry` vs `drop` | `depth2Witness13`：`[0,1,0,1,0,1,0,1,0,5,4,5,2,3]` | 13 段，`0..5` | `carry`: `[[0,9,12]]`；`drop`: `[[0,3,6,9,12],[0,9]]` |
| `split` vs `regroup` | `l1SplitVsRegroupDrop13`：`[0,5,0,5,4,5,4,5,0,3,2,3,0,1]` | 13 段，`0..5` | `split`: `[[0,3,6,9,12],[0,9]]`；`regroup`: `[[0,3,6,11]]` |
| `split` vs `drop` | `l1SplitVsRegroupDrop13`：`[0,5,0,5,4,5,4,5,0,3,2,3,0,1]` | 13 段，`0..5` | `split`: `[[0,3,6,9,12],[0,9]]`；`drop`: `[[0,3,6,12]]` |
| `regroup` vs `drop` | `l1RegroupVsDrop15`：`[0,2,0,2,0,3,2,3,0,1,0,6,5,6,3,4]` | 15 段，`0..6` | `regroup`: `[[0,3,6,11,14],[0,11]]`；`drop`: `[[0,3,6,14]]` |

注：`0..5` 长度 13 全枚举中，前 5 对均在 13 段出现 L1 切点分歧（`carry` vs `split` 498 例，`carry` vs `regroup`/`drop` 各 306 例，`split` vs `regroup`/`drop` 各 192 例），而 `regroup` vs `drop` 在 `0..5` 长度 13 上 L1 切点分歧为 0 例（但 L0 分歧 1,138,912 例）；定向搜证（`vmax = 6`，长度 12 至 16）在 15 段给出第 6 对分歧见证 `l1RegroupVsDrop15`（该例同时也是 `regroup` 深度 2 而 `split` 深度 1 的反向见证）。

3. **代表域两两分歧全枚举汇总**（摘自 `ENUM_2476.log`）：

| 枚举域（总序列数） | `carry` vs 另三者 L0 分歧 | `split`/`regroup`/`drop` 两两 L0 分歧 | L1 切点分歧（仅非零项列出） |
|---|---|---|---|
| `0..4` 9 段（97,240） | 74,344（76.45%） | 1,416（1.46%） | 全部 0 |
| `0..4` 14 段（19,246,280） | 15,860,944（82.41%） | 162,320（0.84%） | 全部 0 |
| `0..5` 9 段（717,342） | 497,822（69.40%） | 12,008（1.67%） | 全部 0 |
| `0..5` 13 段（109,297,012） | 83,942,758（76.80%） | 1,138,912（1.04%） | `C/S`: 498；`C/R`,`C/D`: 306；`S/R`,`S/D`: 192；`R/D`: 0 |
| `0..6` 9 段（3,794,428） | 2,437,216（64.23%） | 67,728（1.78%） | 全部 0 |
| `0..6` 11 段（65,290,538） | 46,279,338（70.88%） | 793,680（1.22%） | 全部 0 |

### 5.2 D 项：两种升级判据的一致域

1. **原文锚点四步核对**：
   - 按定义构造：`017-第17课.md:38`（正文界行 98 之前，非行首注，无行内注，四步全过）：「为了深入研究这复杂问题，必须先引入缠中说禅走势中枢的概念：某级别走势类型中，被至少三个连续次级别走势类型所重叠的部分，称为缠中说禅走势中枢。」附注：`017-第17课.md:762` 位于正文界行 98 **之后**（缠师《关于抛弃各位两天的公告》复习摘要），非行首注、无行内注，逐字定义与行 38 一致。
   - 按延续定理排除：`020-第20课.md:44` 与 `:58`（正文界行 94 之前，非行首注，无行内注，四步全过）：行 44「缠中说禅走势级别延续定理二：更大级别缠中说禅走势中枢产生，当且仅当围绕连续两个同级别缠中说禅走势中枢产生的波动区间产生重叠。」行 58「后ZG<前ZD且后GG>=前DD，或后ZD>前ZG且后DD=<前GG，则等价于形成高级别的走势中枢。」（另行 36 在正文界前，但含行内注，摘引时已避开。）
2. **形式化谓词**（`ChanExplore/LevelRelations.lean`）：
   - `ConstructiveUpgrade xs l r`（序列级 `HasConstructiveIn xs`）：区间 `[l, r)` 存在奇数三元组 `(a, b, c)`（每组至少 3 段），三组均含本级成核且三组凸包有公共交。
   - `ExpansionPairWindow xs l r`（纯几何无 9 段帽，序列级 `HasExpansionPairIn xs`）与 `Path2Window xs l r`（现行带 9 段帽 `earlyTimingPullback`）。
3. **算术界与充分条件定理**：
   - `d_constructive_false_of_lt_nine`：`r - l < 9` 时 `ConstructiveUpgrade xs l r = false`（所有 7 段、8 段扩展窗口在结构上必不满足按定义构造）。
   - `d_sufficient_expansion_imp_constructive`（扩展推构造）：在 `Zigzag P` 上，若 `(a, b, c)` 是 `r - l` 的合法奇数三分，中组含核，且首组内中枢 `z1` 与尾组内中枢 `z3` 满足 `expandsWith z1 z3 = true`，则由相邻共端叠加一维 Helly 引理，必有 `ConstructiveUpgrade z.val.items l r = true`。
   - `d_sufficient_odd_adjacent_core_disjoint_imp_expands`（紧接奇数长中枢核分离推扩展）：在 `Zigzag P` 上，若紧接两中枢 `z1 = window? xs l (l + a)`（`a` 为奇数）与 `z2 = window? xs (l + a) (l + a + b)` 核心不相交，则 `z1` 末段与 `z2` 首段均为各自 Z 段且共端，必有 `expandsWith z1 z2 = true`。
4. **双向最短分歧见证**（`d_bidirectional_shortest_witnesses`，全部 `decide +kernel`）：
   - 扩展成立但构造不成立（最短 7 段）：`dExpOnly7 = [0, 3, 2, 3, 0, 1, 0, 1]`（结构缺段，`< 9`）。
   - 扩展成立且块长达到 9 段但构造仍不成立（9 段）：`dPath2FailGe9 = [1, 0, 1, 0, 2, 0, 3, 2, 3, 2]`（首组凸包 `[0, 1]` 与尾组凸包 `[2, 3]` 严格分离）。
   - 构造成立但无任何两枢扩展（最短 9 段，两类）：九段同核型 `k6Pure9 = [0, 1, 0, 1, 0, 1, 0, 1, 0, 1]`；非九段同核且两条现行升级途径皆不触发型 `k6General9 = [0, 1, 0, 1, 0, 1, 0, 3, 2, 3]`（`window? 0 9 = none` 且 `HasExpansionPairIn = false`）。
5. **全枚举不一致比例表**（摘自 `ENUM_2476.log`，`fail` 指途径二块内不存在任何满足构造的子窗，`dis/union` 指 `(expOnly + constOnly) / (both + expOnly + constOnly)`）：

| 枚举域 | 序列总数 | 途径二触发数 `path2` | `path2` 无构造子窗占比（`<9` / `≥9`） | `both` | `expOnly` | `constOnly` | 序列级不一致占比 `dis/union` |
|---|---:|---:|---|---:|---:|---:|---:|
| `0..5` 7 段 | 58,112 | 3,366 | 100.00%（3,366 / 0） | 0 | 3,366 | 0 | 100.00% |
| `0..5` 8 段 | 204,182 | 19,922 | 100.00%（19,922 / 0） | 0 | 19,922 | 0 | 100.00% |
| `0..4` 9 段 | 97,240 | 10,868 | 64.69%（6,866 / 164） | 9,920 | 2,168 | 79,432 | 89.16% |
| `0..4` 14 段 | 19,246,280 | 3,094,824 | 46.03%（1,406,096 / 18,440） | 6,161,864 | 0 | 13,084,416 | 67.98% |
| `0..5` 9 段 | 717,342 | 105,168 | 66.38%（68,054 / 1,760） | 94,042 | 23,160 | 542,984 | 85.76% |
| `0..5` 11 段 | 8,854,588 | 1,847,558 | 48.03%（872,732 / 14,572） | 2,363,956 | 1,502 | 6,489,096 | 73.30% |
| `0..5` 13 段 | 109,297,012 | 23,352,098 | 46.86%（10,771,354 / 171,026） | 39,825,916 | 2 | 69,471,094 | 63.56% |
| `0..6` 9 段 | 3,794,428 | 654,342 | 67.65%（430,256 / 12,410） | 574,978 | 155,294 | 2,702,610 | 83.25% |
| `0..6` 11 段 | 65,290,538 | 16,105,324 | 48.93%（7,725,392 / 155,386） | 20,325,538 | 16,276 | 44,947,876 | 68.87% |

### 5.3 E 项：途径二扩展在上一层的表示

1. **原文锚点四步核对**（`docs/chanlun/text/blog/036-第36课.md:30`）：
   - 正文界在行 42（`---------↑正文---------`）。行 30 在正文界之前、非行首注，但**含两处行内注**（`(注：注意中枢出现3买卖点的扩展成功标志性意义）` 与 `(娇注：因为精确线段定义在后期给出，此处这个中枢划分非合理划分）`），摘引时已剔除两处行内注。
   - 剔除行内注后的核心句：「此外，组合的一个要点在于，尽量避繁就简，因为中枢扩展比较复杂，如果有组合使得不出现扩展，当然就采取该种组合更有意义。有人可能要问，那么中枢扩展的定义是否不适用？当然适用，中枢扩展的定义是在两个中枢都完全走出来的情况下定义的，而实际操作中，往往第二个中枢还没有走完，还在继续延伸中，所以，除非出现明确的、符合理论定义的破坏，就可以根据有利于判断、操作的原则，对走势进行当下的组合。」
2. **算术不可行性定理**（`ChanExplore/ExpandUpper.lean`）：
   - `e_path2_min_len_seven`：任意满足 `earlyTimingPullback xs s j = true` 的途径二窗口必有 `s + 7 ≤ j`，且 7 段 `dExpOnly7` 达到下界 7。
   - `e_no_minThree_triSplit_of_lt_nine`：长度小于 9 的区间不可能拆成 3 个长度均至少为 3 的连续块。因此，任何试图把所有途径二触发块一律拆成 3 个上层段以当场产生上层中枢的 `BlockRule`，在算术上必然违背 `MinThree` 与 `InterfaceLaws.seeded`。
3. **两个具体候选的性质对照表**（均相对 `carryNineRule CarryNineParams.default` 只单变量改写途径二分支）：

| 性质 | E1 正面二段候选 `expandTwoRule`（途径二拆为 `[i, n0)` 与 `[n0, j0)` 两块） | E2 反面强三拆候选 `expandThreeRule`（途径二强拆为 `[i, k0)`、`[k0, n0)`、`[n0, j0)` 三块） |
|---|---|---|
| `DeterministicRule` | 成立：`expandTwo_det` | 成立：`expandThree_det` |
| `MinThree` | 成立：`expandTwo_minThree` | **不成立**：`expandThree_not_minThree`（7 段 `dExpOnly7` 中块 `[3, 4)` 长 1） |
| `TopZeroUnique` | 成立：`expandTwo_topZeroUnique` | 未证（不满足 `MinThree`，无法套用 `TopZero.z3`） |
| `contracts` | 成立：`expandTwo_contracts` | 成立：`expandThree_contracts` |
| `seeded` | 成立：`expandTwo_seeded` | **不成立**：`expandThree_not_seeded`（`dExpOnly7` 中块 `[3, 4)` 无成核） |
| `orderInvariant` | 成立：`expandTwo_orderInvariant` | 成立：`expandThree_orderInvariant` |
| `mirrorInvariant` | 成立：`expandTwo_mirrorInvariant` | 成立：`expandThree_mirrorInvariant` |
| `stable` | 成立：`expandTwo_stable` | **不成立**：`expandThree_not_stable`（13 段交替段列 `expandThreeStableCounter13`，新段到来触发更早途径二，撤销已确认九段块 `[3, 12)`） |
| 合取 `InterfaceLaws` | 成立：`expandTwo_interfaceLaws` | **不成立**：`expandThree_not_seeded`（违背 `seeded` 与 `stable`） |

4. **语义边界与内核求值**（`expandTwo_witness_eval`）：
   - `expandTwoRule` 是目前唯一满足全部 8 条性质的途径二上层表示候选，它把两个同级别中枢对应为上一层的 2 个段（在 `dExpOnly7` 上产出 `[[0, 4, 7]]`，而非 `carry` 的 `[[0, 7]]`）。
   - 其语义局限需如实标出：第一，单次途径二只产出 2 个上层段，尚不足 3 段，需要后续第 3 个上层段参与重叠才能在上一层成核（15 段 `expandTwoDepth2Witness15` 上 `expandTwoRule` 走出 `[[0, 4, 7, 11, 14], [0, 11]]` 升到深度 2，而 `carry` 停在深度 1 `[[0, 7, 11, 14]]`）；第二，首块 `[i, n0)` 含前枢加离开段常为偶数长（如 `dExpOnly7` 上 `[0, 4)` 长 4），直接在 7 段破坏第 1 层方向交替（见 G 项）。

### 5.4 F 项：枚举范围

| 枚举批次 | 日志文件 | 覆盖域（价位范围 × 段数） | 序列总数 | 用途 |
|---|---|---|---:|---|
| 主对比与 D 项全枚举（17 域） | `ENUM_2476.log` | `0..5`×6..8；`0..4`×9..14；`0..5`×9..13；`0..6`×9..11 | 267,037,340 | 四候选全塔对比、6 对 L0/L1 分歧、D 项双判据不一致比例 |
| L1 切点分歧定向搜证 | `ENUM_2476.log` 末尾 | `0..6`×12..16（以 `k3dWitness` 及前置块种子展开） | 定向子空间 | 搜得第 6 对 `regroup` vs `drop` 的 15 段 L1 分歧见证 |
| G 项偶块与 L1 交替全枚举（26 域） | `ENUM_2476_G.log` | `0..3`×4..9；`0..4`×5..14；`0..5`×7..13；`0..6`×9..11 | 267,086,102 | 五候选（含 `expandTwo`）偶块与 L1 不交替比例、充要定理对拍 |
| Lean 内核逐样本对拍 | `VERIFY_2476.log` | `samples_2476.txt`（155 条）+ `samples_2476_g.txt`（36 条） | 191 条 | C++ 枚举实现与 Lean `evalTower`、`HasExpansionPairIn`、`HasConstructiveIn`、`l1AlternatesBool` 零分歧校验 |

范围声明：全部枚举均落在小整数离散价位域（至多 7 个离散价位 `0..6`）与短至中等段数（4 至 14 段全枚举，15 至 16 段定向搜证），所列比例刻画窄域组合几何特征，不代表真实金融行情的统计分布；更高阶进位（27 段及以上）未作全枚举。

### 5.5 G 项：偶数长块与第 1 层方向交替（新增，对接 #2477）

1. **核心结论**：
   - **四个候选全部会在第 0 层切出偶数长块**（`carryNineRule CarryNineParams.default`、`splitNineRule`、`regroupRule`、`dropRule` 均如此，E1 候选 `expandTwoRule` 亦然）。
   - **四个候选各自的第 1 层段列均不保证方向交替**（与 #2477 针对无上限规则与默认九段的观察一致，并推广到本次全部候选）。
2. **充要结构定理与精确算术下界**（`ChanExplore/ParityAlt.lean`）：
   - 充要桥接定理 `g_l1_alternates_iff_nonlast_blocks_odd`（塔级推论 `g_tower_l1_alternates_iff`）：在 `CoarseDirPolicy.firstSegment` 下，第 1 层段列 `upper.items` 严格方向交替当且仅当第 0 层切点行的每一个**非末块**长度为奇数。这同时补证了 `Chan/Defs/Level/Tower.lean:73` 注释中记为待证的 `strict_alternates_iff_odd_blocks`。
   - 单偶数长块精确最小段数为 **5 段**：`g_no_even_block_of_len_le_four` 证明段数不超过 4 时四候选所有合法块长度必为奇数；`g_shortest_even_block_5` 给出 5 段见证 `gEvenBlock5 = [0, 3, 2, 3, 0, 1]`（价位 `0..3`），四候选与 `expandTwoRule` 共同切出单块 `[0, 4)`（长 4，偶数）。
   - 四候选破坏第 1 层方向交替的精确最小段数为 **8 段**：`g_no_l1_non_alt_of_len_le_seven` 证明段数不超过 7 时四候选的第 1 层段列必然严格方向交替；`g_shortest_l1_non_alt_8` 给出 8 段见证 `gNonAlt8 = [1, 0, 1, 0, 5, 4, 5, 2, 3]`（价位 `0..5`），四候选共同切出 `[[0, 4, 7]]`（块 0 长 4、块 1 长 3），粗化后的第 1 层两段方向同为 `[.down, .down]`，显式证伪 `IsChain (fun a b => a.dir ≠ b.dir)`。
   - **各候选特有触发机制**（`g_mechanism_witnesses`）：
     - 前导 1 段加 9 段同核（10 段 `gLeadNineNonAlt10 = [1, 0, 3, 2, 3, 0, 2, 0, 2, 0, 2]`，价位 `0..3`）：`carry` 切出单块 `[0, 10)`（长 10 偶数，但因是末块故第 1 层仅 1 段平凡交替），而 `split`、`regroup`、`drop` 切出 `[0, 4, 7, 10]`，首块 `[0, 4)` 长 4 成为**非末块**，第 1 层三段方向 `[.down, .down, .up]` 直接破坏交替。
     - `dropRule` 丢弃未成核尾窗后的前导吸收：在 `l1SplitVsRegroupDrop13` 与 `l1RegroupVsDrop15` 上，`dropRule` 分别切出偶数末块 `[6, 12)`（长 6）与 `[6, 14)`（长 8）。
     - `expandTwoRule` 提前 1 段破坏交替：在 7 段 `dExpOnly7` 上即切出 `[0, 4, 7]`，第 1 层方向 `[.up, .up]`。
3. **G 项全枚举观察**（摘自 `ENUM_2476_G.log`，26 域 267,086,102 条序列上 `iffMis = 0` 零反例）：

| 枚举域（序列总数） | 候选 | 含偶数块 `hasEven`（占比） | 第 1 层至少两段 `hasL1Pair` | 第 1 层不交替 `l1NonAlt`（占全集 / 占 `hasL1Pair`） |
|---|---|---:|---:|---:|
| `0..3` 4 段（140） | 全部五候选 | 0（0.00%） | 0 | 0（0.00% / 0.00%） |
| `0..3` 5 段（314） | 全部五候选 | 14（4.46%） | 0 | 0（0.00% / 0.00%） |
| `0..5` 7 段（58,112） | 四候选 / `expandTwo` | 5,124（8.82%） / 8,490（14.61%） | 306 / 3,672 | 0 / 3,366（5.79% / 91.67%） |
| `0..5` 8 段（204,182） | 四候选 / `expandTwo` | 17,336（8.49%） / 19,814（9.70%） | 658 / 20,580 | 14（0.01% / 2.13%） / 11,214（5.49% / 54.49%） |
| `0..4` 14 段（19,246,280） | `carry` | 2,791,072（14.50%） | 1,676,950 | 166,348（0.86% / 9.92%） |
| `0..4` 14 段（19,246,280） | `split` / `regroup` / `drop` | 2,791,072 / 2,764,920 / 2,762,344（约 14.4%） | 约 16,285,864 | 609,844 / 610,460 / 609,844（3.17% / 3.74%） |
| `0..4` 14 段（19,246,280） | `expandTwo` | 3,458,998（17.97%） | 4,456,508 | 2,016,984（10.48% / 45.26%） |
| `0..5` 13 段（109,297,012） | `carry` | 14,457,096（13.23%） | 8,114,028 | 710,062（0.65% / 8.75%） |
| `0..5` 13 段（109,297,012） | `split` / `regroup` / `drop` | 14,457,096 / 14,490,240 / 14,462,280（约 13.2%） | 约 86,713,074 | 4,187,360 / 4,184,936 / 4,187,360（3.83% / 4.83%） |
| `0..5` 13 段（109,297,012） | `expandTwo` | 19,789,308（18.11%） | 29,286,990 | 14,496,730（13.26% / 49.50%） |
| `0..6` 11 段（65,290,538） | `carry` | 9,606,048（14.71%） | 1,169,948 | 20,030（0.03% / 1.71%） |
| `0..6` 11 段（65,290,538） | `split` / `regroup` / `drop` | 9,606,048 / 9,638,696 / 9,606,048（约 14.7%） | 约 47,449,286 | 2,490,508 / 2,463,292 / 2,490,508（3.81% / 5.25%） |
| `0..6` 11 段（65,290,538） | `expandTwo` | 13,705,208（20.99%） | 16,756,228 | 10,121,576（15.50% / 60.40%） |

结构观察：`carry` 与 `split` 在全部枚举域上 `hasEven` 逐序列相等（因九段三分把 `[i, s+9)` 改拆为 `[i, s+3)`、`[s+3, s+6)`、`[s+6, s+9)`，后两块奇长 3，首块与原块同奇偶）；但当存在奇数前导段时，`split`、`regroup`、`drop` 把原本是末块的偶数长九段块拆成三块，使其首块变为非末偶数块，从而令第 1 层不交替的绝对数量较 `carry` 上升约 4 至 6 倍（例如 `0..5` 13 段由 710,062 例升至 4,187,360 例）。

## 六、没做完或证不出的

1. **原文判例无法做全序列数字化求值**：`059:56`、`057:42`、`096:62`、`033:16` 均未在正文文本中给出完整段端点数字；遵循不造数铁律，`057:42` 仅在原文硬数值约束下给出全称符号定理 `lesson57_not_nine_extension`，四处均未对伪造数值做求值。
2. **E 项不存在满足全部 8 条性质且单次途径二立即在上一层成核的三段拆分候选**：`e_no_minThree_triSplit_of_lt_nine` 已从算术上证明在 7 段途径二块上不可能拆出 3 个长度至少为 3 的块。正面候选 `expandTwoRule` 满足全部 8 项性质但单次途径二只产出 2 个上层段；若需求要求 7 段途径二必须当场产出一个完整上层中枢，在现有 `BlockRule`（`MinThree` + 无空洞切点 + 普通三段成核上层）框架下无解，需要改动接口契约或另设跨层机制。
3. **`expandThreeRule` 的 `TopZeroUnique` 未证**：因已证伪其违背 `MinThree`（`expandThree_not_minThree`），不能直接调用 `PreTower.TopZero.z3`，且已同时证伪其违背 `seeded` 与 `stable`，故未再单独追证其规范塔存在性。
4. **C 项与 D 项的充要刻画与高阶进位未封顶**：
   - C 项给出了充分一致域定理（无九段窗口域与洁净九段域）与全部 6 对的 L1 最短分歧见证，未给出四候选两两在第 1 层完全一致的充要刻画；第 6 对 `regroup` vs `drop` 的 15 段见证来自 `vmax = 6` 定向搜证，未在 `0..6` 12 至 15 段做全枚举（故未证 15 段是 `0..6` 上 `regroup` vs `drop` 的绝对全局最短，仅证 13 段内 `0..5` 无分歧）。
   - D 项给出了两个方向的充分条件与双向最短反例，未给出两判据完全等价的充要刻画（且两者本质不等价）。
   - 更高阶进位（如 27 段双层九段进位）未在枚举与 Lean 见证中展开，亦未接入真实 K 线行情数据。
5. **`dropRule` 未实现 `zhongshu.md` §4.4 ③ 零波动过滤，也未按 §4.7 字面严格开区间 `ZD < ZG` 另建对照变体**：前者为本仓 `Chan/Defs` 与 `recursive_tower.rs` 共同未实现项；后者出于统一基座比较选用 `Chan/Defs` 的 `ZD ≤ ZG`（见第二节选择 6），若需评估严格开区间变体对丢弃率与性质表的影响，需另行立项实现。

## 七、产物清单与 sha256、`Chan/Defs` 摘要对比、公理日志与构建日志位置、镜像提交 SHA

### 7.1 工作目录 Lean 文件职责清点

| 文件（位于 `NEW4/ChanExplore/`） | 来源 | 对应交付项 | 职责摘要 |
|---|---|---|---|
| `CommonLaws.lean` | 本票新建 | B（及公共支撑） | `OrderEmb`/`dualSeg`/前缀延拓公共引理库；`carryNineRule CarryNineParams.default` 全部五项 `InterfaceLaws` 证明 |
| `DropNine.lean` | 本票新建 | A、B | 旧教义 `dropRule` 状态机与 `BlockRule` 定义；全部 8 项结构性质证明及代表求值核验 |
| `LevelRelations.lean` | 本票新建 | B、C、D | `057:42` 符号约束定理；四候选全塔一致域与 6 对最短 L1 分歧见证；D 项双判据定义、充分条件与双向最短反例 |
| `ExpandUpper.lean` | 本票新建 | E | 途径二最小长 7 与三拆算术不可行性；正面 `expandTwoRule`（8 项全证）与反面 `expandThreeRule`（证伪 3 项） |
| `ParityAlt.lean` | 本票新建（本次收尾补齐） | G | 第 1 层方向交替与非末块全奇充要定理；单偶块 5 段与四候选 L1 不交替 8 段精确下界；最短见证与机制核验 |
| `Rules.lean`、`TopZero.lean`、`Greedy.lean` | 复用既有预研 | B、C | `carry_det`、`carry_minThree`、`TopZero` 规范塔唯一存在通用定理 `z3` 及 `z4_carry_all` |
| `SplitNine.lean`、`SplitNineLaws.lean` | 复用既有预研 | B、C | `splitNineRule` 全部 8 项性质（7 项成立、`seeded` 反例）及第 0 层归并定理 `s1c_topZero_tower_l0_collapse` |
| `Regroup.lean`、`RegroupLaws.lean` | 复用既有预研 | B、C | `regroupRule` 全部 8 项结构性质证明与代表见证 |
| `Nine.lean`、`NineK6.lean`、`Trichotomy.lean`、`Witnesses.lean`、`Oracle.lean` | 复用既有预研 | B、C、D | 九段三分唯一性、三关系互斥穷尽与 `expandsWith` 刻画、基础测试序列与 `evalTower` |

### 7.2 产物清单与 sha256

| sha256 | 字节数 | 相对路径（`/Volumes/AgentStorage/fm/tmp/fm-pre-2476-nine/`） |
|---|---:|---|
| `cc1db5654d1ac990f49032cf91e7e7c6af6c96675e46ece602e3417e8b879087` | 95,601 | `NEW4/ChanExplore/CommonLaws.lean` |
| `18304da6c541226b17afed2c2582e0460587a6e958a8cea5432c5b6575c4ff89` | 43,507 | `NEW4/ChanExplore/DropNine.lean` |
| `6ab3582802acb487602d9da47df69b6e4c2f0fbd0517a04636226022d61c60ae` | 61,076 | `NEW4/ChanExplore/LevelRelations.lean` |
| `e7b12aa1525b64b2766a190e6ee4c7b1bb240698651b5efe22e604a153e3ae94` | 109,190 | `NEW4/ChanExplore/ExpandUpper.lean` |
| `bda55c58d1a3110ae239b18dd116fe349090f15318385a8758bf40c8347b86bf` | 34,612 | `NEW4/ChanExplore/ParityAlt.lean` |
| `921ed892293df311dcf8ede3261e5ab777b4e3f09f40917c2cad952d73363fdd` | 12,064 | `NEW4/ChanExplore/Rules.lean` |
| `9e76fad66aab0f12d35abb4310d177c9cc0c84a6f2e8d88b4ac719d7e93cdd64` | 15,355 | `NEW4/ChanExplore/TopZero.lean` |
| `456998183a1f291afec41f55916b162cb22580826633ced88676707059b252a4` | 118,481 | `NEW4/ChanExplore/SplitNine.lean` |
| `cf80ce239bba90a00c1ae2eb0b62e6c6bec1700ddead17d26be1a766d03fad43` | 53,484 | `NEW4/ChanExplore/SplitNineLaws.lean` |
| `3360571b06a7255e656696f8bcc915b87052a5b1b7f82c5af361dbfb99f66a7e` | 82,792 | `NEW4/ChanExplore/Regroup.lean` |
| `89159d33edcd8a5ca240b45456d0d9dff415d4590295fcc35cb463c1393709c7` | 51,674 | `NEW4/ChanExplore/RegroupLaws.lean` |
| `c0180e59f2495126c3087d6baf2deae0c2bbcb50bba3f8dcd70a47c68a9aadb4` | 88,468 | `NEW4/ChanExplore/Nine.lean` |
| `407861753a650bb7141819ed48e1fab5fd57794d46fa9b4bc66ad124a02ee4ff` | 7,128 | `NEW4/ChanExplore/NineK6.lean` |
| `8697ffaf93f525efa24df97a58d2a6e47afa8a9672c8581aab6efd1b442d3555` | 19,482 | `NEW4/ChanExplore/Trichotomy.lean` |
| `f760feef9726c63823c4ce8656608cf1c43231f24494153c7638decdae1b807f` | 6,425 | `AuditAxioms.lean` |
| `d5c6f93965ab9bdbbc809b8b67a144dc41e3fc3a578bf36cb3f152e3f1deaf3d` | 5,281 | `verify_2476.lean` |
| `e2168c8eb4cc79c7375a548c870fb2899a725e8a328f966095723566b38a063f` | 28,615 | `enum_2476.cpp` |
| `e2168c8eb4cc79c7375a548c870fb2899a725e8a328f966095723566b38a063f` | 28,615 | `enum_2476.cpp.txt` |
| `3fdda4a94773426a96880f288c46435d84cbd7c9c4ebeb9f5d4667692de666ef` | 14,693 | `enum_2476_g.cpp` |
| `3fdda4a94773426a96880f288c46435d84cbd7c9c4ebeb9f5d4667692de666ef` | 14,693 | `enum_2476_g.cpp.txt` |
| `bb4758747ca34ecc0d962e430f12f279398697a4502044e05a9603f77b9dc0af` | 19,484 | `samples_2476.txt` |
| `1477ff0aeb15dacdd6b58043c60674b92e72559a1684a2583f6f748755f67bbd` | 2,171 | `samples_2476_g.txt` |
| `7ade658946bbf9745223e33c7db30263d4b40b83ea28af184ec7f7230c51463b` | 21,574 | `ENUM_2476.log` |
| `b75e03ff1aefd4e4f188eefe0b0aec1f98c529124427ed46fa281b8ea63d5981` | 17,121 | `ENUM_2476_G.log` |
| `0b30cb9c00f97f50e721d896b2d6c8d6d758b024bc1ed5e7fa003a5131a55f44` | 10,263 | `BUILD.log` |
| `0b30cb9c00f97f50e721d896b2d6c8d6d758b024bc1ed5e7fa003a5131a55f44` | 10,263 | `BUILD.wfail.log` |
| `4ed9713cf580d45fbcbaaa783649bdb62be64a77796b5a4b0b3775845bde33d0` | 9,690 | `AXIOMS.log` |
| `fccefb19c510be6fae92bf0620a4437b372cbf0cd9c80a8f4c8e55bf7f008b62` | 642 | `HYGIENE.log` |
| `c20bbd2c79dac91bce80528b01c1fffcfe5b09681325c1d6790a10fb6ac10f85` | 126 | `VERIFY_2476.log` |
| `094bf22a1225867e1d0938bf6e706bf8e24a5f017b917f13d610341ff7182bd7` | 2,573 | `defs-before.sha256` |
| `094bf22a1225867e1d0938bf6e706bf8e24a5f017b917f13d610341ff7182bd7` | 2,573 | `defs-after.sha256` |
| `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | 0 | `DEFS.diff` |
| `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` | 0 | `DEFS.diff.txt` |

### 7.3 `Chan/Defs` 摘要对比（相对固定提交 `d30836a667445adfa75ea4193db4a38af032f03f`）

- 逐文件通过 GitHub API 拉取 `formal_math/Chan/Defs/**`（共 27 个 `.lean` 文件）与 `NEW4/Chan/Defs/**` 逐字节对比：`local count=27, remote count=27, byte mismatches=0`。
- 本地前后对比 `defs-before.sha256` 与 `defs-after.sha256` 摘要完全一致（均为 `094bf22a1225867e1d0938bf6e706bf8e24a5f017b917f13d610341ff7182bd7`），`DEFS.diff` 为 0 字节。

```text
20e3de201c82a2d6ababc503836e90eaa08638fa5616b16fde2a972627c50fd4  Chan/Defs/Alt/Basic.lean
69cdfb6f249fa87be148db4895bc6a2a71d2375de14aad9fca3d7ea2b2bbd995  Chan/Defs/Alt/CutChain.lean
8b0a915afd6c2a44e2efcb0e0dcfa04a3bced05f1de804aa89d7a4526d0e239a  Chan/Defs/Alt/Zigzag.lean
deaa35a2a10a6c4ac035cccd046733d0178cb89a9e79d09a67166ac977dcb63f  Chan/Defs/Base/Fractal.lean
07a27486d420a33c5423f425f0291b413bdef5ebffe95ee158563c63d0f20044  Chan/Defs/Base/Instance.lean
12fe4ffbea151cc6fb4022855435ec71303d8eacc2e17e13f9c7dccf9aa4f944  Chan/Defs/Base/Kline.lean
6552387625591fef7c77d2c7c78e3c9d8f8a0f202cfbc3ff6514066eb911afe0  Chan/Defs/Base/Pen.lean
0c1a9492e54f85a6360d393f404e2bfa08d43a69a98ed11a125d2daa0576a557  Chan/Defs/Base/Segment.lean
406b9d4807a2606f8c48bd14669836027e77f93b35bc2e59c13bd75fbd2b0a40  Chan/Defs/Center/Center.lean
ad68720f7de2e9664f364f5a5c8b9a88fd10504a96123876b48b92c99f82da56  Chan/Defs/Dynamics/Divergence.lean
2ff7f6376ce3bd0a6ac35c539c8f888af2e3e581db925415f59e43fef6e1b602  Chan/Defs/Dynamics/ForceSpec.lean
60a1da7359f1df4e42ef586ae5598268c1574e178238871b569077c3e863a1b7  Chan/Defs/Dynamics/Potential.lean
a430338fb62b6ec9c5a6e1633b21b02584e62aa1094290f7f1d1f31617b044e2  Chan/Defs/Dynamics/StructImpulse.lean
ab8e0ba2571d42ace2b0af0c93c2c13f893cb3b2bac9306037311a4e1d35a828  Chan/Defs/Level/Canonical.lean
5a32c37ad895cefd5fd20c2dd1c7a2d868a13864affcad780993e98cd790c48f  Chan/Defs/Level/CarryNine.lean
24d3cdafce3f3d0f557c1a334154416f6b3d187a2a86bd9d5f99b884e4bbae3d  Chan/Defs/Level/NoCap.lean
c94459f49a6f9d74e560453efee648dc29deb9467406e7d6f363f7f3686ea878  Chan/Defs/Level/Rule.lean
0620492a5972dedff931e0a40d776067c8024c15f4b9a3451259a00f1942e2f5  Chan/Defs/Level/SameLevel.lean
1d92dc779c3bccd5e65facbf33f0932a74ed596b6d440e44545605a79225fca6  Chan/Defs/Level/Tower.lean
db7fecbd28e3de7c10b9654b217649675181e519462f0eadae39512667ba84b9  Chan/Defs/Level/TrendType.lean
de0c8c61eefafe3fb2c86065e0ed181d71d7be633c577f1cf7b209090a447dc0  Chan/Defs/Limits/Liveness.lean
605b984901329a2c3ed7d9ca26c81023fbb9b9476dca287c98f282dee52efe7b  Chan/Defs/Order/Bar.lean
c449700a0d70b6f4f714bc90dd20d425850aa75203d61cbe2ddafe2ce2cc67f4  Chan/Defs/Order/IntervalAlg.lean
b75a2a9576973d2d731aa1006cfe4d58443ceecd859851ef38c2d26cf56c06be  Chan/Defs/Path/History.lean
2afe5605fc0557048f957a4f46d05d5806128b1699958ac6c0896e931aa73527  Chan/Defs/Path/Symmetry.lean
498eb3ea65f986f5ee3fc2a702c7150d60f84c18a1d16388e480bc10eb011457  Chan/Defs/Signal/Phase.lean
bf22ee74b3bce7b3b66ad99f8b7ca44cef726e3e9e2d76d34805da3d62b83fcc  Chan/Defs/Signal/Points.lean
```

### 7.4 构建日志、公理日志与镜像提交信息

- 完整构建日志：`/Volumes/AgentStorage/fm/tmp/fm-pre-2476-nine/BUILD.log`（3662 jobs 全部成功）
- 无告警构建日志：`/Volumes/AgentStorage/fm/tmp/fm-pre-2476-nine/BUILD.wfail.log`（`lake build --wfail` 零警告零错误，3662 jobs 全部成功）
- 公理核验日志：`/Volumes/AgentStorage/fm/tmp/fm-pre-2476-nine/AXIOMS.log`（96 条核心定理全部仅依赖标准公理 `propext`、`Classical.choice`、`Quot.sound` 之子集）
- 卫生扫描日志：`/Volumes/AgentStorage/fm/tmp/fm-pre-2476-nine/HYGIENE.log`（全目录零代码级 `sorry`/`admit`/`native_decide`/`axiom`/`unsafe`/`implemented_by`/`extern`，仅 3 处中文文档注释提及「无 `sorry`」）
- 内核对拍日志：`/Volumes/AgentStorage/fm/tmp/fm-pre-2476-nine/VERIFY_2476.log`（主枚举 155 条零分歧，G 项 36 条零分歧，合计 191 条全过）
- 镜像同步：本报告落盘后执行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "2476-nine"` 推送至 `wip/fm-pre-research-mirror`，因 git 提交 SHA 依赖本文件最终内容，具体镜像提交 SHA 于同步完成后的最终回报中给出。
