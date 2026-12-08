# FM-32（#2670，M12 笔）陈述草稿反例先行报告

可冻结 36 条，须改 0 条，须删 0 条，建议追加 3 条

- 仓库 `Newchanlun/NewChanlun`，票 #2670；核验工位非作者（起草方 `gemini-4-neon`），不带起草结论，自写 Python 移植与穷举。
- 任务书：提交 `20a60791767b23eddc1b438273eff5025ba7f76e` 的 `pack/w4-stmts/briefs/CEX-FM-32.md`，SHA-256 `95acdf49fef235a8aa43724a7ead4b2520dabb56c7bf9457d12fbd69c11b42f6`，核对一致。
- 草稿：提交 `8ad2a9594647c0644f09829004ed243b8058a4c8`，`Fm32Stmts.lean`（SHA-256 `188ab3f9afe31142ee614f9403f7a44bfa6fe9e55dd63935c01ecbe64253375f`，核对一致）、`Fm32Witnesses.lean`（SHA-256 `8946a2752a8210c38f0f33dbd5413e91ef3a4f3d6b2bf63e0fb53dbc2f3f9e11`，核对一致）；起草报告：提交 `a026de91a3369ab39625d72e1ad69f44e097b88a` 的 `pre-research/fm-pre-w4-draft-fm32/REPORT.md`（本目录 `draft-REPORT.md`，SHA-256 `65a1319935088cd4ec24ee216a150b734df2633c892a876afe66a28ba1545fb4`）。
- 基线：主干 `93e86d558563463f1765b880ae1eb91b454ee6b6`，本机核验副本 `rev-src/formal_math`（与基线逐文件相同）。
- 环境：SafeCode 本机 Linux，按 `LOCAL-ENV.md` 执行（任务书中 Mac、OrbStack、金源挂载、镜像同步的说法不适用）。Lean 只经 `lk.sh` 跑（断网、只读依赖、全机 Lean 锁）。`df -h /`：`/dev/sda3 479G 430G 50G 90%`。

## 一、方法与可信度

1. **自写移植**：`pensim.py`（`klineNormalize`、`scanLocalFractals`、`ValidPenPair`、`penPivots` 的折栈、回溯、修补与燃料、`connectPivots`、`parsePens`）、`readouts.py`（草稿 22 个辅助读数逐条移植）、`decomp.py`（`penChoicesSaturated`、`penChainUndominated`、`ValidPenDecomp`）。
2. **对拍 Lean**：`xcheck_gen.py` 生成 320 组用例（160 组随机原始列乘两种初始策略；160 组字段乱填的合并列：`source`、`lowAt`、`highAt` 随机，允许包含），每组在 6 条规则（老笔、新笔、六单位及各自开不相交开关）乘两种破平下输出 `penPivots` 的 `first` 序列与 `parsePens` 的端点对，共 5760 个签名、1210 支笔；Lean 侧 `#eval` 同一用例（`xcheck_XCheck.lean`），`diff` 为空（`logs/xcheck_diff.txt` 0 字节）。以下穷举结论均以此移植为准，关键见证另由内核 `decide +kernel` 复核。
3. **草稿重跑**：草稿 36 条陈述与 15 条见证在基线上整体过类型检查（`logs/lean_comb.log`：36 条 `declaration uses sorry` 均落在陈述文件，见证零错误）；15 条见证 `#print axioms` 均只依赖 `[propext]` 或 `[propext, Quot.sound]`，无 `sorryAx`。两文件无 `native_decide`、`axiom`、`unsafe`、`implemented_by`、`set_option`。
4. **平凡战术探针**：36 条陈述各单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`（`probe_<战术>.lean`，日志 `logs/probe_*.log`，汇总 `logs/probes_summary.log`）：216 次全部失败，无一步证完者，故无空洞陈述被平凡战术暴露。

## 二、第 1 点：「主干已有」各行核对（读陈述本身）

| 票面项 | 起草方所引 | 核对结论 |
|---|---|---|
| 1 解析输出满足 `ValidPenDecomp` | `Chan.Proofs.PenInvariantsDecomp.inv1_validPenDecomp`（`:121`）、`inv1_validPenDecompOld`（`:135`） | 属实。陈述为 `∀ r bars tie, ValidPenDecomp r bars (penPivots r bars tie)`，任意合并列、无 `IsInclusionFree`、不限 `klineNormalize` 输出，前提不多于票面。`parsePens` 与 `penPivots` 的连接由 `PenBridge.parsePens_length_eq` 等给出。 |
| 3 在线四态及转移 | `PenStateMachine.state_cases`、`code_*`、`state_reachable`、`state_persists`、`transition_allowed091`、`transition_from_*_extending`、`transition_realized`、四条 `transition_from_*_normalized`；`ChanTest.PenStateMachineWitnesses`、`ChanTest.PenTransitionCounterexamples` | 属实，附两点口径：`transition_allowed091` 以 `oneEvent091`（单步结构条件）为前提，是转移表的充分条件而非刻画；落入反向构造的四种转移只在「整列是某条原始列的规范化输出」前提下被排除（非规范化输入上有主干反例，原始时钟下另有反例）。16 种单步转移因此全部有结论（10 种允许并有实例、2 种延伸直跳反向延伸有见证、4 种在规范化输入上排除），前提差异是真实的数学边界，不是覆盖缺口。 |
| 8 声明式唯一性 | `MainlinePenRefutations.w7c_two_valid_pen_decomps`、`f6_sameStart_two_valid_pen_decomps`、`refute_b7_*`；`PenInvariantsUniqueness.tu12_r10_unique_decomp_any_rule`（`:1011`） | 属实。`tu12_r10_unique_decomp_any_rule` 的前提恰是 `IsInclusionFree bars` 加全表相邻两两 `ValidPenPair`，与草稿 `fm32AllAdjValid` 逐字相同；结论含 `∀ tie, penPivots r bars tie = scanLocalFractals bars`。 |

「主干已有」无不属实的行，不产生缺陈述。

## 三、第 2 点：第 7 项（最小确认延迟），逐条见证族与真伪判定

### 3.1 见证族与实算

统一见证族（`exp_unbounded_family2.py`，日志 `logs/exp_unbounded_family2.log`）：点价无包含列 `W = [2,1,2,3,4,3]` 重复 22 次（132 根），对每个截断点 `c` 取历史 `h_c = W[:c] ++ E`，`E` 是长度不超过 4 的六价尾（全列须无包含）。读数下标 `i` 取前缀 `W[:c]` 上第一笔的终点中心（`ie`）或起点中心（`is`），于是 `k = c - 1 - i` 随 `c` 无界增长，`h_c.take (i+k+1) = W[:c]`。

- 扫描的规则：`minMergedSpan ∈ {0,3,4,7,10}` 乘 `minRawSpan ∈ {0,3,4,9,12}` 乘不相交开关两值，共 50 条规则，乘两种破平，100 组；原始读数另乘两种初始策略。
- 结果：100 组全部成立，0 失败。每组从某个 `c₀ ≤ 33` 起到 `c = 132` 的每个截断点上，13 个读数在前缀 `W[:c]` 上全部「已有」，同时存在抹除尾 `E` 使整列上全部被撤销。所用 `E` 按规则与相位只出现三种：不相交开关关闭时一律 `[5,0,1]`；开启时 `[0,4]`（相位 5 用 `[0,1]`）。
- 前缀上「已有」的具体读数：去末一笔后第 0 笔为 `some`、按 `ie` 读的去末终点笔为 `some`、按 `is` 读的去末起点笔为 `some`、去末截断计数 `≥ 1`、`ie` 是保留端点、总笔数 `≥ 2`，原始列各读数同此（点价无包含，原始下标即合并下标）。整列：`parsePens = []`，上述读数分别变成 `none`、`0`、`false`。

| 序 | 陈述 | 前缀读数（截到 `i+k`） | 整列读数 | 判定 |
|---|---|---|---|---|
| 16 | `fm32_merged_penAt_unbounded` | 第 0 笔 `some` | `none` | 真实回溯（已报出的笔被撤销） |
| 17 | `fm32_merged_settledPenAt_unbounded` | 去末后第 0 笔 `some` | `none` | 真实回溯 |
| 18 | `fm32_raw_penAt_unbounded` | 同 16 | `none` | 真实回溯 |
| 19 | `fm32_raw_settledPenAt_unbounded` | 同 17 | `none` | 真实回溯 |
| 20 | `fm32_merged_penCount_unbounded` | `≥ 2` | `0` | 真实回溯（计数减少，不是只增） |
| 21 | `fm32_merged_settledPenCountUpTo_unbounded` | `≥ 1` | `0` | 真实回溯（计数减少） |
| 22 | `fm32_raw_penCount_unbounded` | `≥ 2` | `0` | 真实回溯 |
| 23 | `fm32_raw_settledPenCountUpToEnd_unbounded` | `≥ 1` | `0` | 真实回溯 |
| 24 | `fm32_merged_settledPenEndingAt_unbounded` | `some`（终点 `ie`） | `none` | 真实回溯，下标对齐（终点中心在前缀内且右翼已到） |
| 25 | `fm32_merged_settledPenStartingAt_unbounded` | `some`（起点 `is`） | `none` | 真实回溯 |
| 26 | `fm32_merged_hasPivotAt_unbounded` | `true` | `false` | 真实回溯 |
| 27 | `fm32_raw_settledPenEndingAtEnd_unbounded` | `some` | `none` | 真实回溯 |
| 28 | `fm32_raw_hasPivotAtEnd_unbounded` | `true` | `false` | 真实回溯 |

排除 FM-31 的三类假象：前缀读数已经存在（不是起初不存在）；计数是减少（不是只增）；终点、起点、端点读数按合并中心或原始来源末端对齐，且前缀已含右翼（不是下标错轴或越界缺省）。13 条的「无界」都由真实撤销撑起。

注意：13 条中 16 至 19、20、22 的读数形状（按序号读、总笔数）本身也能被「读数起初不存在」「计数只增」平凡地证伪延迟；陈述为真不依赖这一点，但证明可能走平凡路线，冻结件因此记录不了回溯。故建议追加两条强形式陈述（第七节），把「前缀已有、延拓撤销」写进结论；它们蕴含全部 13 条（`DelayedCausal` 对 `k` 单调，主干有 `delayedCausal_of_le`）。

### 3.2 撤销是解析器的取舍，不是声明式语义所强制（新发现）

`decomp.py` 在抹除例 `erasureFull28 = W⁴ ++ [2] ++ [5,0,1]` 上枚举全部 `2^11` 个子列（`t_decomp2.py`）：

- 老笔、新笔、六单位下合法分解各 3 个，其中 `[1,10,19,25]`（保留前缀全部三笔，再续一笔到顶 `5`）满足 `ValidPenDecomp`；开不相交开关时 `[1,10,19]` 合法。
- 而 `penPivots` 两种破平都输出 `[26]`（只剩新低点），`parsePens = []`。

即延拓后声明式合法性允许保留全部已报出的笔，`rewindPivots` 在新全局极值处逐级退栈到栈底并替换，才把它们全撤掉。已固化为内核见证 `fm32_witness_erasure_not_forced_by_validPenDecomp`（第七节，`#print axioms` 为 `[propext, Quot.sound]`）。这说明第 7 项的「无界」是 `parsePens` 这一算法的性质；它与第 8 项的非唯一性同源。按票面「发现受锁声明本身有问题时不改声明，在本票登记」，建议主控登记这一点：现行解析器在声明式语义允许保留时仍撤销已报出的笔。

### 3.3 自找有限延迟的「已落定」读数

`exp_settled_search.py`（日志 `logs/exp_settled_search.log`）：在 `W²⁰` 的 118 根前缀（6 条规则乘两种破平下前缀均有 12 笔）后接 2 至 3 根抹除尾，整列笔表为空。由此：

- 去末 `m` 笔（`m = 1…6`）全部被撤销；
- 只保留终点中心距末根至少 `D` 根的笔（`D = 0…30`）全部被撤销；
- 按原始来源末端定位同样被撤销（点价列上原始下标即合并下标）。

见证族的波幅固定（底 1、顶 4），新低 0 严格优于全部底，尖顶 5 严格高于全部顶，因此回溯深度不受价格档数限制：六价上就能撤销任意多笔。结论：起草方「去掉末一笔仍会被深层回溯改写」属实，且可推广到任意去末深度与任意时间缓冲；在现行解析器上找不到无条件有限延迟的非平凡读数。

### 3.4 「全相邻成笔」子类

- **是否自然**：子类前提与主干 `tu12_r10_unique_decomp_any_rule` 的前提逐字相同。在子类内 `penPivots r bars tie = scanLocalFractals bars`（对任意破平），解析器等于扫描；第 29 至 36 条与第 3 至 5 条因而是 `tu12` 与 FM-31 扫描前缀稳定性（`fm31_merged_scan_append_prefix`、`fm31_raw_settled_scan_append_prefix`）的推论。定义自然，结论不空。
- **是否窄到平凡**：非空（`allAdjRaw18` 等）。但很窄：点价 0..4、长度不超过 12 的无包含列约 2.8×10⁷ 条，满足老笔全相邻成笔的只有 1202 条；任何一个「噪声」分型（与邻分型不成笔）就会出子类。前提施加在整条历史（含未来）上，读法应是「事后已知整列无噪声时延迟为 1」，不是在线可判定的条件。建议文档串写明这一点（观察 3）。
- **6 条延迟 1 与 2 条端窗**：穷举见第四节，0 反例；延迟 0 失败由见证 `fm32_witness_allAdj_delay_zero_counterexample` 内核复核。

## 四、正向陈述穷举（第 2 项 3 至 5 条，第 7 项 29 至 36 条）

合并列（`exp_positive_merged.py`，日志 `logs/exp_positive_merged.log`）：
- 域一：点价 0..4、单根字段、无包含，按规则做「全相邻成笔」剪枝的深度优先穷举，长度不超过 13，规则 8 条（6 条常用加 `⟨0,0,false⟩`、`⟨0,0,true⟩`），两种破平。剪枝依据：全相邻成笔对前缀封闭（无包含与扫描前缀性对前缀封闭；成对条件的区间检查只读到 `b.center`）。每个节点核第 3 条（全部切分点）、第 29/30/31 条（全部 `i`）、第 35 条（全部 `j`）。
- 域二：区间价 0..3、字段乱填（`source`、`lowAt`、`highAt` 在 0..30 随机）、长度 6 至 12、随机 200000 条，按前提过滤后同样核对（`exp_positive_merged_fields.py`）。
- 结果：域一长度不超过 12 的节点数为老笔 1202、新笔 1202、六单位 626、三者开开关后 1106、1106、626、`⟨0,0,false⟩` 11470、`⟨0,0,true⟩` 8930（共 26268 条历史，每条两种破平、全部切分点与全部下标），0 反例（`logs/exp_positive_merged.log`）。域二满足前提且至少两个分型的（历史，规则）203 对，延迟核对 2224 次，0 反例（`logs/exp_positive_merged_fields.log`）。

原始列（`exp_positive_raw.py`）：
- 前提对前缀封闭的核对：原始区间 K 线价格 0..2（6 种 K 线，含点价、区间与包含）长度不超过 6 全穷举 55987 条历史，乘两种初始策略、8 条规则，两种前提的前缀封闭违例 0（`logs/exp_positive_raw_full_v2_l6.log`；该界内不足以成笔，正向陈述的核对数为 0，只用作封闭性检查）。
- 全穷举（`exp_positive_raw2.py` 甲段）：点价 0..3 原始列（相邻相等即包含）长度 7 至 9，两种初始策略、6 条常用规则、两种破平，满足前提的 13964 例；核对次数：第 4 条 169912、第 5 条 104904、第 32 条 83736、第 33 条 135224、第 34 条 135224、第 36 条 10584；0 反例。
- 定向随机（乙段）：6000 条随机之字形（每腿 4 至 6 根单调，区间宽 0 或 2，四分之一概率插入被包含的 K 线），满足前提的 68956 例；累计核对次数第 4 条 1747520、第 5 条 1680616、第 32 条 1521688、第 33 条 1574768、第 34 条 1574768、第 36 条 109312；0 反例，前缀封闭违例 0（`logs/exp_positive_raw2.log`）。
- 原定价格 0..3、长度到 10 的剪枝深搜因短长度段几乎不剪枝、耗时过长而中止，以上两段替代。

## 五、第 3 点：第 2 项五条

| 序 | 陈述 | 性质 | 核对 |
|---|---|---|---|
| 1 | `fm32_merged_dropLast_not_prefix_stable` | 否定（存在型） | 见证族（第三节）对 100 组规则与破平都给出无包含 `h ++ tail`，前缀去末非空、整列为空；撤销是真实回溯（3.2）。第四合取项可由第二、三项推出，冗余但无害。 |
| 2 | `fm32_raw_dropLast_not_prefix_stable` | 否定 | 同上，两种初始策略。 |
| 3 | `fm32_merged_allAdj_append_prefix` | 子类肯定 | 第四节穷举 0 反例。 |
| 4 | `fm32_raw_allAdj_dropLast_append_prefix` | 子类肯定 | 同上。去末一笔是必要的：末笔终点的右翼合并项在延拓中可继续吸收包含（见证 `fm32_witness_raw_full_pen_rewrites_at_right_wing` 内核复核）。 |
| 5 | `fm32_raw_settled_allAdj_append_prefix` | 子类肯定 | 同上。 |

否定见证就是第三节的真实回溯；肯定所用子类与第 7 项是同一组谓词（`fm32AllAdjValid`、`fm32RawAllAdjValid`、`fm32RawSettledAllAdjValid`）。

## 六、第 4 至 8 点

### 第 4 项（第 6、7 条）
- 第 6 条（开关开启时越过边沿必要）：对任意满足形状的分型对成立（顶的中心高点即整分型上沿，底的中心低点即下沿，由不相交条件直接推出），不需要 `a ∈ scan`。`exp_items_4_5_6.py` 随机合并列 30000 条上开关开启的合法对 762 个，0 违例。
- 第 7 条（开关关闭时只约束中心与右翼）：`ha : a ∈ scanLocalFractals bars` 必需（右翼须是 `bars[a.center+1]` 才能被区间检查约束）。随机合法对 14479 个，0 违例；老笔下点价 0..4、长度 7 的无包含列中有 730 个合法笔对的终点未越过起点 `fractalEdge`，确认开关关闭时越过边沿不是必要条件。
- 充分性：草稿的两个不充分见证（`standAboveMonotone`、`standAboveThenBreak`）都是「还没有反向分型」的边界情形，说服力弱。穷举找到稍强的例子 `1,0,1,0,2,0`：底分型（中心 1，上沿 1）之后出现严格站上上沿、首根相距 3 的顶分型（极值 2），6 条规则两种破平下仍为 0 笔（不成笔的原因是跨度不足）。建议见证替换或追加该例（观察 4），不构成阻断。

### 第 5 项（第 8 至 12 条）
- 第 8 条：六单位的原始跨度 `4` 不小于新笔的 `3`，其余条件相同，按定义成立；字段乱填的随机合并列 20000 条上六单位合法的 1572 对全部满足新笔，0 违例（`logs/exp_s8_s9_random.log`；规范化小界穷举内六单位无合法对，不计）。
- 第 9 条：在规范化输出上，老笔的中心差至少 4 推出两中心合并项之间至少三根合并 K 线、每根至少一根原始 K 线，故极值原始下标差至少 4；`ha`、`hb` 都必需（脱离规范化来源时极值下标可乱填，草稿见证 `fm32_witness_old_not_imp_new_unnormalized` 内核复核了非规范化反例）。全穷举（原始区间价 0..2 长度 6 至 7、0..3 长度 6）老笔合法 412 对、随机规范化输出（长度 8 至 16，20000 条乘两种初始策略）老笔合法 18949 对，0 违例。
- 第 10 至 12 条下界：
  - 合并长不超过 5：字段随机 32 万次、点价 0..4 全穷举 31248 次，0 违例；
  - 原始长不超过 6（老笔、新笔）与不超过 7（六单位）：原始区间价 0..3 长度不超过 6 全穷举（乘两种初始策略共 2222222 例）、0..2 长度不超过 7 全穷举（671846 例），0 违例；
  - 紧性：点价 0..5 上最短成笔原始长度为老笔 7（`0,2,0,1,2,0,1`）、新笔 7（`0,1,0,0,1,0,1`）、六单位 8（`0,1,0,0,0,1,0,1`）；合并长 6 在 `⟨3,0,false⟩` 下成笔（`0,1,0,1,0,1`）。三条下界都严格。草稿见证 `fm32_witness_three_rules_pairwise_separation` 内核复核了 7、7、8 的紧例。
- 三规则两两双向分离：草稿见证内核复核成立（新笔多于老笔、老笔多于六单位、六单位多于老笔用 7、7、8 根例；老笔多于新笔、六单位多于新笔用 14、15 根计数例）。

### 第 6 项（第 13 至 15 条）
- 量词形状 `¬ ∃ g, ∀ h i (hi : i < h.length), [IsInclusionFree h →] g h[i] = 读数 h i` 正是票面「只看当前 K 线就能判定」的意思；两条历史共享下标 `i` 处同一根 K 线（含全部字段）而读数不同即可否证。
- 第 13、14 条读的是 `penPivots`（保留分型），单个保留分型也算，文档串写明了；第 15 条读真实成笔终点，与票面「笔端点」最贴近。三条的见证都利用「右翼尚未到来」，与第 7 项第 26、28 条（任意前瞻都不够）合在一起才完整，票面允许合并，不构成阻断。
- 前提是否恰好：第 13、14 条的 `[Nontrivial P]` 恰好（单值时只有常值列，无分型）。第 15 条的 `fm32HasFourOrdered P` 充分但偏强：两价时无包含合并列只能是 0/1 交替点价，开关开启时恒无笔（穷举到长度 14，日志），故两价不够；三价已够（`1,0,1` 之后接 `2,1` 振荡再到顶 `2`，5 条开启开关的规则包括 `⟨9,12,true⟩` 下都给出见证，日志「three prices」）。起草报告观察 1「需 4 价」的说法偏强，陈述仍为真，不阻断。
- 同理，第 2、7 项的 `fm32HasSixOrdered P` 充分但偏强：`exp_five_values.py` 在 32 条规则乘两种破平上全部找到五价（0..4）抹除见证，其中 32 组只用到四价（`E = (0,1)` 或 `(0,3)`）。不阻断。

### 第 8 项
- 重跑：`fm32_witness_uniqueness_same_head_last_no_tie` 内核通过；Python 复核 20 根列的 6 个分型极值两两相异，老笔与新笔下相邻 5 对中仅第 3 对（中心 9 到 10）不成笔，`[1,5,9,18]` 与 `[1,10,14,18]` 同为 `ValidPenDecomp`，解析器两种破平都取后者（`logs/t_item8.log`）。
- 封闸：起草方做满两轮、未新增更弱的条件唯一性陈述，保留主干 `tu12_r10_unique_decomp_any_rule` 与 `parsePens` 的函数性，并入库一条歧义见证，符合「限两轮封闸、只保留算法确定性并记录歧义见证」。
- 文档串宽于陈述：「无平局」「仅一处相邻不成笔」两点只写在文档串，定理没有核验，建议加两个合取项（观察 5）。

## 七、36 条逐条表

穷举域缩写：F＝第三节见证族（100 组规则与破平，截断点到 132）；M＝第四节合并列穷举；R＝第四节原始列穷举；B＝第六节下界穷举；P＝第六节成对穷举。探针一列六种战术全部失败，记「全失败」。

| 序 | 陈述 | 票面项 | 穷举与界 | 探针 | 结论 |
|---|---|---|---|---|---|
| 1 | `fm32_merged_dropLast_not_prefix_stable` | 2 | F | 全失败 | 可冻结 |
| 2 | `fm32_raw_dropLast_not_prefix_stable` | 2 | F | 全失败 | 可冻结 |
| 3 | `fm32_merged_allAdj_append_prefix` | 2 | M | 全失败 | 可冻结 |
| 4 | `fm32_raw_allAdj_dropLast_append_prefix` | 2 | R | 全失败 | 可冻结 |
| 5 | `fm32_raw_settled_allAdj_append_prefix` | 2 | R | 全失败 | 可冻结 |
| 6 | `fm32_disjoint_validPenPair_crosses_fractalEdge` | 4 | P（随机） | 全失败 | 可冻结 |
| 7 | `fm32_validPenPair_crosses_right_wing` | 4 | P（随机） | 全失败 | 可冻结 |
| 8 | `fm32_validPenPair_sixBar_imp_new` | 5 | P | 全失败 | 可冻结 |
| 9 | `fm32_validPenPair_old_imp_new_normalized` | 5 | P | 全失败 | 可冻结 |
| 10 | `fm32_parsePens_eq_nil_of_merged_len_le_five` | 5 | B | 全失败 | 可冻结 |
| 11 | `fm32_old_new_eq_of_raw_len_le_six` | 5 | B | 全失败 | 可冻结 |
| 12 | `fm32_sixBar_eq_nil_of_raw_len_le_seven` | 5 | B | 全失败 | 可冻结 |
| 13 | `fm32_no_single_merged_bar_pivot_decider` | 6 | 见证内核复核 | 全失败 | 可冻结 |
| 14 | `fm32_no_single_raw_bar_pivot_decider` | 6 | 见证内核复核 | 全失败 | 可冻结 |
| 15 | `fm32_no_single_merged_bar_pen_endpoint_decider` | 6 | 三价、两价构造 | 全失败 | 可冻结（前提偏强，观察 2） |
| 16 至 28 | 13 条无界 | 7 | F | 全失败 | 可冻结（建议追加强形式） |
| 29 | `fm32_merged_allAdj_penEndingAt_causal_one` | 7 | M | 全失败 | 可冻结 |
| 30 | `fm32_merged_allAdj_penCountUpTo_causal_one` | 7 | M | 全失败 | 可冻结 |
| 31 | `fm32_merged_allAdj_hasPivotAt_causal_one` | 7 | M | 全失败 | 可冻结 |
| 32 | `fm32_raw_allAdj_settledPenAtRightEnd_causal_one` | 7 | R | 全失败 | 可冻结 |
| 33 | `fm32_raw_allAdj_penCountUpToEnd_causal_one` | 7 | R | 全失败 | 可冻结 |
| 34 | `fm32_raw_allAdj_hasPivotAtEnd_causal_one` | 7 | R | 全失败 | 可冻结 |
| 35 | `fm32_merged_allAdj_penAt_end_window` | 7 | M | 全失败 | 可冻结 |
| 36 | `fm32_raw_settled_allAdj_penAt_end_window` | 7 | R | 全失败 | 可冻结 |

共性检查：36 条前提均可满足（草稿见证内核复核）；未发现多余到使陈述空洞的前提，也未发现缺前提；读数的缺省值（`none`、`0`、`false`）不是任何一条结论成立的唯一原因。阻断清单（反例、前提不可满足、与票面意思不符、类型检查不过）全部为空。

## 八、建议追加的签名（3 条，已在基线上过类型检查）

修订后文件：`revised/Fm32Stmts.lean`（原文件加 2 条陈述）、`revised/Fm32Witnesses.lean`（原文件加 1 条见证与 2 个私有子列引理）；追加片段单列为 `revised/Fm32Stmts.append.lean`、`revised/Fm32Witnesses.append.lean`。合并检查（`Scratch/fm32/Comb2.lean`，日志 `logs/lean_comb2.log`）：38 条 `sorry`（36 加 2），零错误，新见证 `#print axioms` 为 `[propext, Quot.sound]`。

```lean
theorem fm32_merged_settled_pen_erased_after_delay (h6 : fm32HasSixOrdered P) (r : PenRule)
    (tie : PenTiePolicy) (k : Nat) :
    ∃ (h : History (MergedBar P)) (i : Nat),
      IsInclusionFree h ∧ i + k < h.length ∧
      (fm32MergedSettledPenEndingAt r tie (h.take (i + k + 1)) i).isSome ∧
      fm32MergedHasPivotAt r tie (h.take (i + k + 1)) i = true ∧
      fm32MergedHasPivotAt r tie h i = false ∧
      parsePens r h tie = []

theorem fm32_raw_settled_pen_erased_after_delay (h6 : fm32HasSixOrdered P)
    (policy : InitIncludePolicy) (r : PenRule) (tie : PenTiePolicy) (k : Nat) :
    ∃ (h : History (Bar P)) (i : Nat),
      i + k < h.length ∧
      (fm32RawSettledPenEndingAtEnd policy r tie (h.take (i + k + 1)) i).isSome ∧
      fm32RawHasPivotAtEnd policy r tie (h.take (i + k + 1)) i = true ∧
      fm32RawHasPivotAtEnd policy r tie h i = false ∧
      parsePens r (klineNormalize policy h) tie = []

theorem fm32_witness_erasure_not_forced_by_validPenDecomp :
    let bars := mkMergedPoints erasureFull28
    let fs := scanLocalFractals bars
    let keep := [fs[0]'(by decide), fs[3]'(by decide), fs[6]'(by decide), fs[9]'(by decide)]
    IsInclusionFree bars ∧
    keep.map LocalFractal.center = [1, 10, 19, 25] ∧
    ValidPenDecomp oldPenRule bars keep ∧
    (parsePens oldPenRule (mkMergedPoints erasurePref25) .preferEarlier).dropLast ≠ [] ∧
    parsePens oldPenRule bars .preferEarlier = [] ∧
    parsePens oldPenRule bars .preferLater = []
```

前两条的真值由第三节见证族支撑（100 组规则与破平、每个截断点都给出满足全部合取项的 `(h, i)`）；它们蕴含第 16 至 28 条，并把「前缀已有、延拓撤销」锁进结论，堵住证明走「读数起初不存在」「计数只增」的平凡路线。第三条是手给输入的具体见证，入 `ChanTest/`。

## 九、观察

1. **第 7 项结论与起草方一致，但性质需写清**：无界由真实撤销撑起，不是 FM-31 那类定义假象；同时撤销来自 `rewindPivots` 的全局退栈，声明式 `ValidPenDecomp` 在延拓后仍允许保留全部已报出的笔（3.2）。建议在票上登记这一受锁定义层面的现象，供后续判断解析器是否该在声明式语义允许时保留已报出的笔。
2. **价格档数前提偏强**：第 15 条三价即够（两价不够）；第 1、2、16 至 28 条五价即够（多数规则四价即够）。陈述仍真，不阻断；起草报告观察 1 的「须给 4 价 / 6 价」应改成「充分条件」。
3. **全相邻成笔子类的读法**：子类内解析器等于扫描（主干 `tu12`），第 3 至 5、29 至 36 条是 `tu12` 加 FM-31 扫描前缀稳定性的推论；前提约束整条历史（含未来），文档串宜注明「事后已知整列无噪声分型」。
4. **第 4 项不充分见证偏弱**：草稿两例都只是「还没有反向分型」。日志里有更强的例子（站上上沿且出现相距至少三根的顶分型，仍 0 笔），建议替换或追加。
5. **见证文档串宽于陈述**（不改陈述，建议改文档串或补合取项）：
   - `fm32_witness_dropLast_erased_all_rules`：在线状态只在老笔、取早下核验，原始列只核验 25/28 根一对，文档串读起来覆盖六规则与两对；
   - `fm32_witness_min_len_bounds_satisfiable`：文档串称核验「紧性」，定理只核验边界长度上为空，紧例实际在 `fm32_witness_three_rules_pairwise_separation`；
   - `fm32_witness_uniqueness_same_head_last_no_tie`：「无平局」「仅一处相邻不成笔」未入定理；
   - `fm32_witness_fractalEdge_not_sufficient` 的 `standAboveThenBreak` 文档串有一句不通的话（「`0` 下破前须用 `Nat` 改取底 `1`、破底 `0`」）；
   - `fm32_witness_delay_unbounded_all_readouts` 只取 `k = 14` 一个点，是单点见证不是族，文档串宜写明。
   各见证均写明了手给输入（`def` 名与具体数列），无隐藏输入。
6. **取晚破平下的相位翻转**：`preferLater` 时，等幅波浪上整条端点链随截断点在两组等价分解（中心 `1,10,…` 与 `7,16,…`）之间来回切换（`t_later.py`），不需要新极值也会改写去末笔。这是等值破平引起的另一类真实改写（与 #2321 裁定 F4 所述等值替换同类），记录备查；第 16 至 28 条的见证族不依赖它（取早破平下同样成立）。
7. 首轮几个后台 Python 穷举进程输出缓冲、日志被重跑覆盖，已用 `-u` 重跑，第四、六节数字取自重跑日志。核验副本 `rev-src/formal_math/Scratch/` 下原有的 `Smoke.lean` 在本任务收尾时已不在，本任务只删过自建的 `Scratch/fm32/`，未动该文件。

## 十、产物清单

- 报告：`REPORT.md`；起草方原件副本：`Fm32Stmts.orig.lean`、`Fm32Witnesses.orig.lean`、`draft-REPORT.md`（只读 `git show` 取出，哈希与任务书一致）。
- 修订文件（建议追加 3 条）：`revised/Fm32Stmts.lean`、`revised/Fm32Witnesses.lean`，追加片段 `revised/*.append.lean`。
- 移植与对拍：`pensim.py`、`readouts.py`、`decomp.py`、`xcheck_gen.py`、`xcheck_cases.json`、`xcheck_expected.txt`、`xcheck_XCheck.lean`、`logs/xcheck_lean.out`、`logs/xcheck_diff.txt`。
- 第 7、2 项：`exp_unbounded_family2.py`（正式见证族）、`exp_unbounded_family.py`（首版，只用一条固定抹除尾，取晚破平下相位翻转导致 46 组「前缀读数中途消失」，被第二版取代，日志保留作观察 6 的来源）、`exp_settled_search.py`、`exp_five_values.py`、`t_decomp.py`、`t_decomp2.py`、`t_later.py`、`t_sanity.py`。
- 正向陈述：`exp_positive_merged.py`、`exp_positive_merged_fields.py`、`exp_positive_raw.py`、`exp_positive_raw2.py`。
- 第 4 至 6、8 项：`exp_items_4_5_6.py`、`exp_s8_s9_random.py`、`t_item8.py`。
- 探针：`gen_probes.py`、`probe_<战术>.lean`、`run_probes.sh`、`parse_probes2.py`、`logs/probe_*.log`、`logs/probes_summary.log`；`probes_Probes.lean` 与 `logs/probes.log` 是六合一首跑，因 Lean 默认 100 条错误上限中断，作废（`parse_probes.py` 为其解析脚本），以分文件重跑为准。
- Lean 日志：`logs/lean_comb.log`（草稿原件合并检查与见证公理）、`logs/lean_comb2.log`（加追加件后的合并检查）。
- 各文件 SHA-256 见 `sha256sums.txt`。临时 Lean 文件放在 `rev-src/formal_math/Scratch/fm32/`，收尾已整目录删除；全程只用 `lake env lean`，未 `lake build`，`.lake/build` 中无本任务产物。
