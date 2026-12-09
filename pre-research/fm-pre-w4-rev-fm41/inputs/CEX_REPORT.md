# FM-41（#2718，M17 背驰与区间套）陈述草稿：非作者反例先行核验报告

- 票：Newchanlun/NewChanlun#2718（已读票面全文与唯一评论）。起草方 `gemini-4-neon`；本工位不是起草方，结论由本工位另做穷举、实算与证明草稿得出。
- 任务书：`/home/workspace/fm/tmp-work/w4/briefs-b6/CEX-FM-41.md`，SHA-256 `96bf6ad553b97061e988fabddbc5657868d60a4ecb89c9b043446f7611f166cd`（核对一致）；环境覆盖件 `LOCAL-ENV.md`，SHA-256 `3b4f7501ba265fa4c464a4c005897097d887d9f7aa84aeac6ee9e990999423b5`（核对一致）。票键 `fm41`。
- 输入（经 `git show` 只读取出，摘要均与任务书一致）：
  - `15ff392c3d…:pack/w4-stmts/draft/Fm41Stmts.lean`，SHA-256 `7f9d2a52af847da418409e0723329f726f69641e2651698fc4ff3ea1c3c34c18`
  - `15ff392c3d…:pack/w4-stmts/draft/Fm41Witnesses.lean`，SHA-256 `8fb9ce4070604396b4c25f4d772cea4f8cb1b5fce748e0886c5d4357333329f7`
  - `5d51a49594…:pre-research/fm-pre-w4-draft-fm41/REPORT.md`，SHA-256 `1069dafa5c940e8589c6206472dc5b1dc1c3bec741b90984b9cfe997e46f87f2`
- 基线：`rev-src/formal_math`（与 `2c89ae26c469cf584fff8c918f937bbfa5173b59` 逐文件相同，含已编产物）。Lean 4.36.0，经 `lk.sh` 断网、只读依赖、共享锁运行。未编译 Mathlib，未跑七步闸门。
- 主控规划件对照：`/home/workspace/fm/FM-MASTER-PLAN-v2.md`（SHA-256 `051c25e6…`，核对一致）M17 卡片与第 1.5.3 节；`w2-2296-plan-appendix.md`（SHA-256 `881a1cc7…`，核对一致）第六节 FM-41 行。
- 磁盘（`df -h`）：根分区 `/dev/sda3` 479G，已用 450G，余 30G（94%）。

## 〇、结论

可冻结 20 条，须改 2 条，须删 3 条，建议追加 2 条（对 `Fm41Stmts.lean` 的 25 条计数）。没有找到使任何一条陈述为假的反例；草稿与修订件都过类型检查；见证文件内核重跑通过，`#print axioms` 只有 `propext`、`Classical.choice`、`Quot.sound`。

- 须改：`divOnline_prefix_determined`（`rw [hpre]` 一步证完，空洞）、`divOnline_two_way_extension`（第二个合取项取空尾段 `[]` 即成立，与 M17 卡片的两可延拓不是一回事）。
- 须删：`divJudge_causal`（基线 `Chan.Proofs.SecondPointCandidatesCausality.divJudge_prefix_causal` 一项即得，起草报告称「未覆盖 `DivJudgeCausal`」不属实）、`divOnline_prefixObservable`、`divOnline_exists_prefixObservable`（对任意谓词 `Q`，`fun x => Q (prefixOf x n)` 与 `fun x => ∃ n, Q (prefixOf x n)` 都柱集可观测，与 `DivOnline` 无关）。
- 建议追加：`trendDiv_later_first_lt_last`、`divergentExit_internalReversal_gates_disjoint`（给第 6 项「互斥」一个不靠分派次序的读法）。
- 见证文件另有一处须改（不计入上面的条数）：`wit_firstPoint_and_confirmedCase_boundaries` 第 2 部分拿两条不同历史作比较，撑不起文档串「一类点不自动蕴含事后情形一标签」的说法，见第八节。

修订件 `revised/Fm41Stmts.lean`（24 条，全部 `sorry`）已在本机严格选项下过类型检查（24 条 sorry 警告，无其他输出）。

## 一、「基线已有」逐条核对（任务书第 1 点）

| 项 | 起草方说法 | 本工位读陈述后的结论 |
|---|---|---|
| 3 | `divTouchedCore_imp_crossedCore` 完全覆盖 | 属实。`Chan/Proofs/DivergenceCloseout.lean:113`，对全部参数陈述 `DivTouchedCore = true → DivCrossedCore = true`，方向与附录一致；反向跳穿反例 `Fm83Consol.b17_crossingNeedNotTouch`（`:170`）读过，成立。 |
| 4 | `nestedDivChain_of_strict`、`nestedDivChain_erase` 完全覆盖 | 属实。`:131` 全称蕴含；`:171` 保首项、尾列取任意 `Sublist`。 |
| 9b | 没有背驰的转折完全覆盖 | 属实，带限定：`Fm83Turn.b21_bigTurnWithoutSmallTrigger`（`:521`）与 `Closeout2322Regressions.w18b`（`:1848`）给出 `TurnWithoutSameLevelDiv = true`，「没有背驰」只相对各自给定的一个力度配方与该帧实际给出的比较窗。 |
| 9c | 区间套不必逐级背驰完全覆盖 | 属实。`Fm83NestLiteral.refute_b20_everyValidNestChainHasAllSameLevelDivProposal`（`:216`）否证全称加强式，`b20_marketTraceChecks`（`:203`）给严格链实例。 |
| 2 不穷尽部分 | 已有盘整判例 | 属实。`Fm83Consol.b16_samePrefixDifferentConfirmation`（`:139`）同前缀 `[8]` 真、`[12, 8]` 与 `[10]` 假；只在单枢盘整上。 |
| 6 不穷尽部分 | 已有 | 属实。`Fm83Turn.b18_finishedTurnWithoutThreeLabels`（`:494`）三标签全假，相对 `bigSpecW1` 一个配方。 |
| 10 | 七个可达向量已有六个 | 属实。`Fm2556ExtremeRefWitnesses.lean` 的 `1000`（`:61`）、`1100`（`:77`）、`1010`（`:94`）、`1110`（`:110`）、`1111`（`:127`）、`0000`（`:148`）逐条读过；缺 `1101`。「七个」的独立核算见下。 |
| 1 | `DivJudgeCausal` 未覆盖 | **不属实**（方向相反：基线已有而草稿当成缺）。`Chan/Proofs/SecondPointCandidatesCausality.lean:52` 的 `divJudge_prefix_causal` 就是 `DivJudgeCausal` 的展开式，草稿 `divJudge_causal` 由一项 `fun h₁ h₂ d z i j c hc hpre => divJudge_prefix_causal recipe mode d z i j h₁ h₂ c hc hpre` 证完（探针已跑通）。另：「在线背驰的后比较段右端即当下」是基线 `DivergenceLimitsNestedRightEnd.divSegment_last_eq_now`（`:270`）的直接推论（`scripts/Check.lean` 的 `divOnline_later_last_eq_now` 一行引用证完），起草报告未提。 |

没有查出「基线已有」被说成有而实际没有的项，所以不产生「缺陈述」。

**七个可达向量的独立核算。** 记向量为 `C1 C2 C3 C4`。基线三条无条件蕴含 `c3_imp_c1`（`:310`）、`c2_imp_c1`（`:318`）、`c4_imp_c2`（`:327`）给出上界：`C1 = 0` 时其余全为 0（1 个）；`C1 = 1` 时 `(C2, C4) ∈ {00, 10, 11}`、`C3` 任取（6 个），共 7 个。下界由实算给出：`scripts/exhaust.py vec` 照 `makesNewExtremeWith` 重写四读法，穷举长度 2 至 5、取值 `{0,1,2}` 的价格列、全部合法窗口对、锚覆盖取 `none` 或任意跨度、`trendStart ∈ [0, L)`、两方向，共 2,988,810 个实例，恰好取到这 7 个向量，无第 8 个（日志 `exhaust-vec.log`）。所以「七个」既是逻辑上界也是可达数，起草方说法成立。限定见观察 3。

## 二、逐条表（`Fm41Stmts.lean` 的 25 条）

探针列：依次单独试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`（`-DmaxErrors=100000`，默认心跳）；另加了少量判空洞用的一两步探针，列在括号里。第一次探针运行因 `maxErrors = 100` 提前退出，后半部分误显示为「全部一步证完」，已用无上限重跑，表中是重跑结果（`probes.log`、`probes-summary.tsv`）。

| # | 陈述 | 判定 | 探针一步证完 | 穷举或论证 | 说明 |
|---|---|---|---|---|---|
| 1 | `evalForce_causal` | 可冻结 | 无 | 实例 57,089,664（价格列长到 5），失败 0 | 势只读 `h.take t` 且 `t ≤ w.last`，前段 `earlier.last ≤ later.first ≤ later.last`，越界判定两边同步。非空洞。 |
| 2 | `forceWeaker_causal` | 可冻结 | 无 | 同上 | 由 1 得。 |
| 3 | `passes_causal` | 可冻结 | 无 | 同上，`w` 取指名窗、去锚窗、错首窗、错尾窗 | `matchesWindow` 为真时 `w` 的两跨度即 `spec` 的两跨度，`MakesNewExtreme` 只读到 `later.last`。 |
| 4 | `divJudge_causal` | **须删** | 基线一项 | — | 基线 `divJudge_prefix_causal` 已有；票面做法「已有的直接引用，不另证」。 |
| 5 | `divJudge_indepOfIndex` | 可冻结（按定义成立） | 六个都不行；`fun _ _ _ _ _ _ => rfl` 一项证完 | — | `divJudge` 的连接段下标是未用绑定 `_i`。票面无对应项，属模块规格 K-4 的兑现；起草方把它归第 1 项不妥，应改挂「模块规格义务」。 |
| 6 | `divJudge_mirrorEquiv` | 可冻结 | 无 | 逐行核对 | `divJudge` 只读 `steps` 的来源跨度、`closingDir?`、中枢的 `(start, stop)`；锚里的 `z'.core` 与覆盖不进 `MakesNewExtreme` 和 `evalForce`；`MirrorAntiSym` 加 `orientValue side.flip (-v) = orientValue side v` 使采样值逐点相等。核的两条前提多余但无害。 |
| 7 | `divOnline_prefix_determined` | **须改** | `grind`、`aesop`、（`rw [hpre]`） | — | 结论两边就是同一个列表改写，空洞。替换签名见第九节。 |
| 8 | `divOnline_prefixObservable` | **须删** | （`exact fun x hx => ⟨n, fun y hy => by rw [hy]; exact hx⟩` 的变体） | — | `scripts/Check.lean` 的 `prefixObs_of_fixed` 证明对任意 `Q` 成立，草稿一行实例化。 |
| 9 | `divOnline_exists_prefixObservable` | **须删** | （`exact fun x ⟨m, hm⟩ => ⟨m, fun y hy => ⟨m, hy ▸ hm⟩⟩`） | — | 同上，`prefixObs_of_exists`。 |
| 10 | `trendWindow_consolWindows_disjoint` | 可冻结 | 无 | 论证 | 两者读同一 `sameScope`；`trendWindow?` 要 `trendSide`（至少两枢），`consolWindowPair` 要恰一枢。不依赖 `side₁`、`side₂`。 |
| 11 | `trendDiv_consolDiv_disjoint` | 可冻结 | 无 | 论证 | `analyse depth h` 是函数，两侧拿同一帧；方向、配方、比较档不同都不影响作用域长度。见证 `wit_divConfirmed_not_prefix_determined` 使前提可满足。 |
| 12 | `trendEndClassify_disjoint` | 可冻结（按定义成立） | （`simp_all [trendEndClassify]`） | — | `trendEndClassify` 是 `decide (confirmedCase? … = some label)`，互斥来自 `Option` 单值。不平凡的读法见第四节与追加签名。 |
| 13 | `trendSide_eq_classifyTrend` | 可冻结 | 无 | 实例 22,222，失败 0 | 两者都只读各中枢的 `zZone.hull`；`gapUp` 是严格的 `a.hi < b.lo`，同一对不能既上跳又下跳，故 `classifyTrend` 的先上后下分派不吃掉下行情形。见第五节。 |
| 14 | `trendSide_sameScope_eq_classifyTrend` | 可冻结 | 无 | — | 13 的改写推论（`rw [halign]`），冗余但无错。 |
| 15 | `no_firstPoint_without_independent_exit` | 可冻结 | 无 | 论证 | 基线 `firstPoint_implies_structure_and_judge`（`SignalBasics.lean:278`）给出 `z.stop < cut`，本条是它的逆否，接近定义投影。 |
| 16 | `confirmedCase_divergentExit_has_independent_exit` | 可冻结 | 无 | 论证 | `z'.stop < finished.stop` 由 `TrendDiv` 的推进门得 `w.first < w.last`，配合 `Finished.inside` 的 `extract` 等式与 `endZ ≤ w.first` 反证；起草报告观察 3 的推理核对无误。前提可满足见 `wit_sellTrend_divergentExit_and_firstSell`。 |
| 17 | `oldTrend?_implies_post_turn_classification` | 可冻结 | 无 | 论证 | `find?` 的谓词投影加 `TrendKind` 三值分情形。前提可满足见 `wit_trendEndClassify_nonexhaustive`。 |
| 18 | `smallDivTriggersBigTurn_implies_sublevel_third` | 可冻结（定义投影） | 无 | 逐项对照 | 每个合取项都对应定义里的一个门（`subBreak … side.flip true` 内部读 `departureIndex? side.flip`，与结论一致）。文档串写明「由定义抽取」，没有夸大。 |
| 19 | `nestedDivChain_singleton_iff` | 可冻结（按定义成立） | （`simp [NestedDivChain, DivGeometry.checkedChain]`） | — | 单元素链的相邻对为空。 |
| 20 | `strictNestedDivChain_singleton_iff` | 可冻结（按定义成立） | （同上换 `StrictNestedDivChain`） | — | 同上。 |
| 21 | `nestedDivChain_pairwise_nested` | 可冻结 | 无 | 论证 | 相邻步传递成全序对（基线私有 `adjacent_iff_pairwise` 的公开版），层深严格降故长度不超 `k₀ + 1`。前提可满足见多格夹具见证。 |
| 22 | `strictNestedDivChain_pairwise_strict` | 可冻结 | 无 | 论证 | 跨度真包含可传递：若首末跨度相等，则中间项与首项互相包含，`Span` 外延相等，与相邻 `u ≠ v` 矛盾。 |
| 23 | `divOnline_two_way_extension` | **须改** | 无 | 论证 | 第一个合取项成立且非平凡（取 `[edge side z.core]`）；第二个合取项取 `tail₂ = []` 对一切输入成立，不用在线前提（`scripts/Check.lean` 的 `draft_two_way_second_by_empty_tail` 已证）。替换签名见第九节。 |
| 24 | `divConfirmed_return_by_projection` | 可冻结（定义投影，本意如此） | 无 | 逐项对照 | 结论是 `confirmedBy` 的 `DivOnline` 合取项与 `getLast?.any` 合取项，丢掉了 `tail.all` 与 `bounds?` 两项。文档串写明「经定义投影」，未把投影说成动力学结论。 |
| 25 | `divTouchedCore_return_by_projection` | 可冻结（定义投影，本意如此） | 无 | 逐项对照 | 同上，回拉谓词换 `touches`。 |

前提可满足：每条带前提的陈述都有草稿见证或基线判例给出满足实例（表中已注）；没有不可满足的前提。缺省值检查：`trendSide`、`classifyTrend` 在零枢时分别给 `false` 与 `none`，13 的等式在零枢、单枢上靠的是真实分支而不是缺省值；`evalForce` 越界给 `none`，1 至 3 在越界时两边同为 `none`、同为 `false`，结论不只因缺省值成立（穷举里越界与不越界的实例都有）。

## 三、第 1 项（在线背驰由前缀决定）

1. **三条 `DivOnline` 陈述空洞。** `DivOnline` 的输入是有限列表 `h`。`divOnline_prefix_determined` 的前提 `prefixOf x n = prefixOf y n` 改写后两边逐字相同，`rw [hpre]`、`grind`、`aesop` 一步证完。`divOnline_prefixObservable` 与 `divOnline_exists_prefixObservable` 对任意 `Q : List ℚ → Prop` 都成立（`prefixObs_of_fixed`、`prefixObs_of_exists`，`scripts/Check.lean`，已过内核），与 `DivOnline` 的内容无关。
2. **不平凡读法的检讨。**
   - `DelayedCausal` 延迟 0 的形状：`fun H i => DivOnline … (H.take (i + 1)) …` 满足 `DelayedCausal _ 0`，证明是 `intro H i _; simp [List.take_take]`（`scripts/Check.lean` 已证）。仍按类型成立，但它用的是仓内 `Chan.Defs.Path` 给「因果」定的正式口径，读者一眼能对上「前缀」按哪条输入读，比 `InfPath` 加 `prefixOf` 的写法更贴近票面「立项时先定前缀按哪条输入读」。
   - 给 `analyse` 加「前缀上的分析与整列一致」一类前提：`DivOnline` 在 `h` 上为真时后比较段右端恰为 `h.length - 1`（基线 `divSegment_last_eq_now`），同一个 `spec` 在更长历史上不可能再为真，所以这类前提下能说的只有「同一前缀同一结论」，仍是类型层面的事，加前提只增负担。
   - 结论：自由 `DivAnalysis` 下第 1 项只能按类型成立。最贴近票面的写法取 `DelayedCausal` 延迟 0，文档串写明「按类型成立」；「读到当下」引用基线 `divSegment_last_eq_now`，不另立。替换签名 `divOnline_delayedCausal` 见第九节，已过类型检查并已由上述两步证完。
3. **力度层三条（`evalForce_causal`、`forceWeaker_causal`、`passes_causal`）不空洞**：六个探针都不行，需要列表截取引理；与基线 `makesNewExtremeWith_causal`（只管极值比较）、`s1_with_divJudge_causal`（包在 `firstPointWith .unwired` 里）不重复。第 1 项真正的动力学内容在这三条里。
4. **`divJudge_*` 三条**：`divJudge_causal` 与基线重复（须删）；`divJudge_indepOfIndex` 按定义成立；`divJudge_mirrorEquiv` 不平凡，基线没有。

## 四、第 5、6 项（互斥）

- `trendEndClassify_disjoint` 按 `Option` 单值成立，`simp_all [trendEndClassify]` 一步证完，记为「按定义成立」。这与 `trendEndClassify` 文档串「对已见的终结事件只给一个标签」的设计本意一致，不算与票面不符。
- 票面「互斥」的不平凡读法是三种情形的**条件本身**两两矛盾、不靠分派次序。核对结果：
  - 情形一与情形二的位置门两两矛盾：情形一要 `endZ ≤ w.first` 且 `TrendDiv`，情形二要 `w.last ≤ endZ`；`TrendDiv` 为真时 `w.first < w.last`。本工位在 `scripts/Check.lean` 里把 `trendDiv_later_first_lt_last` 与推论 `divergentExit_internalReversal_gates_disjoint` 证完（只为确认它们为真，不作入库证明）。建议作为追加签名。
  - 情形三与前两者的条件可以重叠，现行定义的 `confirmedCase?` 文档串把「与反向第三类事件重叠时标签归谁」登记在 #2556 未决；基线 `Fm2556InternalBranchWitnesses.wit_b4_internal_vs_b1235_reverseThird`（`:304`）在 B4 写法下给出同一延拓上内部反转与反向三类同在。所以「条件两两矛盾」的强读法在情形三上不成立或未定，不宜陈述。
- `trendDiv_consolDiv_disjoint`：两侧方向、配方、比较档都可不同，论证见第二节第 11 行；作用域只由 `sameScope f.stage since h.length` 的长度决定，与这些参数无关，无反例。
- `wit_trendEndClassify_nonexhaustive` 的输入：两个 `DivFrame` 都由结构体证明字段在内核中核过，合法；分析器 `pairFrameAnalysis` 与价格列都是手给。`nonExhSpec` 的窗 `[3,4]`、`[7,8]` 正是该帧给出的趋势窗（不是靠窗口错配让 `TrendDiv` 为假），情形一不成立的原因是离开段幅度 11 大于连接段 8。不穷尽只相对这一个配方，文档串宜写明。

## 五、第 7 项（`trendSide` 与 `classifyTrend`）

- 两个函数都只读中枢个数与各中枢 `zZone.hull`，所以在 hull 列上穷举就覆盖全部输入形状。`scripts/exhaust.py trend`：hull 端点取 `{0,1,2,3}` 的全部合法闭区间（含单点区间、首尾相接的区间对、相交区间），中枢数 0 至 4，两方向，共 22,222 个实例，失败 0（`exhaust-trend.log`）。
- 不带前提的等式成立的原因：`gapUp a b` 是 `a.hi < b.lo`（严格），`gapDown a b` 是 `gapUp b a`；同一对同时上跳下跳会推出 `a.hi < b.lo ≤ b.hi < a.lo ≤ a.hi`，矛盾。所以 `classifyTrend` 先判上行再判下行的次序不会把「全下跳」的列吞成上行。
- FM-25 登记的「`classifyTrend` 承认两中枢首尾紧挨的趋势」指相邻中枢之间没有连接段（`a.stop = b.start`）。两读法都不看段下标，等式不受影响；受影响的是 `trendWindowOfDecomp?`（要 `prev.stop < z.start`），这类块被两读法同判为趋势但不产生趋势比较窗，`TrendDiv` 为假。属观察，不影响本项。

## 六、第 8 项

- `divOnline_two_way_extension`：第二种延拓取 `[]` 即对任意输入成立（已证），与 M17 卡片「既能延拓回中枢，也能延拓出下一个中枢」不是同一件事。卡片的前提也不同：卡片是「含两个已确认同级中枢且现价在后一个之上的历史」，不要求力度减弱。第一种延拓在自由 `DivAnalysis` 下对一切满足 `DivOnline` 的输入成立：取 `tail₁ = [edge side z.core]`，`DivOnline` 的两个来源（趋势、盘整）都给出同一帧末枢 `z` 与 `ahead side now (edge side z.core)`，`now` 落在后比较段内，所以离开侧核沿不越过后段极值 `cap`。「延拓出下一个中枢」需要固定分析器（自由 `DivAnalysis` 在更长历史上可以一律返回 `none`），现行接口下不可陈述；替换签名改成价格层：任意长、全程严格在离开侧核沿之外、每个前缀都不获确认的延拓。
- `no_firstPoint_without_independent_exit`、`confirmedCase_divergentExit_has_independent_exit`、`oldTrend?_implies_post_turn_classification`、`smallDivTriggersBigTurn_implies_sublevel_third`、四条嵌套链陈述：逐条核过，见第二节。都成立；15、17、18、19、20 基本是定义投影，文档串没有说成更强的东西。与票面对应：第 8a 项「第一类买卖点只对应情形一」只做到结构层两向桥接（起草方已在第三节如实登记），第 8c 项「小转大的必要条件」因定义把次级三类点写成合取门而成了投影，起草方也已登记。
- 起草报告第三节两处「强版不成立」：
  1. 第 8c 项：`smallTurnNoSubThirdAnalysis` 让次级帧没有任何中枢，于是小级确认背驰加大级 `oldTrend?` 不推出次级三类点。内核核过，作为自由接口下的分离见证成立；但次级帧在同一价格上零中枢、大级帧却有两枢，是自由分析器才有的退化构造，文档串宜写明「次级帧手给为无中枢」。
  2. 第 8a 项：见第八节，**这条反例没有撑住**。

## 七、第 9d 项（循环性的机检呈现）

两条 `*_return_by_projection` 的结论确是定义合取分量：`DivOnline` 来自 `confirmedBy` 第一合取项，`tail.any (returned z)` 来自 `match` 分支的第一合取项，帧与末枢由 `match` 的 `some f` 分支与 `getLast?.any` 取出。文档串用「经定义投影即可直接得到」，没有把投影说成动力学结论。陈述对任意 `spec`、`mode` 全称量化，也就机检地呈现了「没有用到力度」。可冻结。

## 八、见证与夹具

- **内核重跑**：`Fm41Witnesses.lean` 原文件加 11 行 `#print axioms`，本机 12 秒过完，无错误无警告；11 条见证的公理都只有 `propext`、`Classical.choice`、`Quot.sound`，无 `sorryAx`（`witness-kernel.log`）。草稿两份文件都无 `native_decide`、`axiom`、`unsafe`、`implemented_by`、`set_option`。
- **导入方向**：门禁在 `verification/runner/run.py:2751` 的 `allowed_edge`，`ChanTest` 车道只禁 `ChanChallenge` 与 `ChanExplore`，导入 `Chan.Audit.*` 允许；先例 `ChanTest/Fm10bChoiceSignal.lean:3` 与 `ChanTest/SignalWitnesses.lean` 都导入了 `Chan.Audit.*`。陈述文件放 `Chan/Proofs/` 只导入 `Chan.Defs.*`，也合规。
- **新夹具**：`sellTrendDivFrame`、`multiBarDivFrame`、`multiBarLowFrame` 的 `observed`、`chronological`、`boundary` 都是结构体证明字段，内核核过，满足 `DivFrame` 约束。价格列与分析器全是手给。`multiBarH` 段内有折返采样，端点差、正变差、单位速度正变差、段斜率四种读数在前后段上都不为零且不相等（见证内核核过 `(12, 6)`、`(14, 8)`、`(14, 11)`、`(3, 3/2)`），补上了 FM-25 报告的「原始价格即段端点」缺口；`sellTrendH` 仍是段端点序列，面积、斜率类力度在它上面依旧退化。
- **FM-25 夹具**：`ChanTest/SignalWitnesses.lean` 是 `public section` 未加 `@[expose]`，定义体对下游不透明；见证文件只经公开定理 `fixture_divframe_consol_ok.2.2.1`、`fixture_divframe_trend_ok.2.2` 引用，不依赖未公开的定义体。核对属实。
- **须改的见证**：`wit_firstPoint_and_confirmedCase_boundaries` 第 2 部分。`isFirstSell` 在 `sellTrendExtStage` 上求值，那是 `sellTrendH ++ [12]` 的分解；`confirmedCase?` 却在 `sellTrendH ++ [17]` 上求值。两个读数属于两条不同历史；在 `isFirstSell` 所在的那条历史上（尾段 `[12]`），`wit_sellTrend_divergentExit_and_firstSell` 恰好给出 `some .divergentExit`。所以这条见证不能说明「一类点不自动蕴含事后情形一标签」，文档串说得比陈述宽。建议改为同一历史上的反例：例如在 `sellTrendH ++ [12]` 上保持 `isFirstSell = true`，而让 `confirmedCase?` 用一个比较窗与该帧趋势窗不匹配的 `spec`（或一个力度不减弱的配方），使 `TrendDiv` 为假、标签为 `none`；或者干脆删去第 2 部分，只保留第 1 部分。自由接口下强版本身显然不成立（`firstPoint` 用的是任意 `judge`，`confirmedCase?` 用的是 `spec`），缺的只是一个同历史的见证。
- **文档串未标「手给」**：`sellTrendH`、`multiBarH`、`nonExhPreH`、`backH1`、`indepHTT` 等价格列与 `sellTrendAnalysis`、`nonExhAnalysis`、`backAnalysis` 等分析器的文档串没有写「手给」（只有 `fm41AnyBlockRule` 写了）。不阻断，入库前宜补。
- `wit_extremeRef_1101_c4_true_c3_false` 的窗口是手给的抽象窗，锚覆盖 `[0, 3]` 早于前比较段起点与 `trendStart`，文档串已写明位置关系，但没写「手给的抽象窗」。见观察 3。

## 九、阻断与替换签名（已在 `revised/Fm41Stmts.lean` 中替换并过类型检查）

**须改 1：`divOnline_prefix_determined` 替换为**

```lean
/-- 在线背驰由前缀决定：把整条历史 `H` 截到下标 `i`（含）后交给 `DivOnline`，所得读数满足
`Chan.Defs.Path.DelayedCausal` 延迟 0。自由 `DivAnalysis` 下 `DivOnline` 的输入本来就是有限前缀，
本条按类型成立，不含动力学内容；「读到当下」见基线 `divSegment_last_eq_now`。 -/
theorem divOnline_delayedCausal (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode) :
    Chan.Defs.Path.DelayedCausal
      (fun (H : List ℚ) (i : Nat) =>
        DivOnline rule analyse depth since (H.take (i + 1)) side spec mode) 0 := by
  sorry
```

**须改 2：`divOnline_two_way_extension` 替换为**

```lean
/-- 两可延拓（自由 `DivAnalysis` 下可陈述的价格层版本）：在线背驰成立时，同一分析帧的末枢 `z` 上，
既有全部样本落入闭核且使落核确认成立的非空延拓 `tail₁`；也对任意长度 `m` 有全部样本严格越过
离开侧核沿的延拓 `tail₂`，其每个前缀都不获事后确认。「延拓出下一个中枢」须固定分析器，此处不陈述。 -/
theorem divOnline_two_way_extension (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode)
    (hon : DivOnline rule analyse depth since h side spec mode = true) :
    ∃ (f : DivFrame rule depth h) (z : Center ℚ),
      analyse depth h = some f ∧
      (sameScope f.stage since h.length).getLast? = some z ∧
      (∃ tail₁ : List ℚ, tail₁ ≠ [] ∧ tail₁.all (touches z) = true ∧
        DivTouchedCore rule analyse depth since h tail₁ side spec mode = true) ∧
      (∀ m : Nat, ∃ tail₂ : List ℚ, tail₂.length = m ∧
        tail₂.all (fun p => ahead side p (edge side z.core)) = true ∧
        ∀ n, DivConfirmed rule analyse depth since h (tail₂.take n) side spec mode = false) := by
  sorry
```

成立的理由：`tail₁ = [edge side z.core]`（见第六节）；`tail₂ = List.replicate m now`，`now = h.getLast` 严格在离开侧核沿之外，任何前缀里都没有「不越沿」的样本，`confirmedBy` 的回拉合取项为假。

**须删**：`divJudge_causal`（引用基线 `Chan.Proofs.SecondPointCandidatesCausality.divJudge_prefix_causal`）、`divOnline_prefixObservable`、`divOnline_exists_prefixObservable`。修订件文件头注释已相应改写，并补上两处基线引用。

## 十、建议追加的签名（已加入修订件）

```lean
/-- 趋势背驰成立时，`spec` 指名的后比较段不退化：起点严格早于终点（由 `trendWindow?` 的推进门得出）。 -/
theorem trendDiv_later_first_lt_last (rule : BlockRule.{0}) (analyse : DivAnalysis rule)
    (depth since : Nat) (h : List ℚ) (side : Dir) (spec : ForceSpec) (mode : ForceCompareMode)
    (ht : TrendDiv rule analyse depth since h side spec mode = true) :
    spec.window.later.first < spec.window.later.last := by
  sorry

/-- 趋势终结情形一的位置门 `endZ ≤ w.first` 与情形二的位置门 `w.last ≤ endZ` 在趋势背驰成立时不能同时成立，
不依赖 `confirmedCase?` 的分派次序；情形三与前两者的条件重叠在 #2556 登记为未决，不在此陈述。 -/
theorem divergentExit_internalReversal_gates_disjoint (rule : BlockRule.{0})
    (analyse : DivAnalysis rule) (depth since : Nat) (h : List ℚ) (side : Dir)
    (spec : ForceSpec) (mode : ForceCompareMode) (endZ : Nat)
    (ht : TrendDiv rule analyse depth since h side spec mode = true) :
    ¬ (endZ ≤ spec.window.later.first ∧ spec.window.later.last ≤ endZ) := by
  sorry
```

两条在 `scripts/Check.lean` 中已由本工位证完（只为确认为真，不作入库证明）；六个平凡探针都不能一步证完（`probes-revised-summary.tsv`）。

## 十一、穷举的界与实例数

| 脚本 | 对象 | 界 | 实例数 | 失败 |
|---|---|---|---|---|
| `exhaust.py force` | 陈述 1、2、3 | 价格列长 0 至 4、取值 `{0,1,2}`；全部合法窗口对；锚 `none` 或 `[0,1]`；势三种（现价、过去全体均值这一非局部势、依赖历史长度的势）；读法两种；端点约定三种；尾段 `[]`、`[9]`、`[-3, 7]`；两方向、两段、两档；`passes` 的 `w` 四种 | 9,340,704 | 0 |
| `exhaust_force5.py force` | 同上，价格列长放到 0 至 5 | 同上 | 57,089,664 | 0 |
| `exhaust.py trend` | 陈述 13 | hull 端点 `{0,1,2,3}`；中枢数 0 至 4；两方向 | 22,222 | 0 |
| `exhaust.py vec` | 第 10 项向量 | 价格列长 2 至 5、取值 `{0,1,2}`；全部窗口对；锚 `none` 或任意跨度；`trendStart ∈ [0, L)`；两方向 | 2,988,810 | 取到恰 7 个向量 |

`exhaust.py force` 的第一次运行（价格列长到 5）报了 1,312,755 个失败，查明是本工位的生成器在 `h₁` 短于 `later.last + 1` 时仍接尾段，使前提 `h₁.take (L+1) = h₂.take (L+1)` 不成立；加上前提过滤后重跑为 0 失败。那次运行的日志已被覆盖，原因如实记在这里。

Python 模型逐行照 `ForceSpec.lean`、`Divergence.lean`、`TrendType.lean` 重写（`Fraction` 精确算术）；依赖自由 `DivAnalysis` 与 `DivFrame` 的陈述（10、11、15 至 25）在小模型上无法有意义地穷举全部帧，改用逐行论证，其中 23 的第二合取项、7、8、9、4 的空洞或重复已在 Lean 中证实，追加的两条已在 Lean 中证完。

## 十二、观察

1. 自由 `DivAnalysis` 使若干票面项只能按类型成立或只能写成定义投影（第 1、8a、8c、8f 项）。要得到不平凡的版本，需要把分析器约束到由同一底层路径提取的规范塔，并给出跨前缀、跨层的一致性；这是声明层的缺口，不是陈述起草的问题。建议在票上登记为未决并写明缺什么：「延拓出下一个中枢」与「小转大必要条件的非预设版」都卡在这里。
2. `divJudge_indepOfIndex` 与 `divJudge_mirrorEquiv` 是模块规格义务（K-4、K-2），票面待证清单没有列；起草方挂在第 1 项下。建议在对账表里单列「模块规格兑现」。
3. 第 10 项的 `1101` 只在手给抽象窗上可达。由 `trendWindowOfDecomp?` 造出的趋势窗，锚覆盖落在 `[earlier.last, later.first]` 内，基线 `c2_imp_c3_of_cover_within` 给出 `C2 → C3`，`1101` 不可达；盘整再离窗的锚覆盖可早于前比较段，但若 `trendStart` 取本走势起点的底层坐标，覆盖仍在 `[trendStart, later.first]` 内，`c4_imp_c3_of_cover_within` 给出 `C4 → C3`。所以「七个可达」是对抽象窗而言；基线六个向量也用抽象窗，口径一致，但 `1101` 见证的文档串宜写明「手给抽象窗，结构窗上不可达」。
4. 第 2 项的趋势场景见证 `wit_divConfirmed_not_prefix_determined` 与修订后的两可延拓定理（`m = 1` 即一真一假）合起来给出了「事后确认不由前缀决定」的一般形与具体形，第 2 项不需要另立陈述。
5. 第 9b、6 不穷尽、8c 分离等判例都只相对一个力度配方；入库文档串宜一律写明配方，避免读成对一切配方成立。
6. `trendSide_sameScope_eq_classifyTrend` 是第 13 条的改写推论，留着无害，证明阶梯上可直接 `rw` 后引用。

## 十三、文件与 SHA-256

见回复正文（本文件自身的摘要无法写进自身）。脚本：`scripts/gen_probes.py`、`scripts/parse_probes.py`、`scripts/exhaust.py`、`scripts/exhaust_force5.py`、`scripts/make_revised.py`；Lean 草稿：`scripts/Check.lean`、`scripts/Probes.lean`、`scripts/ProbesRev.lean`；日志：`stmts-typecheck.log`、`witness-kernel.log`、`probes.log`、`probes-summary.tsv`、`probes-revised.log`、`probes-revised-summary.tsv`、`check.log`、`revised-typecheck.log`、`exhaust-*.log`、`df.log`；输入副本：`src/`；修订件：`revised/Fm41Stmts.lean`。
