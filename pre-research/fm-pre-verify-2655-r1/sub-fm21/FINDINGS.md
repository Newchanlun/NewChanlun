# PR #2655（#2649 部分）文档串审读：LevelTowerBasics.lean 与 LevelTowerWitnesses.lean

被审：`/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2655-r1/head/` 下两文件（头 4c6eaaad）。
定义查证：`src/Chan/Defs/Level/{Tower,Canonical,Rule,SameLevel,NoCap}.lean`、`src/Chan/Defs/Alt/CutChain.lean`、`src/Chan/Defs/Path/History.lean`、`src/Chan/Proofs/{CanonicalTowerBase,CutChainBasics,CanonicalTowerHistory,CanonicalTowerExistence}.lean`。

## 1. 阻断项清单

### B1. LevelTowerBasics.lean:1046、1048（confirmed_present_cut_descends）「层号」与本模块自定的层号口径差一

原句（逐字，1046 行）：
> 对任意塔快照函数 snap、历史 h、原始切点 j 与层号 lo ≤ hi，

原句（逐字，1048 行）：
> 则第 lo 层同样满足 cutPresent snap lo j h = true 且 Chan.Defs.Path.Confirmed (cutPresent snap lo j) h。

不符依据：
- 签名里 lo、hi 是 `cutPresent` 的切点行下标：`cutPresent snap k j h := ((snap h).cuts[k]?).any (fun row => row.contains j)`（41 行），读的是 `cuts[lo]`、`cuts[hi]`。
- 同一模块对「层号」已有明文口径：806 行「正深度层 upper（层号 k + 1，对应切点行 t.cuts[k]? = some row）」、1000 行「正深度层 upper（层号 k + 1）」，与 `LevelTower.closingDir?` 的 depth 一致（depth 0 读底层，depth n+1 读 `t.cuts[n]?`）。按此口径，「第 lo 层」对应 `cuts[lo - 1]`，而结论实际读的是 `cuts[lo]`，下标差一；lo = 0 时会被读成底层（底层每个原始位置都是边界），与实际读数不符。
- 实算（Check3.lean，常值快照 `snapC := fun _ => confirmationTower`）：`cutPresent snapC 0 1 [] = false`，而深度 0 阶段（底层）原始边界为 `[0, 1, …, 9]`，含 1；`cutPresent snapC 0 3 [] = true` 读的是深度 1 阶段边界 `[0, 3, 6, 9]`。即 `cutPresent snap 0` 是「第 0 个切点行」＝深度 1，不是「第 0 层」。
- 判断理由：这不是措辞偏好，而是同一文件里「层号」被定义为 cuts 下标加一后，本句沿用「层号」却指 cuts 下标本身，属「下标与定义不符」。

建议替换句（一句换一句）：
- 1046 行换为：
  > 对任意塔快照函数 snap、历史 h、原始切点 j 与切点行下标 lo ≤ hi（第 k 个切点行即 cuts[k]，对应层号 k + 1），
- 1048 行换为：
  > 则第 lo 个切点行同样满足 cutPresent snap lo j h = true 且 Chan.Defs.Path.Confirmed (cutPresent snap lo j) h。

除 B1 外未发现阻断项。特别核查的各点结论见第 2、3 节。

## 2. 观察清单（不阻断）

O1. LevelTowerBasics 模块文档（9 行）称「若干定理」，但本模块还公开导出三个定义 DepthShiftRank、DepthShiftAgreement、cutPresent；所列六个主题（已实现层、合法塔、重起运行、切点存在读数、嵌套切点族、空塔）与模块内八条定理逐一对得上，没有列出模块里没有的主题。已实现层三条（realized_stage_alternates_iff_odd_nonlast、stage_segment_eq_direct_coarsen、realized_stage_seam）都只在 .firstSegment 下成立，模块文档没写，但第二句「各条的前提与结论见各自的陈述」已把前提指回各条，三条的文档串也都写了 .firstSegment，不构成误导。可选改为「若干定义与定理」。

O2. DepthShiftAgreement 在本模块及 src 全部 Chan/、ChanTest/ 中没有任何使用（grep 无命中），local_canonical_restart_cuts_iff 只用 DepthShiftRank。文档串与定义体相符，只是公开了一个未用的谓词。

O3. valid_tower_threefold_and_base_width（866–867 行）「相邻两行之间的三倍覆盖 ThreeFold」是意译。ThreeFold 定义为「按 rows 顺序，后一行每个块至少包含前一行三个块」。名字已点明，不阻断，可选改为「后一行的每个块至少包含前一行的三个块（ThreeFold）」。

O4. local_canonical_restart_cuts_iff（977 行）「前 k 行切点……按同一策略 dir 实现出阶段 st」没有明写起点是 Stage.bottom base（签名 `realize dir (Stage.bottom base) (t.cuts.take k)`）。「前 k 行切点」加上「保留原始坐标」已经足以推出起点是底层，不阻断。

O5. reported_prices_top_checks（21 行）与 samelevel_unshifted_restart_changes_cuts（286 行）把 `BlockRule.ends` 的返回值叫「候选块尾」，但返回的是（块尾, 评分）对表，例如 `[(4, 0)]`、`[(3, 0)]`，可能被误读成块 (4, 0)。可选改为「候选（块尾, 评分）表」。另外 21 行没写 past = []，但 sameLevelRule 0 的 rank 不读 past。实算 `ends 0 reportedBase.items [7] 1 = [(4,0)]`，与 past = [] 时相同，结论不依赖 past。

O6. confirmed_flag_upper_before_lower（358 行）「上层块 (0, 3)（深度 1）」用的是深度 1 阶段的局部下标，「下层块 (6, 9)」用的是底层坐标，底层的局部下标等于原始坐标。同一句里两种坐标并用而没有标注。实算深度 1 阶段 raw = [0, 3, 6, 9]、局部切点 [0, 3]，所以 (0, 3) 对应原始区间 [0, 9)；句首有「原始切点 9 对应的」限定，读者能还原，不算数值不符。可选改为「上层块（局部下标 (0, 3)，即原始区间 [0, 9)，深度 1）」。
另外，「标志……于段数 n = 10 首次为 true」所读的 reads 分量是 `lo.contains 9 && flag`，n ≤ 8 时被 contains 短路，定理本身没有逐点给出这几处的裸标志值。实算裸标志 `delayed.confirmed 0 xs [3,0] 6 9` 在 n = 0..9 都是 false、n = 10 是 true，与文档说法一致。上层标志在 n < 9 时第二行不存在，「首次」也成立。不阻断。

O7. LevelTowerWitnesses 没有模块文档（/-! … -/），也没有节标题。28 个公开定义都没有文档串，其中 firstFlag、restartFirstEnds 两个公开辅助定义的边界行为也没有文档串可审。审读标准只约束已有的文档串，不阻断。两者的实际边界行为备查：firstFlag 在 stages? = none、levels[k]? 越界或局部切点不足两个时返回 none（实算第 2 层为 none）；restartFirstEnds 在 stages? = none 时返回 none。

O8. distinct_full_legal_trees 文档串只写「手构规则 freeExtension」，没有描述它的 rank（i + 3 ≤ j、j ≤ 长度且 CanSeedCenter 时给 some (j - i)，confirmed 恒为 false）。文档串里出现的结论都与陈述逐项相符，不阻断。

## 3. 已核无误的声明

模块文档（LevelTowerBasics 6–11 行，含标题「# 级别塔基础性质」与两句正文）已核，见 O1。LevelTowerBasics 没有 ## 节标题。LevelTowerWitnesses 没有模块文档和节标题。

LevelTowerBasics（公开声明共 11 条）：
- 定义：DepthShiftRank、DepthShiftAgreement、cutPresent（「该行不存在时返回假」与 `Option.any` 在 none 上返回 false 相符）
- 定理：realized_stage_alternates_iff_odd_nonlast、valid_tower_threefold_and_base_width、stage_segment_eq_direct_coarsen、local_canonical_restart_cuts_iff、realized_stage_seam、parent_has_unique_rightmost_descendant、empty_canonical_iff_all_valid_empty
- confirmed_present_cut_descends：除 B1 的层号下标外，其余句子已核无误。它对「确认」的解释是 Chan.Defs.Path.Confirmed（`∀ tail, f (h ++ tail) = f h`），配合 hpos 读作「在全部有限延拓中保持为 true」，并明写「不是规则接口的 BlockRule.confirmed 标志」，正确。

策略前提逐条核对：
- 签名为 .firstSegment 的三条（realized_stage_alternates_iff_odd_nonlast、stage_segment_eq_direct_coarsen、realized_stage_seam），文档串均以「在首段方向策略 .firstSegment 下」开头。
- IsLocalCanonical、DepthShiftRank、k ≤ t.cuts.length、hprefix 均写进了 local_canonical_restart_cuts_iff。
- ValidDecomp 与 MinThree 均写进了 valid_tower_threefold_and_base_width。
- `stages? = some` 由 LevelTower 的 realized 字段恒成立，文档串里写成「已实现出」，不缺。
- `i + 1 < upper.items.length` 已写进 realized_stage_seam。
- `i < k` 与两处 `rows[·]? = some` 均写进了 parent_has_unique_rightmost_descendant。

LevelTowerWitnesses 带文档串的 10 条定理，均写明输入、规则、塔是手给或手构，没有把具体输入上的事实写成一般结论：
- reported_prices_top_checks
- confirmation_flag_not_inherited
- rightmost_completed_blocks_disjoint
- distinct_full_legal_trees
- free_extension_no_uniform_bound：全称结论，与签名 `∀ bound, ¬ CarryBoundedProp freeExtension bound` 相符
- fixed_singleton_unbounded：对任意 n 的结论，签名同样是任意 n，并限定在手给 soleSegment、singletonRule 上
- deterministic_without_local_existence
- samelevel_unshifted_restart_changes_cuts
- nocap_restart_keeps_suffix_on_joined24
- confirmed_flag_upper_before_lower

LevelTowerWitnesses 的 28 个公开定义（policy、exactTriples、reportedBase、confirmationOmitted、alternating9、alternating12、confirmationTower、firstFlag、rightmostTower、rowLastBlock、freeExtension、groupedThree、groupedFour、soleSegment、singletonRule、soleRow、repeatSingleton、shiftedBaseTower、restartFirstEnds、ps、b、r1、r2、lo、hi、tower、delayed、reads）都没有文档串，无可审。它们在定理文档串里被引用的数据已逐个对照，见第 4 节。

两文件均无「课号:行号」引用（grep `\[0[0-9][0-9]:` 无命中），不需要核博文。

## 4. 实算命令与关键输出

命令（草稿目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-verify-2655-r1/sub-fm21/`，非 module 体例）：
```
orb -m ubuntu bash -c 'cd /var/tmp/fm-pre-verify-2655-r1/repo && source scripts/fm_env.sh >/dev/null && cd formal_math && lake env lean /Volumes/AgentStorage/fm/tmp/fm-pre-verify-2655-r1/sub-fm21/Check1.lean'
（Check2.lean、Check3.lean 同式）
```
关键输出：
- 段数 `(reportedBase, alternating9, alternating12, b, ps.length, soleSegment)` = `(4, 9, 12, 24, 25, 1)`：与文档的「4 段」「9 段」「12 段」「24 段（25 点价位表）」「单段」相符。
- reportedBase 各段（入口, 出口）= `[(5,6),(6,0),(0,2),(2,1)]`，即价位 [5, 6, 0, 2, 1]；soleSegment = `[(0,1)]`，即价位 [0, 1]。
- 切点表：confirmationTower `[[0,3,6,9],[0,9]]`；rightmostTower `[[0,3,6,9,12],[0,9]]`；shiftedBaseTower `[[0,3,6,9]]`；tower `[[0,4,9,14,18,23],[0,18]]`；groupedThree/groupedFour `[[0,3,6,12],[0,12]]` / `[[0,4,8,12],[0,12]]`。全部与文档相符。
- `(sameLevelRule 0 noCapRule).ends 0 reportedBase.items [7] 1 = [(4, 0)]`：结论不依赖 past（O5）。
- firstFlag 第 0/1/2 层 = `(some false, some true, none)`；confirmationTower 各层（raw, 局部切点）= `[([0..9],[0,3,6,9]), ([0,3,6,9],[0,3])]`。
- `rightmostTower.cuts.map rowLastBlock = [some (9,12), some (0,9)]`；半开区间 [9,12) 与 [0,9) 互不相交。
- 裸标志 `(List.range 11).map rawLow`（`delayed.confirmed 0 xs [3,0] 6 9`）= 前 10 个 false、第 11 个（n = 10）true；`(List.range 11).map reads` = 9 个 `(true,false,false)`、`(true,false,true)`、`(true,true,true)`。
- `upperRaw 9 = upperRaw 10 = some ([0,3,6,9],[0,3])`：深度 1 的局部块 (0, 3) 对应原始区间 [0, 9)（O6）。
- `(restartFirstEnds shiftedBaseTower 0, … 1) = (some [(3,0)], some [])`；shiftedBaseTower 塔顶 raw `[0,3,6,9]`、共 3 段。
- B1 证据（Check3.lean）：`(cutPresent snapC 0 1 [], cutPresent snapC 0 3 [], cutPresent snapC 1 3 [], cutPresent snapC 1 9 [], cutPresent snapC 2 0 []) = (false, true, false, true, false)`；各阶段 raw = `[[0..9],[0,3,6,9]]`。
- Check1 第 25 行与 Check3 第 14–15 行出现与审读无关的 #eval 体例错误（字段推断失败、Option Dir 不能 #eval）；前者已在 Check2 改写重跑，得到上述阶段数据。
- 被审定理本身由仓内已编译模块给出（decide +kernel），文档里与陈述逐字重合的数值不另行重证。
