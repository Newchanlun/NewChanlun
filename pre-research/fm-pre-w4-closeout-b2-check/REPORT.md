# W4 批 2 结论对账评论草稿核对报告（#2649、#2650、#2651）

核对对象：分支 `wip/fm-pre-research-mirror` 提交 `d588e16b991fc6c71bb0c11de3b1db007b88e2b6` 的 `pre-research/fm-pre-w4-closeout-b2/` 下 `draft-2649.md`、`draft-2650.md`、`draft-2651.md`；`CHECK.md` 只作线索。

依据：
- 三张票正文与全部评论（`src/body-*.md`、`src/issue-*.txt`、评论编号 `src/ids-*.txt`）。
- PR #2655 头 `8eb020aa93b61554864f1bf0107e0cd1fa9e449e` 上七个新增文件的 Lean 陈述；主干定理读 `origin/main`（`a06feb0796521f1967f36332409f061ce59fff92`）。PR 头的 `formal_math/` 与 `origin/main` 只差这七个新增文件（`git diff --stat HEAD origin/main -- formal_math` 为 7 个文件、3629 行删除），所以主干声明在 PR 头检出里读。
- PR #2655 正文与评论（`src/pr-body.md`、`src/pr-2655.txt`）。
- #2649 起草报告 `7a2ca5eed44e6b3be9a584812fb63d17e4e40208:pre-research/fm-pre-w4-draft-fm21/REPORT.md` 与反例先行报告 `9d2d8234ae176e61c8d47e4b4e1c7046bd396276:pre-research/fm-pre-w4-cex-fm21/REPORT.md`，只用来查第 8 项的候选清单与第 4 项的前件，不当证据。

环境：OrbStack Ubuntu `/var/tmp/fm-pre-w4-closeout-b2-check/` 无 blob 稀疏克隆（`formal_math`），未编译，未启动 lake。

## 总结论

| 草稿 | 结论 |
|---|---|
| `draft-2649.md` | 改后可发布（替换 6 处，其中 1 处为插入） |
| `draft-2650.md` | 改后可发布（替换 1 处） |
| `draft-2651.md` | 改后可发布（替换 2 处） |

## B 项：名字（三稿合并）

脚本 `names.py` 解析 PR 头检出的全部 `formal_math/**/*.lean`（命名空间栈、声明关键字、结构字段），对草稿里以 `Chan.` 或 `ChanTest.` 开头的全限定名逐一查找，结果在 `names.out`：#2649 62 个、#2650 35 个、#2651 84 个，共 181 个（与 CHECK.md 所列个数相同），全部找到，无拼写或命名空间错误。本报告替换句新引入的全限定名也按同法核过（见文末）。各替换清单的「原句」经 `origcheck.py` 核对，在对应草稿中各恰好出现 1 次。

## draft-2649.md（FM-21）

### A 完整性

票面 10 项拆为 1、2a、2b、3a、3b、4、5、6a、6b、7a、7b、8、9a、9b、10a、10b，与票面每项的分句一一对应，无漏项、多项或编号错位。第 6 项后半句提到的附录猜想（规则在任一切点都能吸收前导段）草稿没有交代去向，见 6b 替换。

### C 描述不宽于陈述（逐项）

- 1：`validDecomp_emptyTower`（任意 `r dir base`）、`emptyTower_checks`（前提 `r.ends 0 base.items [] 0 = []`）与陈述一致。
- 2a：`realized_stage_seam` 前提为 `t.stages? = some (levels, top)`、第 `k + 1` 层 `upper`、`i + 1 < upper.items.length`，结论 `t.closingDir? (k+1) i = (upper.items[i+1]?).map (·.dir.flip)`，不要求合法或规范；主干 `tower_seam_alternates` 前提为 `Decomposition.ofTowerStage? … = some d`。一致。
- 2b：`realized_stage_alternates_iff_odd_nonlast` 右侧为 `(row.zip row.tail).dropLast` 每块 `(block.2 - block.1) % 2 = 1`，`row` 是原始坐标切点行，块长按底层段计；与 `Tower.lean` 中该待证项注释「每个非末块含奇数个底层段」一致。
- 3a、3b：`NestedCuts.nested`（相邻行上行切点属于下行）、`nested_trans`（`r ≤ s`）、`nestedCuts_laminar`、`upper_block_union_of_lower`（`c.2 ≤ b.1 ∨ b.2 ≤ c.1 ∨ (b.1 ≤ c.1 ∧ c.2 ≤ b.2)`）、`MultiAddress : List (Option Nat)` 及五条地址定理，与草稿句一致。
- 4：问题，见 D 项与替换 R1。另：草稿把 `threeFold_blocks_pow_le` 与 `threeFold_depth_bound` 并列为「在……该行非空前提下给出 `3 ^ (r + 1) ≤ n`」，而 `threeFold_blocks_pow_le` 的结论是 `(blocksOf row).length ≤ n / 3 ^ (r + 1)`，不带非空前提；「得到正深度层的乘方界」没有对应的成文陈述。
- 5：`sameCuts_of_localCanonical` 只要求两塔 `IsLocalCanonical = true`；`levelTower_eq_of_sameCuts` 一致。
- 6a：数值与 `reported_prices_top_checks` 一致。问题两处：一是没有直说票面负面结果在现式下不成立；二是「`badTop_no_legacy` 可排除全部旧式塔」漏了前提 `BadTop r b i`，且没有成文定理把它实例化到 `reportedBase`。见替换 R2。
- 6b：前提描述与 `localCanonical_exists_unique`、`canonicalUniqueSpec_of_det_minThree` 及四条实例定理一致（`localCanonical_nocap_unique` 限 `Type`，`localCanonical_sameLevel_unique` 要求子规则 `DeterministicRule` 与 `MinThree`）。`deterministic_without_local_existence` 一致。类别与附录猜想见 D 项与替换 R3。
- 7a：`confirmed_present_cut_descends` 的前提、`lo ≤ hi`、层号口径与方向（低行不晚于高行）一致；「确认」已区分 `Chan.Defs.Path.Confirmed` 与 `BlockRule.confirmed`。`confirmation_flag_not_inherited`（另含 `InterfaceLaws` 与 `IsLocalCanonical = true`）、`confirmed_flag_upper_before_lower` 的数值与 `reads` 定义一致；`n ≤ 8` 时 `low` 被 `lo.contains 9` 短路，草稿已限定在 `n ≥ 9`。
- 7b：`parent_has_unique_rightmost_descendant`（`∃! c ∈ blocksOf low, b.1 ≤ c.1 ∧ c.2 = b.2`）与 `rightmost_completed_blocks_disjoint` 一致。
- 8：所写正面定理与陈述一致，但只列正面候选，漏了起草报告已列并有内核见证的反面候选，见 D 项与替换 R4。
- 9a、9b：`distinct_full_legal_trees`、`free_extension_no_uniform_bound`、`fixed_singleton_unbounded` 一致。
- 10a：`local_canonical_restart_cuts_iff` 前提（`IsLocalCanonical`、`realize … (t.cuts.take k) = some (lower, st)`、`k ≤ t.cuts.length`、`DepthShiftRank r restart k`）与结论一致；`DepthShiftRank` 只比 `rank`，`DepthShiftAgreement` 无定理使用，属实。
- 10b：两条见证的数值与陈述一致。`samelevel_unshifted_restart_changes_cuts` 只给候选列表；「否证……重起与原后缀一致」要借 `Run` 的塔顶条款（起点 0 须无候选）推一步，在该手给输入上成立，不算宽。

### D 结论类别

- 第 4 项（草稿标「定理」）：判为不合格，应改「部分完成」。票面要的是「级别数不超过以 3 为底的段数对数」。PR 与主干里没有一条以 `LevelTower` 的切点行数为对象的成文陈述；`threeFold_depth_bound` 还带前件 `blocksOf row ≠ []`，`NestedCuts` 本身允许单切点行（反例先行报告第 20 行同此说），已实现塔每行至少两点只由主干 `ascend_info` 对单次上升给出，没有接到塔的各行。替换 R1，并在「留给后续」补一条（R6）。
- 第 6 项（CHECK.md 拿不准第 1 处）：6a 维持「定理，附反例」。票面要求在现行声明上核负面结果并入库见证：见证已入库，结论是现式下有一座规范塔（空塔），负面结果只在旧式下成立，另有新一般定理 `empty_canonical_iff_all_valid_empty`；交付齐。文字按 R2 改。6b 改「主干已有，附反例」。存在性的充分条件全部是主干定理（票面做法第 1 步：同题的直接引用主干），本 PR 在这一项只新增反例见证，标「定理」会被读成本票新证。附录猜想是票面给的候选，不是必交项；现式存在性不依赖它，相关语义选择已登记为开放问题，所以不判「部分完成」，但草稿须写明猜想未成文（R3）。
- 第 8 项（拿不准第 2 处）：改「定理，附反例」。票面要求「列出候选结论，逐条给证明或反例」。起草报告第 40 行列的反面候选里，切点表不保持由 `distinct_full_legal_trees` 否证，切点行数不保持由 `validDecomp_emptyTower` 与该见证中两行的 `groupedThree` 否证，都有内核依据，草稿漏写，并且只标「定理」。多级地址取值随分解变化一条没有成文命题，替换句不写。替换 R4。
- 第 10b 项（拿不准第 3 处）：维持「部分完成」。已交付的是同级别规则不平移重起的手给否证与不设上限规则的一条正样本；三族的全称分类没有交付，票面写明做不出的转 FM-22、FM-23。有部分交付，不宜标「未决」；票面要的是分类，不宜标「反例（内核见证）」。
- 其余各项类别与票面原话相符：1、3a、3b、5「主干已有」；2a、2b、7a 前半、10a「定理」；7a「定理，附反例」；7b「部分完成」（与复核评论「票面第 7 项的这一半仍是未决」一致）；9a、9b「反例（内核见证）」。

### E 阶梯读数

与 https://github.com/Newchanlun/NewChanlun/issues/2649#issuecomment-7514123061 一致：第一级尝试 8、证出 8、都在第一轮，第二、三级 0；10 条见证。该评论是本票第 4 条评论，内容是阶梯读数与证明后审计。入库计数（8 定理、3 定义；10 定理）与文件行首计数一致。

### F 写法

无新写的「课号:行号」引文或缠论原文句子；无破折号、装饰性表情符号；无过程叙述或评价。「留给后续」列了票上登记的开放问题、7b、10b；缺第 4 项未决部分（R6）。开放问题一条写成「留待……裁定」，票面原话是「不在本票裁」「收进 W4 退出报告的开放障碍清单」，按 R5 改。

### 替换清单

**R1** 位置：待证清单第 4 项（第 15 行），整行替换。

原句：

```
4. **定理。** 成核律推出级别数对数界：`Chan.Proofs.LevelTowerBasics.valid_tower_threefold_and_base_width` 在 `Chan.Defs.Level.ValidDecomp t = true` 与三段下界 `Chan.Proofs.CanonicalTower.MinThree r` 前提下，推出切点族满足相邻行三倍覆盖 `ThreeFold` 且首行每块宽度至少为 3。结合主干 `Chan.Proofs.CanonicalTower.min3_of_laws`（接口律推出三段下界）与 `Chan.Proofs.CutChainBasics.threeFold_blocks_pow_le`、`Chan.Proofs.CutChainBasics.threeFold_depth_bound`（在 `ThreeFold`、首行宽下界与该行非空前提下给出 `3 ^ (r + 1) ≤ n`，其中第 `r` 个切点行对应层号 `r + 1`），得到正深度层的乘方界。
```

替换句：

```
4. **部分完成。** 成核律推出级别数对数界：`Chan.Proofs.LevelTowerBasics.valid_tower_threefold_and_base_width` 在 `Chan.Defs.Level.ValidDecomp t = true` 与三段下界 `Chan.Proofs.CanonicalTower.MinThree r` 前提下，推出切点族满足相邻行三倍覆盖 `ThreeFold` 且首行每块宽度至少为 3。主干 `Chan.Proofs.CutChainBasics.threeFold_depth_bound` 在 `ThreeFold`、首行宽下界与第 `r` 个切点行块列表非空的前提下给出 `3 ^ (r + 1) ≤ n`（第 `r` 个切点行对应层号 `r + 1`）；主干 `Chan.Proofs.CutChainBasics.threeFold_blocks_pow_le` 在前两项前提下给出该行块数不超过 `n / 3 ^ (r + 1)`；主干 `Chan.Proofs.CanonicalTower.min3_of_laws` 在任一价格载体上由接口律推出成功评分的块至少跨三段。未决：「`ValidDecomp` 塔的切点行数 `L` 满足 `3 ^ L ≤` 底层段数」没有成文陈述；要接上 `threeFold_depth_bound`，还缺「已实现塔每个切点行的块列表非空」，主干 `Chan.Proofs.CanonicalTower.ascend_info` 只对单次上升给出局部切点至少两点，未接到 `LevelTower` 的各行。
```

**R2** 位置：待证清单第 6a 项（第 19 行），整行替换。

原句：

```
6a. **定理，附反例。** 票面负面结果与空塔等价：在手给 4 段折线 `reportedBase`（价位 `[5, 6, 0, 2, 1]`）、规则 `sameLevelRule 0 noCapRule` 与 `.firstSegment` 下，`ChanTest.LevelTowerWitnesses.reported_prices_top_checks` 见证深度 0 起点 0 无候选、起点 1 有候选 `[(4, 0)]`，空塔满足现式 `Chan.Defs.Level.IsLocalCanonical = true` 且旧式 `Chan.Proofs.CanonicalTower.History.IsLegacyAllStartsCanonical = false`（主干 `Chan.Proofs.CanonicalTower.History.badTop_no_legacy` 可排除全部旧式塔，`Chan.Proofs.CanonicalTower.emptyTower_unique` 给出零起点无候选时现式规范塔唯一且为空；主干 `Chan.Proofs.CanonicalTower.History.legacy_missing_sameLevel0_nocap` 使用另一条折线）。一般陈述 `Chan.Proofs.LevelTowerBasics.empty_canonical_iff_all_valid_empty` 证明，在锚定起点 0 的语义下，空塔满足 `Chan.Defs.Level.IsLocalCanonical = true` 当且仅当该基底上全部满足 `Chan.Defs.Level.ValidDecomp = true` 的塔皆为空塔。
```

替换句：

```
6a. **定理，附反例。** 票面负面结果在现式声明上不成立：在手给 4 段折线 `reportedBase`（价位 `[5, 6, 0, 2, 1]`）、规则 `sameLevelRule 0 noCapRule` 与 `.firstSegment` 下，`ChanTest.LevelTowerWitnesses.reported_prices_top_checks` 见证深度 0 起点 0 无候选、起点 1 有候选 `[(4, 0)]`，空塔满足现式 `Chan.Defs.Level.IsLocalCanonical = true` 且旧式 `Chan.Proofs.CanonicalTower.History.IsLegacyAllStartsCanonical = false`，即这条折线在现式下有规范塔（空塔），「没有任何规范塔」只在旧式规范性下成立。主干 `Chan.Proofs.CanonicalTower.History.badTop_no_legacy` 在前提 `Chan.Proofs.CanonicalTower.History.BadTop`（起点 0 无候选，且某个小于段数的起点有候选）下排除全部旧式规范塔，上述见证的前两项与段数 4 合起来满足该前提，但没有成文的实例化定理；主干 `Chan.Proofs.CanonicalTower.emptyTower_unique` 给出零起点无候选时存在现式规范塔，且任一现式规范塔的切点表为空；主干 `Chan.Proofs.CanonicalTower.History.legacy_missing_sameLevel0_nocap` 是另一条折线 `bS`（价位 `[1, 0, 3, 2, 3]`）上的旧式无塔定理。一般陈述 `Chan.Proofs.LevelTowerBasics.empty_canonical_iff_all_valid_empty` 证明，对任意规则、策略与底层段列，在各行锚定起点 0 的 `LevelTower` 语义下，空塔满足 `Chan.Defs.Level.IsLocalCanonical = true` 当且仅当该基底上全部满足 `Chan.Defs.Level.ValidDecomp = true` 的塔皆为空塔。
```

**R3** 位置：待证清单第 6b 项（第 21 行），两处。

R3a 原句：

```
6b. **定理，附反例。** 存在性前提：
```

R3a 替换句：

```
6b. **主干已有，附反例。** 存在性前提：
```

R3b 原句（该行末句）：

```
否证仅凭规则级确定性即可推出存在性。
```

R3b 替换句：

```
否证仅凭规则级确定性即可推出存在性。附录猜想「规则在任一切点都能吸收前导段」未写成陈述，也没有内核见证；现式存在性由上述主干充分条件给出，不依赖该猜想，与之相关的塔语义选择见「留给后续」第一项。
```

**R4** 位置：待证清单第 8 项（第 27 行），整行替换。

原句：

```
8. **定理。** 分解不变量：`Chan.Proofs.LevelTowerBasics.stage_segment_eq_direct_coarsen` 在 `.firstSegment` 下，对任意已实现塔（不要求 `ValidDecomp` 或 `IsLocalCanonical`）的任一已实现阶段中第 `i` 个段，若其左右原始坐标为 `l` 与 `h`，则该段等于在底层 `base.items` 上直接按 `.firstSegment` 粗化 `[l, h)` 的结果。结合前述 `realized_stage_seam`、`realized_stage_alternates_iff_odd_nonlast`、`valid_tower_threefold_and_base_width`（带 `ValidDecomp` 与 `MinThree`）及主干 `Chan.Proofs.RealEndpoints.tower_allStages_base_endpoints`（全阶段底层端价对齐）、`Chan.Proofs.RealEndpoints.tower_allStages_trueJoined`（带 `TrueJoined base.items` 前提下全阶段共端）与 `nestedCuts_laminar`，刻画已实现塔与合法分解的不变量。
```

替换句：

```
8. **定理，附反例。** 分解不变量候选逐条：（一）对全部已实现塔成立：`Chan.Proofs.LevelTowerBasics.stage_segment_eq_direct_coarsen` 在 `.firstSegment` 下，对任意已实现塔（不要求 `ValidDecomp` 或 `IsLocalCanonical`）的任一已实现阶段中第 `i` 个段，若其左右原始坐标为 `l` 与 `h`，则该段等于在底层 `base.items` 上直接按 `.firstSegment` 粗化 `[l, h)` 的结果；第 2a 项 `realized_stage_seam` 的衔接交替；第 3a 项 `Chan.Proofs.CutChainBasics.nestedCuts_laminar` 的层状性；主干 `Chan.Proofs.RealEndpoints.tower_allStages_base_endpoints` 的全阶段底层端价对齐；在 `TrueJoined base.items` 前提下，主干 `Chan.Proofs.RealEndpoints.tower_allStages_trueJoined` 的全阶段共端。（二）对全部合法分解在 `MinThree` 下成立：第 4 项 `valid_tower_threefold_and_base_width` 的三倍覆盖与首行宽下界。（三）不跨合法分解保持：切点表，由第 9a 项 `ChanTest.LevelTowerWitnesses.distinct_full_legal_trees` 的两座满覆盖合法塔否证；切点行数，由主干 `Chan.Proofs.CanonicalTower.validDecomp_emptyTower` 在同一规则 `freeExtension` 与基底 `alternating12` 上给出的零行合法塔，与该见证中两行的 `groupedThree` 否证。
```

**R5** 位置：「留给后续」第一条（第 47 行）。

原句：

```
是否需要允许跳过前导段的塔语义，留待 W4 退出报告开放障碍清单裁定（可对照主干 `formal_math/Chan/Proofs/SameLevelSearchLead.lean`）。
```

替换句：

```
是否需要允许跳过前导段的塔语义，不在本票裁，收进 W4 退出报告的开放障碍清单（可对照主干 `formal_math/Chan/Proofs/SameLevelSearchLead.lean`）。
```

**R6** 位置：「留给后续」第一条（第 47 行）之后、「第 7b 项未决部分」一条之前，插入一行。

原句：（无，插入）

替换句：

```
- 第 4 项未决部分：「`ValidDecomp` 塔的切点行数 `L` 满足 `3 ^ L ≤` 底层段数」的成文陈述，等补「已实现塔每个切点行的块列表非空」，再与 `valid_tower_threefold_and_base_width`、`threeFold_depth_bound` 接成一条。
```

## draft-2650.md（FM-31）

### A 完整性

票面 3 项拆为 1、2、3a、3b、3c；第 3 项按合并 K 线历史、原始 K 线历史按来源末端、原始 K 线历史按输出序号三种读法分开，覆盖票面所列位置、种类、极值三类输出。无漏项、多项或编号错位。

### C 描述不宽于陈述（逐项）

- 1：`fm31_classifyTriple_eq_some_iff_shape`、`fm31_classifyTriple_adjacent_unique_shape`（前提只有 `¬ hasInclusion a b`、`¬ hasInclusion b c`）、`tripleShape` 定义与草稿句一致；两条见证数值与陈述一致。
- 2：`fm31_localFractal_extreme_in_range`、`fm31_localFractal_extreme_eq_endpoint`、`fm31_loose_fractal_extreme_examples` 一致。
- 3a：五条 `DelayedCausal _ 1`；`DelayedCausal f k` 定义为 `∀ h i, i + k < h.length → f (h.take (i+k+1)) i = f h i`，草稿「对含合并下标 `i + 1` 的任意合并 K 线列表，截至 `i + 1` 的前缀与全列读数相同」一致；两条延迟 0 反例在中心下标 1、`topHistory` 上覆盖五项；前缀与输出不变的说法一致。
- 3b：四条按中心来源末端（不去末项）、一条按右根来源末端（去末项）与 `scan_append_prefix`，对任意 `InitIncludePolicy`；两条延迟 0 反例只对向上、向下两种策略，草稿已写明。问题一处：「去末项……须在扫描之前执行」宽于 `fm31_raw_settled_dropLast_before_scan_example`，后者只陈述两种次序在该输入上得 2 个与 1 个分型，没有陈述后一种次序破坏什么性质。替换 R1。
- 3c：`fm31_raw_output_unbounded` 带 `[Nontrivial P]`，对任意策略与任意 `k` 给 `¬ DelayedCausal (fm31RawOutputAt p) k`；两条见证数值（跨度 `(2, 2)` 与 `(2, 3)`，右根低价与包络下端 1 变 0，种类顶、极值 2 不变）与陈述一致。

### D 结论类别

- 第 3c 项（拿不准第 4 处）：维持「定理，附反例」。交付物是一条全称否定定理加两条手给输入上的内核见证，见证各自否证所列延迟（`rewriteFamily 2` 上延迟 2 读数不等），类别同时写出两部分，没有说宽；只标「定理」会把手给判例并进一般陈述里不显示。
- 其余：1、2「定理」；3a、3b「定理，附反例」，与票面「最小延迟与再少一步不行的见证」相符。

### E 阶梯读数

与 https://github.com/Newchanlun/NewChanlun/issues/2650#issuecomment-7513976030 一致（本票第 4 条评论）：尝试 18、证出 18、都在第一轮，第二、三级 0；12 条见证。入库计数（18 定理、14 个定义与缩写；12 定理）与文件行首计数一致。

### F 写法

无新写引文或原文句子；无破折号、装饰性表情符号；无过程叙述或评价。票上没有登记开放问题，三项无未决部分，「留给后续」写法成立。

### 替换清单

**R1** 位置：待证清单第 3b 项（第 11 行）末句。

原句：

```
`ChanTest.FractalBasicsWitnesses.fm31_raw_settled_prefix_dropLast_example` 与 `ChanTest.FractalBasicsWitnesses.fm31_raw_settled_dropLast_before_scan_example` 在手给原始历史上见证去末项不可省且须在扫描之前执行。
```

替换句：

```
在向上、向下两种初始包含策略下，`ChanTest.FractalBasicsWitnesses.fm31_raw_settled_prefix_dropLast_example` 在手给原始历史 `rewriteFamily 1` 延到 `rewriteFamily 2` 上见证不去末项时直接归并扫描的结果不保持前缀，去末项后再扫描则保持；`ChanTest.FractalBasicsWitnesses.fm31_raw_settled_dropLast_before_scan_example` 在手给原始历史 `settledPlacementInput` 上见证先去末项再扫描得到 2 个局部分型，先扫描再去掉扫描结果末项只剩 1 个。
```

## draft-2651.md（FM-40c）

### A 完整性

票面 6 项拆为 1、2、3、4、5、6a、6b（第 6 项两件），无漏项、多项或编号错位。

### C 描述不宽于陈述（逐项）

- 1：问题一处，计数错。恒等势 18 格中，`price_shift_nonrest` 4 格、`price_posAffine_nonrest` 4 格、`price_mirror` 6 格，共 14 格定理，从静止起算的平移与正仿射 4 格反例；草稿写「10 格定理、4 格反例」，三段相加 10 + 18 = 28 与总数 32 也对不上（14 + 18 = 32，4 + 18 = 22 才对）。替换 R2。另：`scheduledSpeedPotential atTime` 按任意外给时刻表参数化，三条定理对全部 `atTime` 成立，「这 18 个配方」宜注明这一类是参数族，替换 R1。其余：`e ≠ .fromRest` 前提、外给固定时刻表、镜像对称取窗（定理对任意窗，反例在指定窗 `pair`、`second`、`point` 上）、单点算例数值与陈述一致。
- 2：`forceWeaker_strict_implies_nonStrict` 与两条见证（`[0, 3, 4, 6]`、`[0, 2, 4, 6]`）一致。
- 3：`hinge_strictMono`、`nonaffine_flips_strict_passes`（读数 `2`、`3/2` 变 `2`、`3`）、`hinge_increasing`、`observed_entry_can_flip_online`（读数 `10`、`4` 变 `10`、`11`，盘整比较窗对相等）一致；`witnessRule`、`w13aH`、`w13aAFrame` 来自主干回归文件，草稿称手给，属实。
- 4：六条定理的前提（`StrictMono f` 或 `OrderEmb`）与对象一致；主干四条 `mapEmb` 定理存在且为序嵌入不变式。
- 5：`eighteen_recipes_separate_on_defined_readings` 的 18 个配方（`pricePotential`、`unitSpeedPotential`、`clippedPotential` 各配 2 读法 3 起算）、三组 `signature` 输入与 153 对一致。
- 6a：`dip_readings_all`（`⟨1 + e, 6 + 2 * e⟩` 与 `⟨2, 2⟩`）、`dip_positiveVariation_gap`、`dip_jump_in_every_neighborhood` 与两条数值见证一致；窗为手给，已写明。
- 6b：两条线性定理前提（非负权重、`WindowPriceMix` 的同段数同方向同来源跨度、`LegPriceMix`、相邻前驱、`CommonSpeedBranch` 的取值范围）与陈述一致；三条见证数值一致，反例限定在所列输入，未主张必要性。

### D 结论类别

- 第 1 项（拿不准第 5 处前半）：维持「定理，附反例」。票面交付是「逐配方的判定表，表里每一格是定理或内核见证」；`CausalPotential` 是开放结构，主干除审计文件里一个与恒等势同式的 `idPotential` 外没有具名势实例，不存在可枚举的「全类型」；54 格每格都有定理或内核见证，草稿已写明范围与时刻表前提。
- 第 5 项（拿不准第 5 处后半）：维持「部分完成」，不拆出单独「未决」项。票面第 5 项是一项，18 配方两两不等价已交付，跨代理比较未定陈述，草稿项内与「留给后续」都写了缺什么。
- 其余：2、6b「定理，附反例」；3「反例（内核见证）」；4「部分完成」（与反例先行评论「换价后重新分解的形态不变仍是形状未定」一致）；6a「定理」。

### E 阶梯读数

与 https://github.com/Newchanlun/NewChanlun/issues/2651#issuecomment-7513601846 一致（本票第 3 条评论）：尝试 18、证出 18、其中 7 条第二轮，第二、三级 0；见证 36 + 2 = 38 条。入库计数（18 定理、9 定义；36 定理；2 定理）与文件行首计数一致。

### F 写法

无新写引文或原文句子；无破折号、装饰性表情符号；无过程叙述或评价。「留给后续」列了第 4、5 项未决部分；票上没有另登记开放问题。

### 替换清单

**R1** 位置：待证清单第 1 项首段（第 5 行）括号内。

原句：

```
这 18 个配方是三类势的实例清单，不枚举整个 `ForceRecipe` 类型
```

替换句：

```
这 18 个配方是三类势的实例清单（结构速度势一类按任意外给时刻表 `atTime` 参数化），不枚举整个 `ForceRecipe` 类型
```

**R2** 位置：待证清单第 1 项第一个子弹（第 6 行）开头。

原句（行首三个空格）：

```
   - 恒等势（10 格定理、4 格反例）：
```

替换句：

```
   - 恒等势（14 格定理、4 格反例）：
```

## D 项：CHECK.md「拿不准」六处判定汇总

| 处 | 草稿类别 | 判定 | 理由摘要 |
|---|---|---|---|
| #2649 第 6 项 | 6a、6b 均「定理，附反例」 | 6a 维持；6b 改「主干已有，附反例」；整体不判「部分完成」 | 6a 交付齐，文字须说明现式下负面结果不成立（R2）；6b 定理部分全为主干，附录猜想非必交、须写明未成文（R3） |
| #2649 第 8 项 | 定理 | 改「定理，附反例」 | 票面要求候选逐条给证明或反例，反面候选有内核依据而草稿漏写（R4） |
| #2649 第 10b 项 | 部分完成 | 维持 | 有部分交付，全称分类按票面转 FM-22、FM-23 |
| #2650 第 3c 项 | 定理，附反例 | 维持 | 一般否定定理加手给见证，两部分都写出 |
| #2651 第 1 项 | 定理，附反例 | 维持（改计数） | 判定表 54 格齐，范围已写明 |
| #2651 第 5 项 | 部分完成 | 维持，不拆 | 一项之内已写缺什么 |

另判一处不在「拿不准」清单内的：#2649 第 4 项由「定理」改「部分完成」（R1、R6）。

## 观察（清单之外）

1. #2649 第 7a 项：`confirmation_flag_not_inherited` 两层首块的块尾在原始坐标上分别是 3 与 9，不是同一切点；见证成立靠 `confirmationOmitted` 在深度 0 恒报假。草稿没有说成同一切点，不算错；同切点的上层先于下层由 `confirmed_flag_upper_before_lower` 给出。
2. CHECK.md 拿不准第 6 处是占位符说明，不是类别问题；占位符按任务约定不计。
3. PR #2655 第二轮核验评论已给出 `PASS+NOTES`（头 `8eb020aa…`），草稿占位符 `{{REVIEW_2655}}` 合入后由主控填写。

## 未能核实

- 阶梯读数中各级尝试数、证出数与轮次只能与票上评论比对，评论本身为工位自报，无法从产物独立复核。
- 未编译 Lean；所有数值取自陈述中的字面量（证明为 `decide +kernel` 或成文定理），未独立求值。

## 替换句的自检

替换句中新引入的全限定名 `Chan.Proofs.CanonicalTower.ascend_info`、`Chan.Proofs.CanonicalTower.History.BadTop` 及沿用的名字经 `names.py` 对本报告重跑（`names-report.out`，24 个全限定名），全部找到。替换句无破折号、无表情符号、无课号行号引文；R1（#2649）的「未决」、R3b 的猜想状态、R4 的反面候选均只陈述 Lean 陈述或其缺失。
