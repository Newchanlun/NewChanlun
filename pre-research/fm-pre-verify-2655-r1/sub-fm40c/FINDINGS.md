# #2651 文档串审读（PR 头 4c6eaaad，三文件）

审读对象：
- head/ForceSpecBasics.lean（18 条公开定理，9 个公开定义）
- head/ForceSpecWitnesses.lean（36 条公开定理，15 个公开定义）
- head/ForceSpecOnlineWitness.lean（2 条公开定理，5 个公开定义）

结论：**阻断项 0 条。** 观察 9 条，均不阻断。

## 1. 阻断项清单

无。每句文档串都逐句对过签名、定义体和判例数据，没有找到可以指实的不符。下面写明几处重点项的判定依据。

### 重点裁定：impulseIn_needs_common_branch、impulsePre_needs_initial_branch

判定：**现有文档串已经把两条限定为具体输入上的反例，不阻断。**

依据：
- ForceSpecWitnesses.lean:300 开头是「在手给的窗上」，后一句「向上比较时，组合窗的窗内正变差不等于两输入窗的窗内正变差之和」里的「组合窗」「两输入窗」只能回指前一句的手给窗，即 `taggedWin 0 3 7`、`taggedWin 0 2 3`、`taggedWin 0 1 4`。文档串没有写「同支是必要条件」，也没有用「任何」「总是」一类词。数据核对：速度分别是 [3,4]、[2,1]、[1,3]，窗内增量 [-1] 与 [2] 不同支，正变差 0、2、1，1 ≠ 0 + 2。与陈述 `[0,2,1]` 相符。
- ForceSpecWitnesses.lean:312 开头是「在手给的窗和相邻前驱上」。「端价按权重 1、1 组合」同时对应陈述里的 `WindowPriceMix 1 1` 与 `LegPriceMix 1 1`。「窗内速度增量同支，但计入前驱到窗首的增量后不同支」核对结果：窗内 [2] 与 [3] 同支；带前驱 [-1,2] 与 [2,3] 在第一对处不同支（前驱速度 2 和 0）。正变差 2、5、6，6 ≠ 2 + 5。与陈述 `[2,5,6]` 相符。
- 两个名字（needs_*）比陈述宽。按上面的说明名字不改；文档串本身没有跟着名字把结论说大，所以不构成阻断。可选补句见观察 O1。

### 其他名字带一般性的判例

- `eighteen_recipes_separate_on_defined_readings`（:214）：文档串限定在「列出的 18 个配方」和「`signature` 的固定试读」上，与 `finiteSeparated`（同位双方都是 some 且值不同）一致。实算 `recipes.length = 18`。
- `nonaffine_flips_strict_passes`（:177）：文档串写的是「手给的 `hinge`」「手给的价格列和窗」。数值 1、2、2、3/2、2、3 和真变假，都与陈述及实算相符。
- `scheduled_speed_matches_three_structural_origins`（:138）：文档串写的是「手给的价格历史、时刻表、窗段与前驱段」。手算：势值列 [-1,-1,3]，前驱势值 2；端点差 4、1、3，正变差 4、4、4。与陈述 `[4,1,3,4,4,4]` 相符。
- `nonStrict_not_strict`（:166）：「这一例反驳从非严格档为真推出严格档为真」。用一个反例否定一个全称蕴含，逻辑上成立，没有说大。
- `observed_entry_can_flip_online`（Online :52）：开头是「在手给规则、价格列、帧与力度配置上」，名字里的 can 是存在读法，相符。

### 指定项核对

- scheduledSpeedPotential（Basics :21）边界实算：时刻表给 none 得 0；i = j 得 0；i > j 得 0；j 超过已到达长度（`some (0,3)`，past 长 2）得 0；j 恰为当前样本（`some (0,2)`，past=[1,2]，x=7）得 3 = (7-1)/2；第一个样本 past=[] 时，`some (0,1)` 和 `some (0,0)` 都得 0。这些都与「若所得 i<j、j 不晚于当前样本……否则取零」一致。「两个端价均可读取」在前两条成立时总是成立，属于冗余但不错的话（见 O5）。
- unitSpeedPotential（Basics :34）：首个样本 `sample [] 5 = 0`；`sample [1,4] 9 = 5`；`sample [3] 1 = -2`；`sample [0,0,10] 4 = -6`。与「首个样本取零，此后取一格价差」一致。
- price_shift_nonrest、price_posAffine_nonrest：文档串写的「在窗内起算或以前驱起算时」正好就是签名里的 `he : e ≠ .fromRest`，前提没有漏。
- scheduledSpeed_shift、_posAffine、_mirror：文档串写了「固定时刻表」或「对同一固定时刻表」，与签名里外给的 `atTime` 相符。三种起算、两种读法与 `∀ k e` 相符。
- 六条 *_strictMono、*_mapEmb：文档串都写成固定闭跨度、固定中枢列或固定窗下读数的不变性，没有说成背驰判定整体不变；`trendSide`、`matchesWindow` 的附加描述与 `Divergence.lean:101`、`:193` 的定义体逐项相符。
- dip_* 三条：1 + e、6 + 2 * e、2 与 2、超过 4（4 < 4 + 2e）、超过半单位（1/2 < 1 - e，构造里取 e ≤ 1/4）都与签名对上。实算 e=1 得 ⟨2,8⟩，e=1/2 得 ⟨3/2,7⟩，mergedDipWindow 得 ⟨2,2⟩，dipWindow 3 的速度列是 [5,-3,4]。
- 两条 *_linear_on_common_branch：文档串写到了非负权重（ha、hb）、WindowPriceMix（段数相同、对应段结构方向与来源跨度相同、端价线性）和 LegPriceMix（Pre 版对前驱）。同支作用在哪两串上也写准了：In 版写「对应窗内速度增量」，即 `speedIncrements (w.first 速度) (speeds w).tail`，从第二段起；Pre 版写「同支检查包括前驱到窗首的增量」，即 `speedIncrements (p 速度) (speeds w)`，从第一段起。与签名一致。
- Online 文件：hinge（10 以下不变，10 以上斜率 1+7=8）；warped 实算为 [0,10,6,9,7,18]；warpedFrame 的 `stage := w13aAStage`、`chronological := w13aAFrame.chronological`、`opened := some 4`，原帧 opened 实算也是 some 4，所以「仍从下标 4 开始」相符，「手给规则 witnessRule」也写明了；spec 实算窗为 [0,1] 与 [4,5]，`anchor.isNone = true`，势、读法、起算与定义体相符；both 实算 `both 0 w13aH`、`both 0 warped` 有帧，`both 1 warped`、`both 0 [0,10,6,9,7]` 无帧，与「仅在深度为 0 且价格列等于 w13aH 或 warped 时……」一致。observed_entry_can_flip_online 的 1、8、10、4、10、11 与陈述一致；「深度与起点下标均为 0」对应 `ConsolDivEntry … 0 0`（depth、since）和 `consolWindowPair f 0`（since），帧本身也是 depth 0。

## 2. 观察清单（不阻断）

- O1（impulseIn_needs_common_branch :300、impulsePre_needs_initial_branch :312，可选）：因为名字比陈述宽，可以在两条文档串末尾各补一句，把边界说透：「此例只说明所列输入上不满足同支条件时等式不成立，不主张同支条件是线性成立的必要条件。」Pre 版把「同支条件」换成「带前驱同支条件」。现文不补也不阻断。
- O2：三个文件都没有模块文档（`/-! … -/`），也没有节标题；同仓其他见证文件（例如 Closeout2322Regressions）有模块文档。这次可审的只有声明文档串。
- O3：以下公开声明没有文档串，按标准不审，仅列出：Basics 的 `pricedLeg`；Witnesses 的 `win`、`point`、`pair`、`second`、`twoLegs`、`priceSpec`、`hinge`、`hinge_strictMono`、`recipes`、`signature`、`finiteSeparated`、`splitWin`、`zHi`、`taggedWin`。其中 `taggedWin` 把首段结构方向标成 down，而端价是上行的，这一点只有读 `taggedLeg` 的文档串才看得出来。
- O4（scheduledSpeed_shift :280）：主语写成「结构速度势不受整体平移影响」，定理陈述的却是配方读数的 `ReadingShiftInvariant`。势本身对平移确实不变（私有引理取 a=1），后半句「三种起算和两种读法均成立」也把对象拉回到读数上，所以不算不符。若要更贴近签名，可以改成「对同一固定时刻表，结构速度势的力度读数不受整体平移影响，三种起算和两种读法均成立。」
- O5（scheduledSpeedPotential :21）：「两个端价均可读取」在 i<j≤past.length 时总是成立，定义里的 `| _, _ => 0` 分支到不了。这句话冗余但没有错。
- O6（nonrest_affine_premises :126）：陈述还含有 `interiorOnly ≠ fromRest`、`withPredecessor ≠ fromRest`、`0 < 2` 三个前提合取项，换价列 [5,11] 是 [2,5] 经 2x+1 得到的；文档串没有提这些，也没有说两种读数分别在 pair 和 second 两个窗上。属于漏写，不是写错。
- O7（nonaffine_flips_strict_passes :177）：陈述里的两条 `bounds?` 合取项（(4, 11/2) 和 (5, 8)）文档串没有提。
- O8（observed_entry_can_flip_online :52）：陈述里的 `warped = [0,10,6,9,7,18]` 合取项文档串没有提。
- O9（price_*_not_shift / not_posAffine 系列）：文档串写的是「用手给的闭窗与价格列反驳」，其实所用比较方向（.up）、前后窗选择（.earlier）、平移量 1 或仿射 (1,1) 也是手给的。这些定理是对全称的否定，结论本来就是一般的，所以不阻断。

## 3. 已核无误的声明

模块文档：三个文件都没有，已确认。节标题：三个文件都没有，已确认。

ForceSpecBasics（带文档串的全部核过）：
pricePotential, scheduledSpeedPotential, unitSpeedPotential, clippedPotential, mapWindowPrices, CommonSpeedBranch, dipWindow, mergedDipWindow,
price_shift_nonrest, price_posAffine_nonrest, price_mirror, scheduledSpeed_shift, scheduledSpeed_posAffine, scheduledSpeed_mirror, forceWeaker_strict_implies_nonStrict, makesNewExtreme_strictMono, progresses_strictMono, bounds_strictMono, touches_mapEmb, trendSide_mapEmb, matchesWindow_mapEmb, dip_readings_all, dip_positiveVariation_gap, dip_jump_in_every_neighborhood, impulseIn_posVar_linear_on_common_branch, impulsePre_posVar_linear_on_common_branch
（pricedLeg 无文档串，见 O3）

ForceSpecWitnesses：
price_rest_singleton_shift_values, price_endpointDiff_fromRest_not_shift, price_endpointDiff_fromRest_not_posAffine, price_posVar_fromRest_not_shift, price_posVar_fromRest_not_posAffine,
clip_endpointDiff_interiorOnly_not_shift, clip_endpointDiff_interiorOnly_not_posAffine, clip_endpointDiff_interiorOnly_not_mirror,
clip_endpointDiff_withPredecessor_not_shift, clip_endpointDiff_withPredecessor_not_posAffine, clip_endpointDiff_withPredecessor_not_mirror,
clip_endpointDiff_fromRest_not_shift, clip_endpointDiff_fromRest_not_posAffine, clip_endpointDiff_fromRest_not_mirror,
clip_posVar_interiorOnly_not_shift, clip_posVar_interiorOnly_not_posAffine, clip_posVar_interiorOnly_not_mirror,
clip_posVar_withPredecessor_not_shift, clip_posVar_withPredecessor_not_posAffine, clip_posVar_withPredecessor_not_mirror,
clip_posVar_fromRest_not_shift, clip_posVar_fromRest_not_posAffine, clip_posVar_fromRest_not_mirror,
nonrest_affine_premises, scheduled_speed_matches_three_structural_origins, strict_premise_and_nonStrict, nonStrict_not_strict, nonaffine_flips_strict_passes, eighteen_recipes_separate_on_defined_readings, dip_terminal_can_equal, dip_neighborhood_premise, common_branch_premises_and_readings, shape_center_and_anchor_observed, impulseIn_needs_common_branch, impulsePre_needs_initial_branch,
zLo, taggedLeg
（hinge_strictMono 与 13 个定义无文档串，见 O3；36 条定理全部覆盖）

ForceSpecOnlineWitness：
hinge, hinge_increasing, warped, warpedFrame, spec, both, observed_entry_can_flip_online

另外三个文件里都没有「课号:行号」形式的博文引用，所以没有行号需要核对。

## 4. 实算命令与关键输出

命令（两次，各自只跑一个草稿文件）：
```
orb -m ubuntu bash -c 'cd /var/tmp/fm-pre-verify-2655-r1/repo && source scripts/fm_env.sh >/dev/null && cd formal_math && lake env lean /Volumes/AgentStorage/fm/tmp/fm-pre-verify-2655-r1/sub-fm40c/Check1.lean'
orb -m ubuntu bash -c '… lake env lean /Volumes/AgentStorage/fm/tmp/fm-pre-verify-2655-r1/sub-fm40c/Check2.lean'
```
Check1 的报错只来自我自己的草稿写法（`decide` 归约不了有理数 1/2，`CommonSpeedBranch` 没有 Decidable 实例），Check2 改正后重跑，退出码 0。

关键输出：
- scheduledSpeedPotential：none→0；(2,2)→0；(3,1)→0；(0,3) 配 past 长 2→0；(0,2) 配 [1,2] 与 7→3；(1,2)→5；(0,1) 配 [1,4]→3；past=[] 配 (0,1)→0，配 (0,0)→0。
- unitSpeedPotential：[]→0；[1,4],9→5；[3],1→-2；[0,0,10],4→-6。
- clippedPotential [100] (-3) = 0；pricePotential [100] (-3) = -3。
- impulseFromRest .up：dipWindow 1 = ⟨2,8⟩；dipWindow 1/2 = ⟨3/2,7⟩；mergedDipWindow = ⟨2,2⟩；speeds dipWindow 3 = [5,-3,4]。
- dipWindow 2 的三段：(0,1,0→5,up)、(1,2,5→3,down)、(2,3,3→6,up)；mergedDipWindow：(0,3,0→6)，rest 长 0。
- CommonSpeedBranch [0,1] [-1,2,-5] 成立（零允许、不等长）；¬CommonSpeedBranch [1] [-1]；CommonSpeedBranch [] [-1] 成立。
- zLo 核 (0,2)，zHi 核 (4,6)；zLo 段源 0..1、1..、..3。
- recipes.length = 18；signature 列表已打印，共 18 行。
- Witnesses hinge 1,2,4,5 = 1,2,5,7。
- priceSpec 在 [0,2,4,6] 上读数为 some 2、some 2；在 [0,3,4,6] 上为 some 3、some 2。
- taggedLeg .down 1 2 0 2：dir=down，区间 [0,2]，入 0 出 2，向上速度 2。
- needs 判例的速度：[[2,1],[1,3],[3,4]]；[[1,3],[2,5],[3,8]]；前驱速度 [2,0]。
- Online hinge 9,10,11,0 = 9,10,18,0；warped = [0,10,6,9,7,18]；spec 窗 (0,1,4,5)，无锚；opened 两帧都是 some 4；both：(0,w13aH) 有，(0,warped) 有，(1,warped) 无，(0,[0,10,6,9,7]) 无。
