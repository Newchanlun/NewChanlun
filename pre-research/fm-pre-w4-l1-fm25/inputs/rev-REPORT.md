# FM-25（#2708）修订与追加陈述的复核与合稿报告

复核与合稿工位：非作者独立复核（Mac Apple Silicon，Gemini 家族，与修订作者 Claude 异家族独立进程）。日期：2026-12-09。仓库：`Newchanlun/NewChanlun`，票面：`https://github.com/Newchanlun/NewChanlun/issues/2708`。

## 一、输入摘要、环境与磁盘读数

| 对象 | 来源 | SHA-256 | 核对结果 |
| :--- | :--- | :--- | :--- |
| 任务书 | `f9e9d702cd56:pack/w4-stmts/briefs/REV-FM-25.md` | `37ff39fdf9088743ec376af7bbb72e2e49ae0945f6b78f36c42d55d02ce3b804` | 一致 |
| 修订陈述（36 条） | `2730543d2810:pack/w4-stmts/draft/Fm25Stmts.revised.lean` | `3ba678146afd720dd3d55554fd0f6da6a07ea901f0b25c330a43fc775f34a937` | 一致 |
| 修订见证（18 条） | `2730543d2810:pack/w4-stmts/draft/Fm25Witnesses.revised.lean` | `8ac31d04457cd3aaf3a75ca5edd040d0ffb80d55ab8ba5faedbe8df9534872ef` | 一致 |
| 起草陈述（33 条） | `640664c5af67:pack/w4-stmts/draft/Fm25Stmts.lean` | `68e8ea8cb7d64a3663727a159097da3ca9da312228ca4ea5579f744ff7e3ef75` | 已对照 |
| 起草见证（16 条） | `640664c5af67:pack/w4-stmts/draft/Fm25Witnesses.lean` | `c3624b9f67bcfe9072529a49a346c9873b137b1280a3ea459d41ab9b29a8816d` | 已对照 |
| 反例先行报告 | `2730543d2810:pack/w4-stmts/cex-local/fm25/REPORT.md` | 已通读全文 | 待核对象 |
| 起草报告 | `92faea256231:pre-research/fm-pre-w4-draft-fm25/REPORT.md` | 已通读全文 | 参考背景 |

- 主干基线提交：`8852fec33e6a2750b45f803e6a93bb354efb75fe`。
- 共享主检出 `/Users/silencehan/Projects/NewChanlun` 全程零写操作、零 `git fetch`、零建工作树。
- 独立工作区建于 OrbStack Linux（`ubuntu`，arm64）`/var/tmp/fm-pre-w4-rev-fm25/`，采用无 blob 稀疏克隆（仅 `formal_math`、`scripts`），只读 bind 挂载金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 至 `formal_math/.lake/packages`（`ro,bind`）。工具链为已安装的 Lean 4.36.0（`~/.elan/toolchains/leanprover--lean4---v4.36.0/bin`），仅增量构建所需 5 个目标模块（2027 jobs，15 秒，日志见 `logs/build_deps.log`），未写金源、未重编 Mathlib。收尾已卸载只读挂载点、确认无残留挂载并清理工作区。
- 磁盘读数（`df -h`）：
  - 作业初期：Mac 主机 `/`（`/dev/disk3s1s1`，926Gi 总量，15Gi 已用，50Gi 可用，24%）；`/Volumes/AgentStorage`（`/dev/disk7s1`，931Gi 总量，911Gi 已用，20Gi 可用，98%）；OrbStack 卷（112Gi 总量，65Gi 已用，47Gi 可用，58%）。
  - 清理收尾后：Mac 主机 `/`（926Gi 总量，15Gi 已用，57Gi 可用，22%）；`/Volumes/AgentStorage`（931Gi 总量，911Gi 已用，20Gi 可用，98%）。

## 二、第一件：非作者独立核验逐条表

本轮复核对象为修订件相对起草稿的全部 7 项修订与追加（追加陈述 3 条附 2 个辅助定义；替换见证 1 条；新增见证 2 条；收窄文档串见证 1 条）。结论栏：冻表示可冻结，改表示须改，删表示须删。

| 序号 | 声明名 | 类别 | 对应票面项 | 类型与公理检查 | 独立穷举与实算核验 | 意思、前提与账本良构性 | 结论 |
| ---: | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| 1 | `structuralCompletenessR1_false`（附 `StructuralCompletenessR1`） | 追加陈述 | 7 | 过类型检查；6 项平凡战术探针全失败 | 严交替段数 3 至 6 共 16,096 完成块中 2,590 假；段数 7 共 13,724 完成块中 3,570 假；最小例 `[0, 1, 0, 2, 1]` 切点 4 与盘整见证 `[10, 15, 11, 16, 13]` 切点 4 实算皆假 | 读法最贴近票面（同账本有分类完成块、去掉分解首切点、任取观察起点、存在力度、含四类主谓词）；无更贴近且成立的读法漏网 | 冻 |
| 2 | `structuralCompletenessR2_false`（附 `StructuralCompletenessR2`） | 追加陈述 | 7 | 过类型检查；6 项平凡战术探针全失败 | 严交替段数 3 至 6 共 16,096 完成块中 10 假；最小例 `[0, 1, 0, 3, 2]` 穷举全部 820 个合法分解（含任意 `origin`、深度、任意 `closingDir?`）切点 4 全无信号；内核 `gap2_min_verified` 核实 | 放宽至同段表任取合法分解只看 `b.stop`，仍为假；反例真实且可形式化证出 | 冻 |
| 3 | `strongest_thirdPoint_on_extended_view` | 追加陈述 | 5b | 过类型检查；6 项平凡战术探针全失败 | 诚实折线 40,000 次定向采样命中 20,696 例（买 10,400、卖 10,296）0 反例；乱填合法 `Seg` 30,000 次命中 22,661 例 0 反例；单删 `hrt`/`hcr`/`hstart`/`hstop` 各立出反例 | 准确表达票面第 5 项二三合一（101:28）在旧枢延伸视角上重合的正面一般形；逐行逻辑核验成立，前提可满足且紧 | 冻 |
| 4 | `nondiv_trend_end_reading_sensitive`（附 `nonDivTrendStage0`） | 替换见证 | 7 | 内核过，无 `sorryAx`（标准三公理） | Python 模型与内核完全一致：真实力度加起点 8 十谓词全假；常真力度下 `isFirstSell = true`；换起点 0 后 `isOscillationSell = true` | 账本全字段经内核认证；名字与文档串准确反映「固定起点与真实力度」的读法敏感性，纠正原名不副实问题 | 冻 |
| 5 | `consolidation_end_signal_in_alt_ledger`（附 `consolAlt*`） | 新增见证 | 7 | 内核过，无 `sorryAx`（标准三公理） | 同段表、同规则、同深度 1、同切点 `[0, 4]` 另取中枢 `[1, 4)` 核 `[13, 15]`，仍分类为盘整且切点 4 报 `isOscillationBuy = true` | `Finished`（含 `accounted`）与 `StageLedger` 全部证明字段经内核验证；准确揭示盘整反例的固定账本依赖 | 冻 |
| 6 | `same_rule_two_decomps_opposite_thirdSell` | 文档串修订 | 10a | 签名与证明未动；内核过，无 `sorryAx` | 核实两分解均为 `openStage` 切点 `[0]` 无完成块，`noCapRule` 不参与 `legal`；内核 `opp_third_sell_accounting_check` 核实 `CanSeedCenter 0 = true` 且 `[oppZ2]` 漏记段 0 至 2 | 新文档串如实收窄并披露两项局限，指向加强版，名副其实 | 冻 |
| 7 | `same_rule_two_decomps_opposite_thirdSell_full`（附 `oppThirdSellZ0`、`oppThirdSellD2Full`） | 新增见证 | 10a | 内核过，无 `sorryAx`（标准三公理） | 内核 `opp_third_sell_accounting_check` 核实 `oppSteps` 上全部 5 个可成核起点 `0..4` 均被 `[oppZ0, oppZ2]` 覆盖，切点 7 三卖一真一假、`phaseAt` 分别为离开与震荡 | 账本良构且不漏记成核三段；文档串如实注明无完成块、块规则不参与合法性（一处括号措辞小瑕疵记入观察，不阻断） | 冻 |

## 三、第 7 项读法空间穷举、候选替代读法与判断

### 1. 独立忠实模型与校准

独立脚本 `scripts/verify_fm25.py` 与 `scripts/verify_extra_readings.py` 逐行对照主干 `8852fec33e` 的 `Center.lean`、`TrendType.lean`、`Rule.lean`、`CarryNine.lean`、`NoCap.lean`、`Phase.lean`、`Points.lean` 编写。校准阶段以 `Fm25Witnesses.revised.lean` 中全部核心构造（`phaseReturnStage`、`consolCompleteStage`、`consolAltStage`、`nonDivTrendStage`、`nonDivTrendStage0`、`oppThirdSellD1`、`oppThirdSellD2`、`oppThirdSellD2Full`）对拍，全部断言与 Lean 内核完全一致（日志见 `logs/verify_fm25.log`）。

### 2. 穷举界、实例数与最小例核查

| 检验项 | 穷举或采样域 | 总实例数 | 为假或反例数 | 备注 |
| :--- | :--- | ---: | ---: | :--- |
| R1（同账本、任取 `origin`、存在 `judge`、去首切点） | 严交替诚实折线，值 `0..3`，段数 3 至 6（1,222 条） | 16,096 | 2,590 | 首例 `[0, 1, 0, 2, 1]` 切点 4（中枢 `[0, 3)` 核 `[0, 1]`） |
| R1（扩展至段数 7） | 严交替诚实折线，值 `0..3`，段数 7（1,586 条） | 13,724 | 3,570 | 同上 |
| R2（同段表任取合法分解，看 `b.stop`） | 严交替诚实折线，值 `0..3`，段数 3 至 6 | 16,096 | 10 | 最小例 `[0, 1, 0, 3, 2]` 切点 4 |
| R2 最小例 `[0, 1, 0, 3, 2]` 全分解穷举 | 全部合法中枢表（空与单枢 `[0, 3)`）、`origin ∈ 0..4`、深度 `0/1`、全部任意 `closingDir?` 组合 | 820 | 820（全无信号） | 唯一合法中枢 `[0, 3)` 核 `[0, 1]`；且段数 4 小于 8，无法触发一类与二类点 |
| R3a：`carryNineRule.default`（主干默认进位规则） | 严交替诚实折线，段数 5 至 11 随机 15,000 条 | 9,365 | 698（R1 假） | 反例 9 段封顶块 `[2, 7, 3, 7, 2, 6, 4, 5, 2, 3]` 切点 9（核 `[3, 7]`，末段 `[2, 3]` 出口 3 落核内） |
| R3b：`noCapRule`（底层严交替极值段） | 严交替诚实折线（段数 3 至 6 全穷举 198 例 + 段数 5 至 11 随机 5,536 例） | 5,734 | 0 | 仅因底层极值段把离开段出口强制推至核沿而巧合触发震荡点，见下文分析 |
| R3b'：`noCapRule`（一般合法 `Seg`） | 合法 `Seg`（模拟高阶粗化段，端价落包络内），段数 5 至 11 随机 15,000 条 | 2,968 | 1,255（R1 假） | 首例切点 4 中枢 `[0, 4)` 核 `[4, 5]`，末段 `dir=.down` 范围 `[2, 6]` 出口 6，全谓词假 |
| R3c：`sameLevelRule`（底层 3 段） | 严交替诚实折线，值 `0..3`，段数 3 | 1,200 | 0 | 仅切 3 段单枢块；一般合法 `Seg` `[Seg(up, [0,10], 5, 5)] × 3` 切点 3 连 R2 加 `thirdShapeAt` 皆假 |
| R4：R2 放宽并加入无时序门 `thirdShapeAt` | 一般合法 `Seg` 3 段内收段 `[Seg(up, [0,10], 5, 5)] × 3` | 1 | 1（假） | 即使放弃三类点时序门与 `phaseAt (cut - 2)` 门，内收段仍无信号 |

### 3. 独立判断：是否存在漏掉的合理且成立读法

本工位的判断与反例先行报告一致：

1. `StructuralCompletenessR1` 是票面「任何走势类型的起点和终点都落在谓词族之一上」最忠实于现行主干声明的读法。走势类型按 `Chan/Defs/Level/TrendType.lean` 只能取 `Finished` 完成块中 `classifyTrend b ≠ none` 者；同一走势类型依附于同一分解账本；去掉分解首切点 `d.marks.head?` 恰当排除了数据起点 0 与截断首切点的定义伪影；允许 `reorigin?` 排除了观察起点取窄造成的假阴性；量化存在 `judge` 忠实体现了「结构版」剥离力度的含义；谓词族纳入一、二、三（含类三类）与震荡点符合现行四类主谓词及 B-13 判例。
2. `StructuralCompletenessR2` 把判定放宽到同段表任意合法分解 `d'`，仍被 4 段严格交替折线 `[0, 1, 0, 3, 2]` 证伪，说明否定结论并非来自「固定了账本」。
3. 排查全部潜在更窄或更宽的替代读法后，确认**没有**更贴近票面且成立的读法被漏掉：
   - 若仅限定为趋势完成块（R1t 与 R2t）：在两枢紧邻无连接段（缝隙 1）、连接段方向不符、末段收于核内等情形下 R1t 均告失败；诚实收笔下 R2t 亦有反例（如 9 段下跌趋势 `[20, 21, 20, 21, 10, 12, 5, 6, 2, 3]` 切点 9），一般合法 `Seg` 下即使任意收笔亦不成立。
   - 若限定为主干具体块规则：主干默认规则 `carryNineRule.default` 在诚实严格交替折线上即有 698 例 R1 反例；`noCapRule` 与 `sameLevelRule` 虽在「底层深度 0 严格交替极值段」这个极窄域上 0 失败，但二者都不产出趋势块，且 `noCapRule` 块尾停在离开段末尾而非三类点，其零失败纯粹是极值段把离开段出口强行推到核沿的副产品，一进入高阶合法 `Seg`（如 `LevelTower` 粗化段）立即在 2,968 例中失败 1,255 例，因此不能作为第 7 项的忠实正面读法。
   - 若把无时序门的 `thirdShapeAt` 或 `BreakoutRetest` 纳入谓词族：在 R1 下盘整块 `[10, 15, 11, 16, 13]` 终点 4 仍为假；在一般合法 `Seg` 上连 R2 加 `thirdShapeAt` 也为假。

## 四、`strongest_thirdPoint_on_extended_view` 独立核验

1. **与票面意思核对**：票面第 5 项为「三类点的重合关系」。原陈述第 26 条 `strongest_not_same_center_thirdAt` 只表达了同一分解原末枢上必不重合的负面界线；本条精确表达了 101:28 原文「第二类买点刚好构成原来下跌的最后一个中枢开始的震荡走势的第三类买点」在旧枢延伸视角 `d'` 上的正面一般定理（买卖双侧对称，兼涵深度 0 类三类点与正深度正式三类点），补齐了第 5 项的正面一半。
2. **逻辑逐行推演核实**：由 `h` 与 `hz` 得 `cut ≥ 10`、`z.start + 3 ≤ cut - 2`、`test.dir = side.flip` 与 `ahead side (edge side.flip test.range) (edge side z.core)`；由 `hsteps`、`hstart` 与两枢的 `actual` 得前三段相同故 `z'.core = z.core`；由 `hstop` 得 `cut - 2 = z'.stop - 1`，为 `firstShapeIndex?` 的首候选且满足 `z'.start + 3 ≤ cut - 2`；由 `hrt` 推出 `rebound` 极值严格越过 `z'.core` 边界，满足 `thirdBuyEvent` 或 `thirdSellEvent`；由 `hcr` 与 `z'.start ≤ cut - 3 < cut - 2` 得 `rebound.entry` 落在 `c.range ⊆ hull`，过 `thirdGeometry` 凸包门；切点 `cut` 处 `cut > z'.stop` 且 `test` 不触核故 `phaseAt d' cut = some .departure`；切点 `cut - 2` 处 `d'.recent d'.origin (cut - 2) = some z'` 且 `cut - 2 ≤ z'.stop` 故 `phaseAt d' (cut - 2) = some .oscillation`。全链条无缺口。
3. **穷举与前提紧性实算**（`logs/verify_fm25.log`、`logs/verify_extra_readings.log`）：
   - 诚实折线加 20% 合法区间扰动，40,000 次定向采样，命中前提 20,696 例（买侧 10,400、卖侧 10,296），**0 反例**。
   - 字段乱填的合法 `Seg`（含随机非交替起笔方向、随机包络内端价、随机 `closingDir?`），30,000 次采样，命中前提 22,661 例，**0 反例**。
   - 前提紧性验证（逐一删除单项前提并搜索反例）：
     - 删 `hrt`（`rebound.exit = test.entry`）：立即出现反例（例如 `c=[22, 24]` 出口 22、`rebound=[22, 24]` 触核 `[24, 24]` 但未越过核上沿 24、`test=[29, 33]` 跳空在核上方，`secondStrength? = some .strongest` 但 `thirdBuyEvent` 失败）。
     - 删 `hcr`（`c.exit = rebound.entry`）：立即出现反例（`rebound.entry = 16` 低于前序凸包下沿 `21`，`thirdGeometry` 凸包门失败）。
     - 删 `hstart`（`z'.start = z.start`）：立即出现反例（换起点成核导致核边界改变，`test` 重新触新核或 `thirdPoint` 失败）。
     - 删 `hstop`（`z'.stop + 1 = cut`）：立即出现反例（如 `z'` 仅延伸至 `cut - 2 = 8`，`rebound` 非跳空离开，`thirdShapeAt` 位置门失败）。
   - 结论：前提可满足、零反例、无冗余前提，可冻结。

## 五、平凡战术探针结果（追加 3 条陈述）

对追加的 3 条陈述依次单独尝试 `rfl`、`decide`、`simp`、`omega`、`grind`、`aesop`（共 18 次独立 Lean 4.36.0 调用，脚本 `scripts/run_probes.sh`，结果表 `logs/probe_additions.txt`）：

| 陈述 | `rfl` | `decide` | `simp` | `omega` | `grind` | `aesop` |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `structuralCompletenessR1_false` | 失败 | 失败 | 失败 | 失败 | 失败 | 失败 |
| `structuralCompletenessR2_false` | 失败 | 失败 | 失败 | 失败 | 失败 | 失败 |
| `strongest_thirdPoint_on_extended_view` | 失败 | 失败 | 失败 | 失败 | 失败 | 失败 |

无任何一条被单个平凡战术证完，无空洞信号。

## 六、两处主干缝隙的实算验证（供主控登记，不改声明）

两处缝隙均已在 Python 模型与 Lean 4.36.0 内核（`scripts/run_kernel_gaps.sh`，日志 `logs/verify_gaps_kernel.log`）双重实算核实，反例先行报告描述属实。

### 缝隙 1：`classifyTrend` 承认两中枢紧挨的趋势，而 `firstPoint` 要求中间至少一个连接段

- **主干源码对照**：`Chan/Defs/Level/TrendType.lean:46-54` 的 `classifyTrend` 只检查相邻两枢满足 `gapUp` 或 `gapDown`（且 `Finished.ordered` 只要求 `a.stop ≤ b.start`），允许 `prev.stop = z.start`；`Chan/Defs/Signal/Points.lean:80` 的 `firstPoint` 显式要求 `prev.stop < z.start`（并枚举 `prev.stop ≤ i < z.start` 的连接段）。
- **最小实算输入（8 段严格交替折线，内核定理 `ScratchRev.gap1_min_verified` 通过）**：
  - 价列：`[20, 24, 21, 23, 15, 18, 16, 19, 12]`（段 0 至 7）。
  - 两中枢：`z1 = [0, 4)`（核 `[21, 23]`，`zZone` `[20, 24]`）与 `z2 = [4, 7)`（核 `[16, 18]`，`zZone` `[15, 19]`），满足 `z1.stop = 4 = z2.start`（紧邻无连接段）与 `gapDown z1.zZone z2.zZone`。
  - 完成块 `[0, 8)` 通过 `Finished` 全部约束（含 `accounted`），`classifyTrend = some .downtrend`。
  - 末段 7 为 `[19, 12]` 向下，满足 `closingDir? 7 = some .down`、`prices? 7 = some (19, 12)` 与 `firstExit z2 .down 12 = true`（`12 < 16`）。
  - 在常真力度 `constTrueJudge` 与 `origin = 8` 下：`firstPoint` 买侧与卖侧均返回 `false`。
- **复核反例先行报告首例（内核定理 `ScratchRev.gap1_report_example_verified` 通过）**：
  - 价列：`[30, 34, 26, 33, 20, 21, 19, 21, 16, 17, 14]`，两枢 `[0, 4)`（核 `[30, 33]`，`zZone` `[26, 34]`）与 `[4, 8)`（核 `[20, 21]`，`zZone` `[19, 21]`）紧邻，完成块 `[0, 10)` 满足 `classifyTrend = some .downtrend`，切点 10 在常真力度下 `firstPoint` 买侧与卖侧均返回 `false`。

### 缝隙 2：`Center.thirdAt` 的时序门排除「离开段是成核第三段」的形态

- **主干源码对照**：`Chan/Defs/Center/Center.lean:138-139` 的 `thirdAt` 要求 `z.start + 3 ≤ k`；同时 `Chan/Defs/Signal/Points.lean:175` 的 `thirdPoint` 亦要求 `phaseAt d (cut - 2) = some .oscillation`。
- **最小实算输入（4 段严格交替折线，内核定理 `ScratchRev.gap2_min_verified` 通过）**：
  - 价列：`[0, 1, 0, 3, 2]`（段 0：`[0, 1]` 向上，段 1：`[1, 0]` 向下，段 2：`[0, 3]` 向上，段 3：`[3, 2]` 向下）。
  - 唯一可成核窗口与唯一合法中枢：`z = [0, 3)`（`start = 0, stop = 3`，核 `[0, 1]`）；`CanSeedCenter steps 0 = true`、`CanSeedCenter steps 1 = false`、`Center.window? steps 0 4 = none`。
  - 纯几何读数：`z.thirdShapeAt .up steps 2 = true`、`z.firstShapeIndex? .up steps = some 2`（段 2 向上越过核上沿 1，段 3 向下回试 `[2, 3]` 严格高于 1）。
  - 时序门与信号读数：因 `z.start + 3 = 3 > 2 = k`，故 `z.thirdAt .up steps 2 = false`、`z.destroyed steps = false`、`thirdGeometry d .up 4 = false`、`thirdPoint d .up 4 = false`。同时切点 2 处 `phaseAt d 2 = some .transition`（非 `.oscillation`），切点 3 为 `.oscillation`，切点 4 为 `.departure` 且双侧 `oscillationPoint` 均为 `false`。

## 七、阻断与替换签名

本轮复核阻断数为 0（无反例、无不可满足前提、无与票面意思不符、无类型或公理失败），无需替换签名。

## 八、第二件：合稿清单与交付校验

1. **`Fm25Stmts.lean`**（命名空间 `Chan.Proofs.SignalBasics`）：
   - 以修订件为合稿正本，共 36 条 `theorem … := by sorry` 与 3 个辅助定义（`rhythmDual`、`StructuralCompletenessR1`、`StructuralCompletenessR2`）。
   - `diff -u` 核对（`logs/diff_stmts.txt`）：起草稿前 33 条陈述、`rhythmDual` 及全部文档串一字未改，仅在文件末尾新增 `section ReviewAdditions`（2 个定义、3 条陈述）。
   - 在主干基线 `8852fec33e` 上 `lake env lean` 退出码 0，零报错，恰 36 条 `declaration uses sorry` 警告（`logs/check_stmts_rev.log`）。
2. **`Fm25Witnesses.lean`**（命名空间 `ChanTest.SignalWitnesses`）：
   - 以修订件为合稿正本，共 18 条见证定理（零 `sorry`）。
   - `diff -u` 核对（`logs/diff_witnesses.txt`）：相对起草稿 16 条，仅做了 4 处改动：将 `completeness_structural_nondiv_trend_counterexample` 替换为 `nondiv_trend_end_reading_sensitive`（附 `nonDivTrendStage0`）；新增 `consolidation_end_signal_in_alt_ledger`（附 `consolAlt*`）；收窄 `same_rule_two_decomps_opposite_thirdSell` 文档串；新增 `same_rule_two_decomps_opposite_thirdSell_full`（附 `oppThirdSellZ0`、`oppThirdSellD2Full`）。其余全部定义、证明与夹具一字未改。
   - 在主干基线 `8852fec33e` 上 `lake env lean` 退出码 0，零警告零报错（`logs/check_witnesses_rev.log`）。
   - 全部 18 条见证 `#print axioms` 均仅依赖 `[propext, Classical.choice, Quot.sound]`，无 `sorryAx`（`logs/check_witnesses_axioms.log`）。
3. **禁用构造扫描**（`logs/banned_scan.log`）：两份交付文件对 `native_decide`、`axiom`、`unsafe`、`implemented_by`、`set_option`、`#eval` 均零命中。

## 九、观察

1. **缝隙 2 的双重门控**：在最小例 `[0, 1, 0, 3, 2]` 的终点 4 上，离开段 2 不仅过不了 `Center.thirdAt` 的时序门 `z.start + 3 ≤ k`，也同时过不了 `thirdPoint` 自身的阶段门 `phaseAt d (cut - 2) = some .oscillation`（切点 2 时中枢尚未成核，`phaseAt d 2 = some .transition`）。主控在票面登记缝隙 2 时可一并注明这两道门同源（均拒斥成核第三段作离开段）。
2. **加强版见证的括号措辞小瑕疵（供文字预审顺手修正）**：`Fm25Witnesses.lean` 第 336 行 `same_rule_two_decomps_opposite_thirdSell_full` 文档串首句括号内写「（替换原 `same_rule_two_decomps_opposite_thirdSell`）」，而文件中实际保留了原定理并另配加强版（符合主控裁定与任务书要求）。按任务书「文档串不在本任务改（另有文字预审）」的纪律，本合稿保持修订件原文不动，留给文字预审统一改顺。
3. **主干块规则与第 7 项的关系**：`noCapRule` 与 `sameLevelRule` 虽在底层严格交替极值段上因末段出口恰落核沿而未见反例，但这一现象在允许端价落于包络内部的一般合法 `Seg`（即高阶粗化段）上立即失效（`noCapRule` 2,968 例中 1,255 例失败）；而主干默认进位规则 `carryNineRule.default` 即使在底层严格交替折线上也已有 9 段封顶块反例。这从另一面印证了第 7 项结构版完备性在现行声明下确实不成立。
4. **同规则带完成块的项 10a 见证**：经内核核实 `completesUncapped oppSteps 0 7 = false`，因此当前 `same_rule_two_decomps_opposite_thirdSell` 与 `_full` 两份见证均为切点 `[0]` 的无完成块开放分解，块规则 `noCapRule` 不参与 `legal` 校验；文档串已诚实披露此事，不构成阻断，后续若需带完成块的同规则反例须另寻段表。

## 十、交付文件 SHA-256

| 文件 | 路径 | SHA-256 |
| :--- | :--- | :--- |
| `Fm25Stmts.lean` | `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm25/Fm25Stmts.lean` | `3ba678146afd720dd3d55554fd0f6da6a07ea901f0b25c330a43fc775f34a937` |
| `Fm25Witnesses.lean` | `/Volumes/AgentStorage/fm/tmp/fm-pre-w4-rev-fm25/Fm25Witnesses.lean` | `8ac31d04457cd3aaf3a75ca5edd040d0ffb80d55ab8ba5faedbe8df9534872ef` |
