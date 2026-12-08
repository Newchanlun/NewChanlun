# FM-85（#2631）审计线见证非作者核验报告

总结论：**PASS+NOTES**

## 核验对象与基线

- 核验任务书：分支 `pack/w4-audit` 提交 `c22cbf6e334fe8e9f74668824cea58a39dcd9109` 的 `VERIFY-FM-85.md`，实测 SHA-256 为 `c4aaea06d7a734b544ba7dd4d7433d5dfa6b74868ef7ee0665fc21acddfdae81`（与任务书要求一致）。
- 被审草稿：分支 `wip/fm-pre-research-mirror` 提交 `687e41e240c66c46b5c24e1af9b5a5cf4a26873c` 的 `pre-research/fm-pre-w4-audit-draft-fm85/`：
  - `draft/formal_math/Chan/Audit/Cases/Fm85AuthorCases.lean`：实测 SHA-256 `b6eb5cb23e6b7560761784eac3b692101cb2dc3006c0285394950356a62fae4d`（与起草报告记录一致）。
  - `REPORT.md`：实测 SHA-256 `9df26d093ab4d2c5eb25904c3a79a5b012e60a68ad0defa2d5b90456cc4b6988`。
- 基线提交：主干 `37cb70ab3d02c490e6c244e5d694de530c5bad6b`（`formal_math/`、`scripts/`、`docs/chanlun/text/blog/` 稀疏浅检出至 OrbStack Linux `/var/tmp/fm-pre-w4-audit-verify-fm85/repo`）。
- 工具链与依赖：Lean 4.36.0（`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`）、Lake 5.0.0-src+611c117、Mathlib v4.36.0。依赖从只读金源 `/Volumes/AgentStorage/fm/cache-2579/golden-packages-v4.36.0` 用 `cp -a` 复制到 Orb 原生盘 `/var/tmp/fm-pre-w4-audit-verify-fm85/packages` 并通过 `realpath` 核验；未写金源，未从源码编译 Mathlib，未跑七步闸门，未写共享主检出 `/Users/silencehan/Projects/NewChanlun`。

### 磁盘空间快照（`df -h`）

完整输出见 `logs/df-mac.log` 与 `logs/df-orb.log`：

- macOS 宿主（开始前）：系统数据卷 `/System/Volumes/Data` 容量 926Gi，已用 842Gi，可用 39Gi（96%）；外置盘 `/Volumes/AgentStorage` 容量 931Gi，已用 912Gi，可用 19Gi（98%）；OrbStack 卷容量 116Gi，可用 44Gi（63%）。
- OrbStack Ubuntu（复制依赖后）：`/dev/vdb1` 容量 116G，已用 78G，可用 38G（68%）。

## 逐文件结论

| 文件 | 结论 | 摘要 |
|---|---|---|
| `formal_math/Chan/Audit/Cases/Fm85AuthorCases.lean` | **PASS+NOTES** | 全部 6 条定理零警告通过 `lake build --wfail`、公理仅 `propext`、无禁用记号与局部选项、分层与命名合规、结论未夸大；另有 3 项不阻断的细注见下。 |

## 逐定理封闭清单核验表（`Chan.Audit.Cases.Fm85AuthorCases`）

说明：清单第 1 项（编译、公理、禁用写法）与第 5 项（分层与落点）对全文件 6 条定理均通过；下表逐条列明清单 1 至 5 项结果。

| 定理 | 对应条目 | 1. 编译与公理 | 2. 是否正是所称分离或否定 | 3. 输入与合法性检查 | 4. 引文（文件内） | 5. 分层与落点 |
|---|---|---|---|---|---|---|
| `case026_seed_and_touch` | B-41，026 AS5 | 通过；公理 `[propext]` | 是。证 `[0,2)` 无核、`[0,3)` 成核 `[1848,1849]`、`[0,4)` 触边延伸至 `stop=4`。 | `turns026` 经 `legs` 与 `Seg.ofBounds` 算出，调用 `Center.window?`。无自由布尔。草稿未内嵌 `AltSeq`/`Zigzag` 证明，独立核验通过（NOTES-1）。 | 无课行号引文 | 合规 |
| `case026_two_windows_at_g3` | B-41，026 AS5/AS7/AS8/AS11 | 通过；公理 `[propext]` | 是（附 NOTES-2）。`[0,5)` 与 `[1,5)` 核分别为 `[1848,1849]`、`[1848,1848]`，`departureIndex? .down (segs026.take 6)` 均为 `some 4`（按 `Center.lean:155` 等价于 `thirdSellAt` 在离开段 4、回试段 5 成立）。 | 同上；经实测改用完整 `segs026` 结果仍为 `some 4`。 | 无课行号引文 | 合规 |
| `case026_as6_geometry_yes_formal_no` | B-41，附录七第 2 条，026 AS6 | 通过；公理 `[propext]` | 是（附 NOTES-3）。在 `[0,3)` 上证 `thirdSellEvent`、`thirdShapeAt`、`firstShapeIndex? = some 2` 均为真，但 `z.start + 3 ≤ 2` 为假、`thirdSellAt ... 2` 为假。 | `segs026Strict` 与 `segs026` 共用前三段，仅按 AS6 反事实将 `g2` 从 `1848` 降至 `1847`。无自由布尔；独立核验通过 `AltSeq`/`Zigzag`。 | 无课行号引文 | 合规 |
| `case026_as9_adjacent_windows` | B-41，026 AS9 | 通过；公理 `[propext]` | 是。证 `[1,4)`、`[4,7)` 均成核且中间切片 `extract 4 4 = []`；文档串与报告明言只复算事实前件，未宣称证明一般连接规则。 | 同 `segs026`；独立核验通过 `AltSeq`/`Zigzag`。 | 无课行号引文 | 合规 |
| `case031_as1_lows_do_not_locate_top` | B-41，031 AS1/AS3 | 通过；公理 `[propext]` | 是。固定 `5386.39`、`5386.47` 两低点与两翼，仅改 `10:16` 高点（`538650` vs `538660`），经主干 `klineNormalize`、`scanLocalFractals`、`extremeAt` 得顶分型原始下标 `[2]` 与 `[1]`，有效说明数据缺口。 | `bars031WithHigh` 每根 `Bar` 持 `lo ≤ hi` 证明，经 `klineNormalize` 产出规范序列（独立核验均满足 `IsInclusionFree`）。合成两翼与高点已如实标注。 | 无课行号引文 | 合规 |
| `case043_as5_both_orientations_seed` | B-41，附录七第 3 条，043 AS5 | 通过；公理 `[propext]` | 是。在 `6124` 起点、整体收低 `6123` 的四段折线上，先后两窗方向分别为下上下与上下上，主干 `CanSeedCenter` 与 `window?` 均成核且核均为 `[6121,6123]`；明注仅查成核接口，非历史行情重放。 | `segs043` 由 `legs` 与 `Seg.ofBounds` 构造，合成方向探针已明示；定理内已验两窗方向序列，独立核验通过 `AltSeq`/`Zigzag`。 | 无课行号引文 | 合规 |

## 五条封闭清单详核

### 1. 编译、公理与禁用写法

- 命令：`lake build --wfail Chan.Audit.Cases.Fm85AuthorCases`（日志见 `logs/lake-build.log`）。仅编译 `Chan.Defs` 依赖模块及草稿模块，退出码 0，零警告，未触发 Mathlib 源码编译。
- 公理检查（日志见 `logs/axioms-and-tokens.log`）：全部 6 条定理均为 `[propext]`，无额外公理。
- 禁用记号与局部选项扫描（日志见 `logs/axioms-and-tokens.log`）：`sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern`、`partial`、`#eval`、`set_option`、`maxRecDepth`、`maxHeartbeats`、`include_str`、`run_tac`、`run_cmd`、`by_elab` 均零命中。

### 2. 定理结论与专项核查二

重点核对以下两条核心结论是否证得其事、有无夸大：

1. **「FM60A-026 的 AS6 与主线不一致」**：
   - `054:24`（026 AS6）原文为「当然，如果前面d1>g2，那g2就是第三类卖点了」。
   - 主干 `Chan/Defs/Center/Center.lean:138-139` 定义 `thirdAt z d xs k := decide (z.start + 3 ≤ k) && (z.firstShapeIndex? d xs == some k)`，而 `thirdSellAt` 即 `thirdAt .down`。
   - `case026_as6_geometry_yes_formal_no` 在 `segs026Strict` 的唯一成核窗 `[0, 3)` 上，同时证得局部事件 `thirdSellEvent` 与纯几何定位 `thirdShapeAt`/`firstShapeIndex? = some 2` 为真，但因离开段 `g1d2` 下标 `k = 2` 违反时序门 `z.start + 3 ≤ k`（`0 + 3 ≤ 2` 为假），`thirdSellAt segs026Strict 2` 为假。
   - 独立补充核验（`logs/check-legality.log`）：`Center.window? segs026Strict 0 3` 的 `departureIndex? .down segs026Strict` 为 `some none`，且 `[0, 4)`、`[1, 4)` 均不成核；另查 `Chan/Defs/Signal/Points.lean:119,170,185,199`，`thirdGeometry` 严格门控于 `z.thirdAt side d.steps i`，故 `Signal.isThirdSell` 与 `isPseudoThirdSell` 在承载该中枢的分解上同样必为假。
   - 结论：**定理证的就是这件事，没有说大**。细注见 NOTES-3。

2. **「FM60A-043 的方向条件主线成核判据未承载」**：
   - `024:70`（043 AS5，亦即 012 AS7）原文要求「如果是向上的走势，里面的中枢一定是下-上-下的，向下的相反」。
   - 核查基线源码：`Chan/Defs/Center/Center.lean:15,20,26,82` 的 `seedBounds`、`CanSeedCenter`、`window?` 与注释明确规定成核只读三段价格值域交集；进一步检索 `Chan/Defs/Level/` 全目录（`CarryNine.lean`、`CleanSplit.lean`、`NoCap.lean`、`Rule.lean`、`SameLevel.lean`、`SameLevelSearchLead.lean`、`TrendType.lean`），所有成核入口（含 `firstSeedFrom`）均不接收外层走势方向参数，也不筛选下上下与上下上（`CarryNine.lean:136-137` 的 `EntryPolicy.requireEntry` 仅按索引跳过首段，并非外层走势方向门）。
   - `case043_as5_both_orientations_seed` 在同一条起点 `6124`、整体收低 `6123` 的交替四段折线上，证得 `[.down, .up, .down]` 与 `[.up, .down, .up]` 两窗口均使 `CanSeedCenter` 为真且 `window?` 成同核 `[6121, 6123]`；草稿文档串与报告均明注这是对主干成核接口的检查，不是 2008-03-17 历史 60 分钟行情重放。
   - 结论：**定理证的就是这件事，边界表述准确，没有说大**。

### 3. 输入来源、有无调数与合法性检查（含专项核查一前半）

- **有无自由布尔或手填中间结构**：无。未使用 #2598 第 3 项点名的任何标签类结构，全部结果由主干 `Center.*` 与 `Base.*` 函数直接算出。
- **是否由判例数据构造、有无为凑作者陈述调输入**：
  - `FM60A-026`（`turns026`、`segs026Strict`）：对照 `formal_math/sources/cases/fm60a/author-statements/kernel-cases.jsonl`，严格保持 `g0 = 18.5 元`（1850 分）、`d1 = g2 = 1848`、`d2 = g4 = 1846`，其余顶点为满足正文相对序的合成整数分值，并在代码注释（第 29 行）和报告（第 108 行）显式交代补入的 `d4 < d3 < d2 < g3 < d1 < g1 < g0`；AS6 反事实仅把 `g2` 降至 `1847 < d1`，未改前三段，也未为迎合原文结论调整输入（反而在主干上证出与 AS6 不一致）。
  - `FM60A-031`（`bars031WithHigh`）：固定 `081:30` 原文数字 `5386.39` 与 `5386.47`，仅变动原文未给的 `10:16` 高点（`538650` 对比 `538660`）以演示缺失报价对包含合并与顶分型归位的影响，明确标明两翼与高点属合成值。
  - `FM60A-043`（`segs043`）：取 `102:346` 起点 `6124` 与四段数，其余转折点明示为合成方向探针。
  - 核查结论：**未发现为凑作者陈述而调整输入的情形**。
- **手构输入合法性判据核对**：草稿使用辅助函数 `legs` 经 `Seg.ofBounds` 构造 `List (Seg Nat)`，但草稿内未同时证明 `AltSeq` 或 `Zigzag` 合法性（见 NOTES-1）。核验方通过独立脚本 `scripts/check_input_legality.sh`（日志 `logs/check-legality.log`）实测确认：`segs026`、`segs026Strict`、`segs043` 全部满足 `Chan.Defs.Alt.AltSeq` 与 `Chan.Defs.Alt.Zigzag`，`bars031WithHigh` 两组变体经 `klineNormalize ⟨.up⟩` 均满足 `Chan.Defs.Base.IsInclusionFree`。

### 4. 引文与 72 条作者陈述逐条对账抽查（含专项核查一后半）

- **Lean 草稿文件内引文**：`Fm85AuthorCases.lean` 文档串仅引「第 54 课」及陈述编号（`026 AS5` 等），无「课:行号」格式引文。
- **起草报告 72 条陈述表完整度核对**（脚本 `scripts/check_coverage_and_sources.py`，日志 `logs/check_coverage_and_sources.log`）：起草报告「九例逐条对照」表实有 72 行，与 `kernel-cases.jsonl` 的 9 例 72 条 `(case_id, statement_id)` 顺序与编号完全一一对应。
- **源库 80 个引文切片全量自动核对**（脚本 `scripts/audit_72_statements.py`，日志 `logs/audit_72_statements.log`）：全部 80 个引文切片对着 `docs/chanlun/text/blog/` 博文正本核对，行号均有效、全部逐字匹配（`verbatim=True`）、零行首注、引文切片及所在物理行均零行内编者注。
- **人工抽查（每例至少 2 条，实抽 19 条）对着 `docs/chanlun/text/blog/` 核对**（日志 `logs/check_blog_lines.log`）：

| 判例 | 抽查陈述 | 课行号与正本界标 | 逐字与作者归属核对 | 起草报告对账是否准确 |
|---|---|---|---|---|
| FM60A-011 | AS2 | `024:40`（`↑正文` 在 `:52`，界前） | 逐字相符，无注，作者正文原话 | 准确 |
| FM60A-011 | AS5 | `024:36`（界前） | 逐字相符，无注，作者正文原话 | 准确 |
| FM60A-012 | AS3 | `024:40`（界前） | 逐字相符，无注，作者正文原话 | 准确 |
| FM60A-012 | AS7 | `024:70`（界后答疑区，`:68 ===` 后） | 逐字相符，无注，作者答复网友 KK | 准确 |
| FM60A-020 | AS3 | `057:32`（`↑正文` 在 `:48`，界前） | 逐字相符，无注，作者正文原话 | 准确 |
| FM60A-020 | AS5 | `057:32`（界前） | 逐字相符，无注，作者正文原话 | 准确 |
| FM60A-021 | AS1 | `057:30`（界前） | 逐字相符，无注，作者正文原话 | 准确 |
| FM60A-021 | AS6 | `057:42`（界前） | 逐字相符，无注，作者正文原话（确写「10个线段」而列 9 项） | 准确 |
| FM60A-026 | AS5 | `054:24`（`↑正文` 在 `:76`，界前） | 逐字相符，无注，作者正文原话 | 准确 |
| FM60A-026 | AS6 | `054:24`（界前） | 逐字相符，无注，作者正文原话 | 准确 |
| FM60A-026 | AS11 | `054:198`（界后答疑区，`==` 后） | 逐字相符，无注，作者答复网友「袖手旁观」 | 准确 |
| FM60A-027 | AS4 | `054:54`（界前） | 逐字相符，无注，作者正文原话 | 准确 |
| FM60A-027 | AS7 | `054:72`（界前） | 逐字相符，无注，作者正文原话 | 准确 |
| FM60A-028 | AS6 | `054:56`（界前） | 逐字相符，无注，作者正文原话 | 准确 |
| FM60A-028 | AS10 | `054:178`（界后答疑区，`==` 后） | 逐字相符，无注，作者答复作业提问 | 准确 |
| FM60A-031 | AS1 | `081:30`（`↑正文` 在 `:78`，界前） | 逐字相符，无注，作者正文原话 | 准确 |
| FM60A-031 | AS6 | `081:110`（界后课间帖） | 逐字相符，无注，作者次日放宽新笔原文 | 准确 |
| FM60A-043 | AS1 | `102:346`（`↑正文` 在 `:48`，界后解盘帖） | 逐字相符，无注，2008-03-17 解盘作者原话 | 准确 |
| FM60A-043 | AS5 | `024:70`（界后答疑区） | 逐字相符，无注，作者答疑原话 | 准确 |

- 另核起草报告 B-44 与 B-45 节对博文正本的归属拆分（`069:20/34/38`、`078:42/44`、`102:426`、`105:518/526`、`108:178/180`），均与 `docs/chanlun/text/blog/` 原文完全相符。

### 5. 模块分层与落点

- 路径许可：`formal_math/verification/precheck/precheck.py:36-37` 将 `formal_math/Chan/Audit/Cases/` 列入 `audit` 角色允许范围。
- 构建发现：`formal_math/lakefile.toml:16-18` 的 `Chan` 库配置 `globs = ["Chan.*"]`，可自动发现该模块，无需改构建配置。
- 导入方向：`formal_math/verification/runner/run.py:2734-2735,2740-2747,2774-2775` 将 `Chan.Audit.Cases.Fm85AuthorCases` 归入 `AUDIT_LANES`（`Chan.Audit`），允许依赖 `FOUNDATION | PROOF_LANES | AUDIT_LANES`，禁止依赖 `ChanTest`、`ChanChallenge`、`ChanDyn`、`ChanExplore`。草稿仅用 `public import` 导入 `Chan.Defs.Center.Center` 与 `Chan.Defs.Base.Fractal`（均属 `FOUNDATION`），完全符合分层规则。
- 命名与重名：文件头 `module` / `public import` / `@[expose] public section` / `namespace Chan.Audit.Cases.Fm85AuthorCases` 与同层 `Chan/Audit/Math/LiteralRefutations.lean`、`Chan/Audit/Separation/CenterChoice.lean` 风格一致；检索基线 `Chan/` 与 `ChanTest/` 无任何同名声明冲突。

## 专项核查三：八例不可回归所称缺项逐例核对

基线 `formal_math/sources/cases/fm60a/market/windows/` 仅包含甲批 12 例（`001, 002, 003, 004, 005, 006, 029, 038, 049, 055, 056, 059`），与本票 9 例内核库（`011, 012, 020, 021, 026, 027, 028, 031, 043`）交集为空。逐例对照 `inventory/cases.jsonl`、`kernel-cases.jsonl` 与博文正本核验如下：

| 判例 | 起草报告所称缺项 | 核验结果与依据 |
|---|---|---|
| FM60A-011 | 缺上证 2007-01-12 至 17 的 5 分钟行情、各点价格、分解基底、MACD 预热与柱值、大中枢段表及首次回试、对齐次级行情。 | **属实**。`inventory/cases.jsonl` 记 `data_status: "仓内没有"`，`024:40` 仅给时刻无价格和柱值，`kernel-cases.jsonl` OV1 至 OV4、OV13 均标原文未指明。 |
| FM60A-012 | 同 011 缺 5 分钟行情与价格，缺 A/C 极值窗口、C 段截至 10:40 子段表及三红柱面积值。 | **属实**。`inventory/cases.jsonl` 记 `data_status: "仓内没有"`，`kernel-cases.jsonl` OV1 至 OV4 均标原文未指明。 |
| FM60A-020 | 缺图上编号 0 至 6 到分钟地址映射、逐段端点表、45/56 子段地址、530 1 分钟行情与绿柱值（原文仅报输出区间 `[4087,4122]` 与 `4077`）。 | **属实**。`inventory/cases.jsonl` 记 `data_status: "仓内没有"`、`image_dependent: true`；`057:32` 确未给逐段高低端点，不能拿目标输出反填输入。 |
| FM60A-021 | 缺全图 10 段逐段端点与行情、01 缺口在全图塔处理、23/67 绿柱值、67/78/89 子段及微弱程度口径、2/7/9 地址与力度（原文仅报 `[4015,4122]` 且「10 个线段」与 9 项算式字面不一）。 | **属实**。`inventory/cases.jsonl` 记 `data_status: "仓内没有"`、`image_dependent: true`，`kernel-cases.jsonl` OV2 至 OV9、OV15 均标原文未指明。 |
| FM60A-027 | 缺全图 `g0..g7` 逐段价表与三小括弧块真实端点及完成证据、缺 `d7g7` 内部 K 线高低价或三子段地址、缺 MACD 序列（不能把 `[d2,g5]` 当输入）。 | **属实**（附 NOTES-4 边界观察）。`inventory/cases.jsonl` 记 `image_dependent: true`，`kernel-cases.jsonl` OV1/OV3/OV4/OV5/OV8 明记各点具体报价、`g5` 与 `d2` 严格/相等关系及 `d7g7` 内部 OHLC 均未指明。 |
| FM60A-028 | 同 027，缺原图逐段端点（含 `g7` 相对 `d3` 位置）、`d7g7` 内部 K 线或三子段报价、全图前导段与首次回试地址、MACD 序列。 | **属实**（附 NOTES-4 边界观察）。`inventory/cases.jsonl` 记 `image_dependent: true`，`kernel-cases.jsonl` OV2/OV4/OV7/OV10 明记上述价位与位置均未指明。 |
| FM60A-031 | 缺相邻分钟 OHLC（含 `10:16`/`10:17` 高点与前序 K 线）、原作者所用行情软件与同源数据、当日 1 分钟中枢二三段数据及次日绿箭头 K 线。 | **属实**。`inventory/cases.jsonl` 记 `data_status: "仓内没有"`，`kernel-cases.jsonl` OV2/OV3/OV6 均标未指明，且 `case031_as1_lows_do_not_locate_top` 已用内核证明两低点不足以定顶。 |
| FM60A-043 | 缺 2007-10-16 至 2008-03-17 上证 60 分钟聚合行情、4 个线段中间转折点价格与图段表、基底映射、后续第 5 线段反抽笔与位置 3 地址及力度。 | **属实**。`inventory/cases.jsonl` 记 `data_status: "仓内没有"`、`image_dependent: true`，`kernel-cases.jsonl` OV3 明记四段中间端点价位与次序未指明，且 AS2/AS3/AS4/AS6/AS7 涉及当时尚未走出的反抽分支。 |

附核 `FM60A-026` 部分未回归项（AS10 三块升级例外、AS12 `d7g7` 内部形态与全图）：确缺原图完整价表与 `d7g7` 逐根高低价，属实。

## 对「不适用」「未决」与台账 `audit_status` 建议的核对

对照基线 `formal_math/formalization.yaml`（第 2355 至 2703 行）与 #2296 封闸审计 `logs/46组.md` 核验各组：

| 组 | 基线现值（`audit_status` / `target_audit_status`） | 起草报告结论与建议值 | 核对结果 |
|---|---|---|---|
| B-41 | `判例记录` / `判例记录`（`delivery_state: 待实证回归`） | 部分补齐，建议保留 `判例记录` 与 `待实证回归`，补充 `Fm85AuthorCases` 定位但不称全量回归完成 | **成立**。现有 6 条定理仅覆盖 026 前缀、031 数据缺口与 043 成核接口，12 个更正候选与九例完整原例均未全量回归。 |
| B-42 | `已否证` / `已否证`（`delivery_state: 待证反例陈述`） | 已有局部否证 `Chan.Audit.Math.LiteralRefutations.refute_b42_penProofCasesPartitionLiteral`，建议保留 `已否证` 且证据仅限该定理 | **成立**（附 NOTES-5）。核验方已确认 `Chan.Audit.Math.LiteralRefutations` 编译通过，该定理确实以 `(0,1)` 否证 `b42_penProofCasesPartitionLiteral` 穷尽性；对其余笔误与 `052:22` 的界定审慎合理。 |
| B-43 | `不可证伪` / `不可证伪` | 性质上不适用，建议保留 `不可证伪` | **成立**。六项未兑现预告与 `081:62` 开放研究问题非内核反例可证伪命题。 |
| B-44 | `判例记录` / `判例记录` | 性质上不适用，建议保留 `判例记录` | **成立**。经正本回查，069/078/102/105 四处属编者注归属隔离与门禁 11 身份核验范畴，非 Lean 反例对象。 |
| B-45 | `不可证伪` / `不可证伪`（`delivery_state: 待实证回归`） | 性质上不适用，建议保留 `不可证伪` 并维持与 `待实证回归` 区分 | **成立**。经查 `inventory/cases.jsonl` 中 FM60A-052、FM60A-058 与博文 `105:518/526`、`108:178/180`，052 为带完成前提的条件预案（「30 分」仅在编者注），058 无数值定义，纯逻辑不可证伪。 |
| B-46 | `null` / `null`（`disposition: 排除`） | 性质上不适用，建议保持空值 `null` | **成立**。与基线台账及封闸审计一致。 |

另核起草报告对既有 `ChanTest` 见证（`ChanTest.Fm2555CasesWitnesses.case054_d0_all_agree`、`case054_d1_all_agree`、`ChanTest.Fm2597CasesAndReachWitnesses.eval_T7_054_depth0_no_prior_center`）保留原位、不引作 B-41 原图重算的判断：经查两文件文档串与源码（`logs/check_refs_and_b42.log`），三者确为研究者构造示意而非第 54 课原图复算，判断准确。起草报告正文中提及的全部 33 个主干 Lean 标识符经检索均存在于基线代码中。

## NOTES 与观察

1. **NOTES-1（输入合法性证明未内嵌，清单第 3 条）**：`Fm85AuthorCases.lean` 用辅助函数 `legs` 经 `Seg.ofBounds` 构造 `segs026`、`segs026Strict`、`segs043`，未在文件内同时给出 `Chan.Defs.Alt.AltSeq` 或 `Chan.Defs.Alt.Zigzag` 合法性证明（仅在 `case043_as5_both_orientations_seed` 中核验了两三段窗方向）。因 `Center.window?` / `CanSeedCenter` 接口本身直接接收 `List (Seg P)`，且核验方独立脚本已实测三者全部通过 `AltSeq` 与 `Zigzag` 检查、`bars031WithHigh` 两组变体经 `klineNormalize` 均满足 `IsInclusionFree`，故不阻断；建议记录或在入库前顺手补证。
2. **NOTES-2（`case026_two_windows_at_g3` 窗口右界语义，清单第 2 条）**：`054:32` 后一式括弧写到 `(d1g1+g1d2+d2g2)+g2d3`，而定理取覆盖至离开段 `g2d3` 的窗口 `[1, 5)` 与 `[0, 5)` 再求 `departureIndex? .down (segs026.take 6) = some 4`。这是遵循主干 `Center.thirdShapeAt`（`Center.lean:129`）对相连离开段要求 `k + 1 == z.stop` 的接口规则，起草报告第 108 行已明示，不构成偷换，特此注明便于审阅对齐。
3. **NOTES-3（`case026_as6_geometry_yes_formal_no` 的直接检验层，专项核查二）**：定理直接检验 `Center.thirdSellAt segs026Strict 2 = false` 与 `firstShapeIndex? = some 2`，未直接调用更高层的 `Signal.isThirdSell`。由 `Center.thirdAt` 与 `Signal.thirdGeometry` 的定义可严格推出全下标 `thirdSellAt` 为假（独立实测 `departureIndex? = some none`）且承载该中枢的分解上 `isThirdSell` / `isPseudoThirdSell` 必为假，结论未夸大；入库文档保持直接对象为 `Center.thirdSellAt` 的精确口径即可。
4. **NOTES-4（FM60A-027 与 FM60A-028 的边界观察，专项核查三）**：`inventory/cases.jsonl` 对 026、027、028 均标「依赖图片」，而 `classification.jsonl` 均标 `kernel_only`。起草工位对 026 前缀取正文偏序构造合成序值，对 027/028 则因缺原图关键大小关系（如 `g5` 与 `d2` 是否相等、`g7` 相对 `d3` 位置）及 `d7g7` 内部报价与块完成证据，拒绝补造 `g7` 冒充原例回归。在「原例回归」口径下理由属实；若后续有需要，可另行明确区分「符号多义性对照」与「原图回归」。
5. **NOTES-5（B-42 台账 `delivery_state` 提示）**：基线 `formalization.yaml:2441` 中 B-42 的 `delivery_state` 仍写「待证反例陈述」，与已入库的 `refute_b42_penProofCasesPartitionLiteral` 及 `audit_status: "已否证"` 略有滞后；后续 `decl` 角色收尾更新台账时建议一并复核。

## 产物与日志索引

- 报告：`/Volumes/AgentStorage/fm/tmp/fm-pre-w4-audit-verify-fm85/REPORT.md`
- 脚本：`scripts/checkout.sh`、`scripts/setup_packages.sh`、`scripts/build_fm85.sh`、`scripts/check_axioms_and_tokens.sh`、`scripts/check_input_legality.sh`、`scripts/inspect_fm60a_and_yaml.py`、`scripts/audit_72_statements.py`、`scripts/check_blog_lines.py`、`scripts/check_refs_and_b42.py`、`scripts/check_coverage_and_sources.py`
- 日志：`logs/df-mac.log`、`logs/df-orb.log`、`logs/lake-build.log`、`logs/axioms-and-tokens.log`、`logs/build-aux.log`、`logs/check-legality.log`、`logs/inspect_fm60a_and_yaml.log`、`logs/audit_72_statements.log`、`logs/check_blog_lines.log`、`logs/check_refs_and_b42.log`、`logs/check_coverage_and_sources.log`
