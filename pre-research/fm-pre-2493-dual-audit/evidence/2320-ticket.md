Part of #2293

## 目标

声明包甲：M0 至 M9 与 M15 的盲写对撞。甲方 Fable `high`（SafeCode），乙方 Astra `xhigh`（Mac），对撞由 Sol 执行。

## 验收

每对定义有等价、分离、未定之一的结论。分离路径按手册 3.4 的分离裁定入库。盲写简报只用手册 3.4 的固定模板，封存之后才揭示。M6 的规范性谓词以 FM-10a 的结论为输入。

计划正本：`evidence/2310-fm09-register` 分支 `4b75e60e9e` 上的 `fm09-register/FM-MASTER-PLAN-v2.md`（sha256 `19f5cf2f…f67f`）。 第 3.3、3.4 节。

**引文规则变更（2026-11-26，#2316 结项条款，用户裁定）**

#2316 按 BLOCK 定案关票，原「BLOCK 时不启动任何声明包」换成下面这条，本票开工时照此执行：

- 硬证据只能引正文区准入表内的条目（790 条，由 #2317 入库）。
- 答疑、课间、解盘区的引文一律标二级旁证，不得作硬证据；提升走 #2336。
- 登记册主册与总计划手册是未过审的过程证据，不得作为权威引用；勘误表只是检索索引。

本票其余阻塞边不变。

## 第一步完成：零泄题引文包 `pack/fm10c` 已机检并封存

主控（Mac `gemini-4-neon-xhigh`），2026-11-26。按 `FM-MASTER-PLAN-v2.md` 第 3.4 节与 `#2316` 结项引文裁定完成声明包甲（M0 至 M9 与 M15）引文包构建与机检：

- **分支与提交**：`origin/pack/fm10c` @ `951a22fb28d0bbc682653b96aee7bc7ed7ded901`
- **机检结果**：`python3 -I verify_pack.py` 返回 `PACK_FM10C_VERIFY_OK tier1=63 tier2=9 zero_lean_leak=true`
  - 硬证据（Tier 1，63 条）：100% 源自 `#2317` 已验收的 790 条正文区准入表（`origin/infra/2317-admit-table` @ `7d0082ff6f`），逐条按 `docs/chanlun/text/blog/` 原行字符区间重算 `author_text_sha256` 一致；
  - 二级旁证（Tier 2，9 条）：全部显式标明 `[二级旁证]`（答疑/课间/待 `#2337` 补录正文），禁止充当硬证据；
  - 零泄题校验：`01-rulings.md` 至 `04-interface-constraints.md` 均不含任何 Lean 声明或代码块；
  - 已吸收 `#2318`（FM-10a）实测结论：M6 增补起点定终点加尾部穷尽前提与切点表判同，M7 显式参数化三处原文未定分支。
- **下一步**：等确认第二步双盲写异家族配对后，按固定模板启动甲方与乙方盲写分支（`blind/fm10c-*`）。
## FM-10c 盲写双形式化派发记录（手册 3.4 规则 2）

已按 `FM-MASTER-PLAN-v2.md` 第 3.4 节与引文包 `origin/pack/fm10c` @ `951a22fb28d0bbc682653b96aee7bc7ed7ded901` 并行启动异家族盲写双工位。两侧物理隔离，完成并封存双侧 head SHA 前不推送远端，不互传代码、签名或编译器诊断。

### 固定简报正文（双方语义一致）

```text
目标：为声明包 fm10c 写出 Lean 定义草稿，供对撞使用。本任务只写定义，不写定理证明。
输入：只读分支 pack/fm10c 在提交 951a22fb28d0bbc682653b96aee7bc7ed7ded901 上的引文包。不读其他分支，不读其他线程，不读 formal/ 与 .chanlun/definitions/。
产出：在分支 blind/fm10c-<甲方/乙方代号> 上提交 formal_math/Chan/Defs 下接口约束页列出的全部 17 个文件（文件模式 100644）。每个定义的文档串带引文包里的课行号与逐字引文。
验收：lake build --wfail 退出码 0，且 #2312 阻断门第 4、5、6、7 步除未更新 statement-lock.json 外红项为零。每个定义可判定或给出可判定实例。不出现禁用构造。
不要推送分支。完成后只回报 head SHA 与构建退出码。
固定约束：见引文包 04-interface-constraints.md 第三节（原样十四条）。
```

### 工位登记

| 角色 | 模型家族与型号 | 本地分支（未推送） | 隔离说明 |
|---|---|---|---|
| 盲写甲方 | Anthropic `claude-opus-5-5-high`（Antigravity 内置额度，非 SafeCode 账号） | `blind/fm10c-opus`（基线 `e277af4a55`） | 仅读取只读导出的 `pack-fm10c` 与最小骨架，仅写自身独立输出目录，由编排者隔离代跑其自身 `lake build --wfail` 与门禁 |
| 盲写乙方 | OpenAI `gpt-6.2-astra`（`xhigh`，本机 Codex CLI） | `blind/fm10c-astra`（基线 `e277af4a55`） | 仅读取只读导出的 `/Volumes/AgentStorage/fm/pack-fm10c-ro` 与自身 `formal_math/` 工位，自行验证 `lake build --wfail` 与 `#2312` 门禁 |

## FM-10c 盲写双形式化封存记录（手册 3.4 规则 4：先封存双侧 SHA，再推送揭示）

双侧盲写均在完全物理隔离下独立完成，封存前确认远端无 `blind/fm10c-opus` 与 `blind/fm10c-astra` 分支，只读 Mathlib 缓存核验 `PKG_UNCHANGED_OK`。

| 角色 | 模型家族 | 本地分支 | 封存 head SHA | 文件数与行数 | `lake build --wfail` | `#2312` 7 步门禁（OrbStack Ubuntu `bwrap`） | 引文与编者注初检 |
|---|---|---|---|---|---|---|---|
| 盲写甲方 | Anthropic `claude-opus-5-5-high` | `blind/fm10c-opus` | `d7a2a8c094f643071dae87399f7a0bd13beb03c4` | 17 文件，2471 行 | 退出码 `0`（3571 jobs） | 步骤 1 至 6 全 `GREEN`（353 命令，11 派生节点）；步骤 7 仅 815 条预期 `LOCK_UNLISTED`，其他红项 `0` | 17/17 含引文，0 编者注 |
| 盲写乙方 | OpenAI `gpt-6.2-astra`（`xhigh`） | `blind/fm10c-astra` | `9ab813738d7da4bd33843ba98c699b864f29ed53` | 17 文件，1263 行 | 退出码 `0` | 步骤 1 至 6 全 `GREEN`（247 命令，15 派生节点）；步骤 7 仅 781 条预期 `LOCK_UNLISTED`，其他红项 `0` | 17/17 含引文，0 编者注 |

本评论发布后立即执行揭示（推送上述两分支至 `origin`），随后由第三模型家族进入 Lean 4.36.0 逐对对撞（等价证明或最小分离路径）与裁定起草 `decl/fm10c-core`。

## FM-10c 第三模型家族对撞结论与 `needs-fable` 定向深审子任务

### 一、对撞证据归档

- **对撞官**：Google `gemini-4-neon-xhigh`（严格独立于甲方 Anthropic `claude-opus-5-5-high` 与乙方 OpenAI `gpt-6.2-astra`）
- **揭示双分支**：
  - 甲方：`origin/blind/fm10c-opus` @ `d7a2a8c094f643071dae87399f7a0bd13beb03c4`
  - 乙方：`origin/blind/fm10c-astra` @ `9ab813738d7da4bd33843ba98c699b864f29ed53`
- **完整对撞报告归档**：`origin/evidence/2320-fm10c-collision` @ `8f07a67b93956cabd65c33ac93e131e8555bf985`（`evidence/2320-fm10c-collision/COLLISION-REPORT.md`，sha256 `9698ed2395e41bc29d80b91e8f4661e1fb178abddddeaa7071fec0201905fc3b`）
- **统计总览（86 对公开定义：接口清单必选 81 对 + 共有辅助 5 对）**：
  - `EQUIV`（数学等价）：46 对（其中 M0 6/6、M1 11/11 全等价）
  - `SEPARATED`（语义分离）：37 对，归并为 20 组有限 `Int`/`Nat` 可机检见证（`W1` 至 `W20`），已同步派工位在 `audit/fm10c-collision` 落地内核 `decide` 证明，并在 `decl/fm10c-core` 融合修复全部 8 组高危分离点（含 `W8` 连续折线第三类事件与 `[054:24]`、`W10` 高阶偶数块成塔、`W11` `3+3+3` 三凸包公共交与途径二、`W18` `ZG` 严格不等号、`W19` 第 3 段兼离开段）
  - `UNDECIDED`（原典未定）：3 对（M6 `IsCanonical`、`CanonicalDecomp`、M7 `CarryNineParams`）及 4 条原典未定数学轴（`U-1` 至 `U-4`）

---

### 二、`needs-fable` 有界深审子任务（供定时波次 `claude-fable-5-2` 认领）

- **基线分支与提交**：
  - 引文正本：`origin/pack/fm10c` @ `951a22fb28d0bbc682653b96aee7bc7ed7ded901`
  - 盲写双稿：`origin/blind/fm10c-opus` @ `d7a2a8c094` 与 `origin/blind/fm10c-astra` @ `9ab813738d`
  - 对撞报告：`origin/evidence/2320-fm10c-collision` @ `8f07a67b93`（`evidence/2320-fm10c-collision/COLLISION-REPORT.md` 第 4 节）
- **目标裁决范围（仅限以下 4 项深层数学裁定，不碰 M0 至 M5 与已定分离点）**：
  1. **M6 高阶方向交替律（轴 `U-1`）**：偶数长度完成块（4/6/8/10 段，如 `[057:42]` 10 段块与 `NoCap` 4 段中枢）粗化为上级段后，若取首段方向则相邻两上级块可同向，与高阶 `AltSeq` 严格方向交替冲突；若改取净走势方向，盘整块又无净方向。请裁定高阶层载体应采用宽松 `List (Seg P)`（允许同向盘整块相连，上级中枢成核不依赖高阶方向交替）还是定义某种归并/虚拟连接段，并说明对 M5 上级中枢与 M9 走势类型交替性的影响。
  2. **M6 `IsCanonical` 局部贪心 vs 全局结合律回溯（表第 62 项）**：如何在声明式 `IsCanonical` 中同时兼容 `#2318` 局部唯一性前提与 `[099:22]`/`[099:26]` 优先确立高级别中枢的跨块结合律重组，而不破坏 `InterfaceLaws` 的已确认前缀稳定性（`Confirmed`）。
  3. **M7 `CarryNineParams` 三分支组合相容性（表第 64 项）**：审查分支 A（三段成核 / 单段脱核 / 完整第三类破坏）× 分支 B（止于第 9 段 / 第 10 段强制进入段 / 延至下一次成核点）× 分支 C（可含首段 / 独立进入段）各组合下 `InterfaceLaws`、`CarryBounded` 与 `DeterministicRule` 的可满足性，标出内在矛盾组合，并给出 `#2296` 冻结建议默认值。
  4. **M15 一类点离枢阈与 `#2322` M17 接口边界（轴 `U-2`）**：明确第一类买卖点离开段 `c` 的 `DD`/`GG`（创新极值）条件应由 M15 形态学层硬锁，还是 M15 只锁出核（`< ZD` / `> ZG`）而将创新极值统一交由 `#2322` M17 `StrengthJudge` 承担（避免与 `beichi` 的 `Extreme` 条件重复或错位）。
- **产出与回传方式**：
  - 回传分支：`evidence/2320-fable-rulings`（孤立分支或基于 `origin/evidence/2320-fm10c-collision`，文件落 `evidence/2320-fable-rulings/RULINGS.md` + `SHA256SUMS`）
  - 核验命令：确认每条裁定引用的课行号与逐字引文均落于 `origin/pack/fm10c`（`citations.jsonl`）或显式标注 `[二级旁证]`，并在本 issue 评论回传回传分支 SHA、4 项明确裁决结论及是否修改参数化默认值。

## FM-10c 融合声明包与分离见证独立审阅 R1 记录（`VERDICT: BLOCK`）

- **待审本地提交**：
  - `decl/fm10c-core` @ `cd9b32d464`（17 文件，186 处引文逐字节 100% 命中 `pack/fm10c`，`lake build --wfail` 退出 0，OrbStack `#2312` 第 1 至 6 步全绿，第 7 步仅 984 条预期 `LOCK_UNLISTED`）
  - `audit/fm10c-collision` @ `b28be73b13`（`Fm10cSeparation.lean` 19 条内核 `decide` 定理，OrbStack `#2312` 7 步全绿）
- **独立审阅官 R1**：Anthropic `claude-opus-5-5-high`（独立于合稿作者 OpenAI `gpt-6.2-sol`）
- **R1 结论**：**`VERDICT: BLOCK`**。M0 至 M5 公共底座全数通过（纯 Mathlib `[LinearOrder P]`，`DecidableEq` 齐备，零 `dupNamespace`），W8/W9/W14/W17/W18/W19 已修实；但捕获 5 项阻断缺陷：
  - **B1**（`NoCap.lean` / `CarryNine.lean`）：`requireThird = false` 下未检查最大延伸与两核分离，会误截仍在延伸的中枢；
  - **B2**（`CarryNine.lean`）：九段延伸但三凸包不交时 `.coreBroken`/`.thirdEvent` 卡死无合法块尾；
  - **B3**（`Tower.lean`）：`CoarseDirPolicy` 落为逐塔自由字段，破坏 `#2318` 结论二（切点表判同须决定合法性），应提升为类型或规则参数；
  - **B4**（`Fm10cSeparation.lean`）：缺 6 项高危必入分离见证（`W9b`/`W10b`/`W11c`/`W11d`/`W17b`/`W20a`）及高危组 `W14`；
  - **B5**（`CarryNine.lean`）：`RestartPolicy.entryAfterCarry` 在连续第 3 次进位时失效（30 段见证得 `[19,28)` 而非 `[19,29)`）。

已派工位定点返修 B1 至 B5 及非阻断项并补齐 `decide` 回归，修后派全新 R2 独立审阅官复核。

## FM-10c 融合声明包与分离见证独立复审 R2 记录（仅余 1 项 `R2-B1`）

- **待审本地提交**：`decl/fm10c-core` @ `d71ddd51b4`，`audit/fm10c-collision` @ `8b48a38d86`（30 条内核分离定理，OrbStack `#2312` 七步全绿）
- **独立复审官 R2**：Anthropic `claude-opus-5-5-high`（全新独立会话）
- **R2 闭环情况**：R1 全部 5 项阻断（B1 至 B5）与 7 项非阻断均已修实，6 条硬门中 5 条已通过（M0 至 M5 底座、未定项参数化、30 条分离见证、181/181 逐字节引文含 NBSP、Lean 4.36.0 与 `#2312` 规范）；仅捕获 1 项 B1 修法带出的单点阻断 **R2-B1**（跳空离开回抽回核且后枢核重叠时，`noCapRule` 与 `carryNineRule (.thirdEvent)` 仅查 `z.stop - 1`/`z.stop` 导致后续真三买无法闭合）。

已派工位按 `#799` 通则推广同一破坏扫描判据进行 R3 精准收口并补 `decide` 回归，修后派全新 R3 独立复审封板。

独立非作者 R5 终审通过（Anthropic `claude-opus-5-5-high`，全新会话），两分支已推送至远端：

- **结论**：`VERDICT: PASS`（`decl/fm10c-core` R5 通过；`audit/fm10c-collision` R3 已通过且零改动）
- **远端分支与提交**：
  - `origin/decl/fm10c-core` @ `8c5ad6a215b41d6a905f02691964c947438637b8`
  - `origin/audit/fm10c-collision` @ `c045918f95cf78e2948ce1ef71c52627573eb32c`
- **关键核验结果**：
  - R4-B1 构造级闭环：`firstOnlineBreakOrExpand?` 沿前缀 `t = 0..xs.length` 按证据完成时刻取首个命中，对任意前缀延拓 `xs ⊑ ys` 保 `stable`、唯一块尾且符合 `#799`/`#804`；`r4b1`、`b1Return 22`、`DeterministicBlocks [0,3]` 与既有全套回归 3.18 秒全部通过（exit 0）。
  - 范围与引文：相对 R4 仅改 `CarryNine.lean` 与 `NoCap.lean`（M0 至 M5 与 `Signal/` 零改动）；逐字节引文核验直接绑定 `head=8c5ad6a215b41d6a905f02691964c947438637b8`，177/177 `bad=0`，三处 `U+00A0` 完好（R4-N1 闭环）。
  - OrbStack Ubuntu `#2312` 门禁：`decl/fm10c-core` 第 1 至 6 步全 `GREEN`，第 7 步仅预期 1000 条 `LOCK_UNLISTED`（其他红项 0）；`audit/fm10c-collision` 7 步全 `GREEN`（exit 0）。
- **已登记的非阻断项（留待 `#2296` 冻结前收口）**：
  - `R5-N1`：后续外部回归日志回显脚本 SHA-256、被测提交与命令。
  - `R5-N2`：`carryClass` 的 `.thirdEvent` 档走离线扫描（切点单调一致，仅扩展标志按全长判定），在 `#2296` M7 深审清单登记并在文档串补注。

本票保留 `open` 与 `needs-fable` 标签，继续等待定时 `claude-fable-5-2` 波次对 `U-1` 至 `U-4` 四项深层数学裁定返回 `evidence/2320-fable-rulings`。下游 `#2321`（FM-10d）即基于已通过的 `decl/fm10c-core` @ `8c5ad6a215` 启动盲写双形式化。
## FM-10c `needs-fable` 四项深层数学裁定完成并入库（`claude-fable-5-2` / `high`）

定时单波次调度已执行完毕，裁定正文与校验和已通过独立复核并推送远端，供 Mac 主控直接拉取接力（`git fetch origin evidence/2320-fable-rulings`）：

### 一、远端分支与核验锚点

- **远端分支与提交**：`origin/evidence/2320-fable-rulings` @ `a7d769b328f57665d87c38ca66f4930b87511f2a`（父提交：`origin/evidence/2320-fm10c-collision` @ `8f07a67b93956cabd65c33ac93e131e8555bf985`）
- **新增文件**（仅 2 个，权限 `0644`）：
  - `evidence/2320-fable-rulings/RULINGS.md`（474 行）
  - `evidence/2320-fable-rulings/SHA256SUMS`：`112a786ba40460d29bd602466fe2083c90736ddf8e50963e252d0f6b5249f2ae  RULINGS.md`（`sha256sum -c` 通过）
- **独立引文机检复核**（对照 `origin/pack/fm10c` @ `951a22fb28d0bbc682653b96aee7bc7ed7ded901` 的 `pack/fm10c/citations.jsonl`）：
  - 全文课行号引用 115 处，去重 38 个（Tier 1 正文区硬证据 34 个；Tier 2 二级旁证 4 个：`018:36`、`066:186`、`069:423`、`095:86`），未知课行号 `0`；
  - 所有 Tier 2 均显式标注 `[二级旁证]` 且仅用于「背景旁证」行，硬证据行 Tier 2 泄漏 `0`；
  - 第七节引文清单 44 条记录（Tier 1 40 条 + Tier 2 4 条）与 `citations.jsonl` 逐字节核对 `44/44` 通过（偏差 `0`）。

### 二、四项裁定结论摘要

1. **M6 高阶方向交替律（轴 `U-1`）**：
   - 深度 $\ge 1$ 采用宽松 `List (Seg P)`，不引入归并段、虚拟连接段或奇偶接口律。
   - 只要接受非末尾偶数长度完成块，任何保序不变的方向档均无法保证上级序列严格交替（给出 9 段显式反例）；替代不变量为「衔接交替律」（前块收笔方向与后块起笔方向恒相反）。
   - 上级中枢成核不读取方向；M9 无方向交替律，`classifyTrend` 不变。
2. **M6 `IsCanonical` 局部贪心 vs 全局结合律回溯（对撞表第 62 项）**：
   - 局部确定性（含 `#2318` 起点定终点与 `Confirmed` 前缀稳定）与跨级别结合律优先在同一单层切分谓词中不可兼得（给出 14 段显式反例：共同前缀 10 段，两条延拓分别迫使首切点为 3 与 5，所需展望可拉至任意长）。
   - 单层内九段升级优先至多需 8 段展望，可留在局部层；裁定分层为 `IsCanonical := IsLocalCanonical` 承载确认语义，`IsGlobalCanonical pref` 仅产出跨级重组视图。
3. **M7 `CarryNineParams` 三分支 18 组相容性矩阵（对撞表第 64 项）**：
   - 完整给出 18 组（分支 A × 分支 B × 分支 C）相容性矩阵与显式有限反例；**无一组无条件满足全部三律**。
   - 剔除「延至下一次成核点」全部 6 组（块内延伸与确认展望均无界）；剔除「第 10 段强制进入段」（冗余或导致同一起点双终点）；「完整第三类破坏」在折线上与「单段脱核」逐点等价，在含跳空序列上会永久卡死；「独立进入段」在进入段触核时块内延伸可达 10 段（需绑定 `K = 10`）。
   - 推荐默认落地为单段脱核（`coreBroken`）+ 止于第 9 段（`afterNine`）+ 可含首段并带前导搜索（`mayIncludeFirst`），并补「满九必截、三凸包不交记普通块」封顶条款。
4. **M15 一类点离枢阈与 `#2322` M17 接口边界（轴 `U-2`）**：
   - M15 形态学层仅锁严格出核（`< ZD` / `> ZG`），创新极值（`DD`/`GG`）统一归 `#2322` M17 `StrengthJudge` 承担。
   - 核心理由：`W8` 修复后连续离开段本身可为中枢覆盖末段，「`c` 破 `DD`」会随覆盖取法出现自指翻转；文内给出 M15 六条结构条件与四条不重复接口契约。

### 三、面向 `#2296` 的参数化默认值修改建议

| 项 | 推荐默认 | 是否建议修改 |
|---|---|---|
| `CoarseDirPolicy` | 首段档（规则级参数） | 默认不改；可选档收窄为仅首段档 |
| 合稿 `Center` | 上级层不要求覆盖段方向交替 | **要改**（蓝图沿用了乙方 `alternating` 字段；既定见证真值不变） |
| `IsCanonical` | 局部版（`IsLocalCanonical`） | **要改**：取消「局部或全局留待冻结」，`pref` 只读切点表 |
| M7 分支 A | 单段脱核（`coreBroken`） | **要改**：三态减两态，第三类破坏改作 `confirmed` 判据 |
| M7 分支 B | 止于第 9 段（`afterNine`） | **要改**：删除另两档 |
| M7 分支 C | 可含首段并带前导搜索（`mayIncludeFirst`） | 默认定此档；若保留独立进入段须绑定 `K = 10` |
| `CarryBounded` | `K = 9`（按块内连续延伸） | **要改**：补封顶条款（满九必截，三凸包不交时记普通块） |
| 一类点离枢阈 | 核边界，严格（`< ZD` / `> ZG`） | **要改**：移除显式开关选项 |
| `StrengthJudge` 签名 | 沿用 `W17` 既定 | 不改 |

### 四、声明边界与接力提示

- 文中反例经一次性 Python 小模型核验（含随机旁证：折线九段延伸 43,681 处零反例，单段脱核与完整第三类破坏 145,527 处一致），尚未经 Lean 内核机检。
- 矩阵按 `RULINGS.md` 0.3 节固定参考语义只覆盖九段进位，未重审途径二（含 `requireThird = false` 边界）。
- 新增封顶条款与九段升级块压为单上级段相对 `[043:44]`/`[057:42]` 的字面残留张力已在文内登记，待 `#2296` 冻结前拍板；裁定四契约尚未对照 `#2322` 现稿。
- 供 Mac 主控（接力 `origin/decl/fm10c-core` @ `8c5ad6a215b41d6a905f02691964c947438637b8` 与下游 `#2296`/`#2322`）拉取：`origin/evidence/2320-fable-rulings` @ `a7d769b328f57665d87c38ca66f4930b87511f2a`。本波次 `needs-fable` 目标已完成，移除 `needs-fable` 标签并结束本波次调度。

FM-10c（`decl/fm10c-core`）已完成 Fable 5.2 四裁定（`origin/evidence/2320-fable-rulings` @ `a7d769b328`）与 `#2322` K-1 对齐，并通过跨家族独立复审 R2 `VERDICT: PASS`。

- **远端落地提交**：`origin/decl/fm10c-core` @ `dd0266900ffc9e1fcb3551f6ba79dac1908173e5`（R1 `a7c521d513` -> R2 `dd0266900f`）。
- **独立复审记录**：
  - R1（`fm10c-fable-review-r1`，`claude-opus-5-5-high`）：放行硬门 1/2/4/5 与默认档 A2·B1·C1，检出单一阻断 `F1`（A1 `seeded` 对照档封顶提分违背反例 2 `[0,3,6,9]`）及加固项 `F2`/`F5`/`F6` 与 4 条核内 `decide` 待办。
  - R2（`fm10c-fable-review-r2`，`claude-opus-5-5-high`，全新会话）：`VERDICT: PASS`（`F1` 彻底闭合，`F2`/`F5`/`F6` 及 4 条核内 `decide` 全部验证通过，R1 仅反例 2 失败、R2 全绿）。
- **门禁与证据核验**：
  - 只读沙箱 `lake build --wfail`：exit 0，17 个 `Chan/Defs/**/*.lean` 全部通过，M0–M4 零改动，Mathlib 零重编，共享缓存 mtime 保持 `2026-11-24 10:47:24`。
  - 回归脚本独立复算 SHA-256：`475d883afcf6e559507c43822f822dc550b887a8f169f968b08073b736955b7a`（与 `regression-fable-r2.log` 逐字节一致），exit 0。
  - 逐字引文核验：17 文件 178 处匹配，`bad=0`，3 处 `U+00A0` 保留。
  - OrbStack Linux `#2312` 7 步门禁：第 1–6 步全 GREEN，第 7 步仅预期 `LOCK_UNLISTED=994`（较 R1 增 5 条，对应 `IsGlobalCanonicalBy`、`closingAtBase` 与 `ofTowerStage?` 辅助证明项），`other_reds=0`。
- **登记留待 `#2296` 冻结前确认的非阻断项（不阻断本步）**：
  - `F2` 残留（P2）：深度 ≥ 1 直接构造 `Decomposition` 仍可自由提供 `closingDir?`（深度 0 已由 `closingAtBase` 锁死）。
  - `F3`（P2）：`Points.lean` 连接段开笔方向与离开段收笔方向在深度 ≥ 1 的对称性锚定。
  - `F4`（P2）：A3 `confirmed` 在普通块上的途径二无界前看限制。
  - `F7`（P3）：`oscillationPoint` 在深度 ≥ 1 的开笔与收笔方向口径。
