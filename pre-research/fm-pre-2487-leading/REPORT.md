# 票 #2487 研究报告：首三段不成核时前导段的处理

## 零、研究环境与基线信息

- 研究目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-2487-leading/`
- 主干基线提交：`76b852ba9d1aff378247fbde25e6d690de0356e9`（`origin/main`，已含 `#2515` 的 `cleanSplitRule` 声明与证明）
- Lean 工具链：`leanprover/lean4:v4.36.0`（只读挂载 `/Volumes/AgentStorage/fm/lake/infra-2312-b-env-gates-2428b08ce810d112/packages`）
- 基线完整性：`formal_math/` 下 74 个主干文件在开工前记录于 `baseline-before.sha256`，研究仅在新增目录 `formal_math/ChanExplore/Leading2487/` 内编写，未改动任何主干文件。
- 编译选项：全部研究模块启用 `-D autoImplicit=false -D relaxedAutoImplicit=false -D linter.unusedVariables=true -D warningAsError=true`，禁止 `sorry`、`admit`、`native_decide` 与新增 `axiom`。

---

## 一、候选读法入 Lean 与 `1, 0, 3, 2, 3` 内核求值

### 1.1 票面例子 `1, 0, 3, 2, 3` 在主干类型下的确切输入

模块：`ChanExplore.Leading2487.Defs`。

价格折线点列 `[1, 0, 3, 2, 3]` 共有 5 个点，在主干类型 `Chan.Defs.Alt.Zigzag Nat` 下构造为 `ChanExplore.Leading2487.b10323`（底层段列 `xs10323`，交替序列 `alt10323`），包含 4 个段：

| 段序号 | 方向 `dir` | 价格闭区间 `range` | 入口价 `entry` | 出口价 `exit` | 来源 `source` |
|---:|---|---|---:|---:|---|
| 0 | `.down` | `[0, 1]` | 1 | 0 | `Span 0 0` |
| 1 | `.up` | `[0, 3]` | 0 | 3 | `Span 1 1` |
| 2 | `.down` | `[2, 3]` | 3 | 2 | `Span 2 2` |
| 3 | `.up` | `[2, 3]` | 2 | 3 | `Span 3 3` |

内核定理 `ChanExplore.Leading2487.b10323_structure_and_seeds`（`decide +kernel`）已验证完整陈述：

```lean
theorem ChanExplore.Leading2487.b10323_structure_and_seeds :
    b10323.val.items.length = 4 ∧
    (b10323.val.items.map fun s => (s.dir, s.range.lo, s.range.hi, s.entry, s.exit)) =
      [(.down, 0, 1, 1, 0), (.up, 0, 3, 0, 3), (.down, 2, 3, 3, 2), (.up, 2, 3, 2, 3)] ∧
    TrueJoined b10323.val.items ∧
    CanSeedCenter b10323.val.items 0 = false ∧
    Center.window? b10323.val.items 0 3 = none ∧
    CanSeedCenter b10323.val.items 1 = true ∧
    (Center.window? b10323.val.items 1 4).map (fun z => (z.core.lo, z.core.hi)) = some (2, 3) ∧
    firstSeedFrom b10323.val.items 0 = some 1
```

该例同时满足严格方向交替（`AltSeq`）、折线端点共端（`Zigzag`）与真实端价共端（`TrueJoined`）。起点 0 的前三段区间 `[0, 1]`、`[0, 3]`、`[2, 3]` 的最大下沿 `2` 严格大于最小上沿 `1`，故 `Center.window?` 为 `none`；起点 1 的三段区间 `[0, 3]`、`[2, 3]`、`[2, 3]` 的公共交为严格非退化区间 `[2, 3]`（`2 < 3`，不依赖端点取等口径），故 `firstSeedFrom` 为 `some 1`。

### 1.2 三大候选族及其全部形式化变体清单

模块：`ChanExplore.Leading2487.Defs`。其中 `D := carryNineRule CarryNineParams.default`。

| 编号 | Lean 名称 | 读法归属与规则语义 | 成核窗口 / 前导处理方式 | 在 `b10323`（`d = 0`）上的规范塔切点与求值 |
|---|---|---|---|---|
| **A0** | `ruleA0`（即主干 `sameLevelRule`） | 现行同级别规则：`k < d` 委派 `sub`，`k = d` 仅当 `j = i + 3` 且 `[i, i + 3)` 成核时给 `some 0` 并确认，`k > d` 停 | 锚死起点 `i`，首三段不成核则不出块 | `ends(0) = []`，`ends(1) = [(4, 0)]`；新规范唯一空塔 `[]` |
| **A1** | `ruleA1` | 全层锚死不延伸对照：任意层 `k` 均仅 `[i, i + 3)` 成核时出块 `[i, i + 3)` | 全层锚死起点 `i`，不设 `atDepth` 天花板 | 新规范唯一空塔 `[]` |
| **B1** | `ruleB1` | 吸收前导（最早首核单一合法尾）：`k = d` 求 `s = firstSeedFrom xs i`，仅 `j = s + 3` 合法并确认 | 吸收 `[i, s)` 并入块 `[i, s + 3)`；成核窗取最早三段 `[s, s + 3)` | `ends(0) = [(4, 0)]`；规范塔 `[[0, 4]]` |
| **B2** | `ruleB2` | 吸收前导（尾三段成核多候选举优版）：`k = d` 允许所有 `i + 3 ≤ j ≤ len` 且 `[j - 3, j)` 成核的块；最早首核 `s + 3` 得 `some 1` 并确认，其余得 `some 0` 不确认 | 规范选择仍取最早首核 `[i, s + 3)`；合法分解空间 `ValidDecomp` 允许吸收更长前缀至更晚尾核 `[j - 3, j)` | `ends(0) = [(4, 1)]`；规范塔 `[[0, 4]]` |
| **B3** | `ruleB3` | 吸收前导（至多吸收 1 段前导版）：`k = d` 先查 `[i, i + 3)` 成核取 `i + 3`，否则查 `[i + 1, i + 4)` 成核取 `i + 4`，否则不出块 | 仅允许吸收 0 段或 1 段前导，成核窗取 `[i, i + 3)` 或 `[i + 1, i + 4)` | `ends(0) = [(4, 0)]`；规范塔 `[[0, 4]]` |
| **B4** | `ruleB4` | 全层最早首核吸收版：任意层 `k` 均按 B1 吸收前导不延伸 | 全层吸收前导，用于多级升层对照 | 规范塔 `[[0, 4]]` |
| **C1a** | `ruleC1a` | 逐格跳过版（`BlockRule` 直译 `operation.rs:92-99` 口径 S）：`k = d` 时若 `[i, i + 3)` 成核切 `i + 3`，否则若 `i + 3 ≤ len` 切 `[i, i + 1)` 并确认 | 前导段逐段切为长 1 块 `[i, i + 1)`，中枢切为 `[s, s + 3)` | `ends(0) = [(1, 0)]`，`ends(1) = [(4, 0)]`；规范塔 `[[0, 1, 4]]` |
| **C1b** | `ruleC1b` | 整段前导合并跳过版：`k = d` 先求 `s = firstSeedFrom xs i`；若 `s = i` 切 `[i, i + 3)`，若 `i < s` 将整段前导切为一块 `[i, s)`，无首核则不切 | 整个不成核前导 `[i, s)` 记为单块，中枢记为 `[s, s + 3)`；无中枢时不切前导 | `ends(0) = [(1, 0)]`，`ends(1) = [(4, 0)]`；规范塔 `[[0, 1, 4]]` |
| **C1c** | `ruleC1c` | 无余量逐格跳过版：`k = d` 时成核切 `i + 3`，否则只要 `i < len` 就切 `[i, i + 1)` 并确认 | 缺少 `i + 3 ≤ len` 或首核门控，尾部单段也立切 | 规范塔 `[[0, 1, 4]]` |
| **C1aAll** | `ruleC1aAll` | C1a 的全层无天花板版（任意层均按 C1a 执行） | 用于检验多级升层终止性与上层性质 | 规范塔 `[[0, 1, 4]]` |
| **C1bAll** | `ruleC1bAll` | C1b 的全层无天花板版（任意层均按 C1b 执行） | 用于检验多级升层终止性与上层性质 | 规范塔 `[[0, 1, 4]]` |
| **C1cAll** | `ruleC1cAll` | C1c 的全层无天花板版（任意层均按 C1c 执行） | 用于给出无有限规范塔的内核反例 | 见第二节（全层无有限规范塔） |
| **C3** | `opScanWindows` / `opScanTagged` | 原生非 `BlockRule` 横向口径 S 模型（脱离 `LevelTower` 的无间隙切点束缚，忠实复现 `operation.rs:84-100`） | 仅输出成核三段窗口（允许间隙），或输出 `.link` 与 `.center` 双标签流 | `opScanWindows = [(1, 4)]`；`opScanTagged = [.link 0, .center 1 4]` |

上述全部求值由内核定理 `ChanExplore.Leading2487.all_candidates_eval_on_b10323`（`decide +kernel`）统一核实。

---

## 二、结构性质（待第二节 `Laws.lean` 编毕写入）

---

## 三、原文判例四步核对与旧线先例旁证

### 3.1 博文正本四课核对范围与结论

硬证据仅取博文正本 `docs/chanlun/text/blog/` 中的第 17、18、20、38 课（未采用编纂版或思维导图）。核对脚本 `scripts/check_quotes.py` 已对四课全部正文行与承重行执行四步核对（① 行号未漂、② 逐字无删改、③ 位于 `↑正文` 正文界之前且非行首编注、④ 逐字避开行内编注），完整核对记录见 `logs/quotes-check.log`。

| 课文 | 正文界行号 | 已查范围 | 是否找到首三段不成核的可数字化具体走势 | 关键正文事实（均经四步核对） |
|---|---:|---|---|---|
| `017-第17课.md` | `:98` | 正文全部 1 至 97 行；界后关键词检索 | **未找到** | `:38` 给出中枢定义；`:50` 断言任何图形上的「向上+向下+向上」或「向下+向上+向下」都必然产生某一级别中枢（未讨论类似 `1, 0, 3, 2` 共端交替三段区间无交的情形）；`:52` 基本原理二；`:56`、`:58` 分解定理一、二；`:78`、`:82` 举驰宏锌锗（2004-06-02 至 2005-07-27 等）与 580991（2006-10-23 至 12-13）两例，仅给日期、定性标签与外链图，无具体点位数字序列。 |
| `018-第18课.md` | `:68` | 正文全部 1 至 67 行；界后关键词检索 | **未找到** | `:24` 给出连续三段公式 `（max（a2,b2,c2），min（a1,b1,c1））`（该行后半句含行内编注 `(娇：盘整和趋势）`，引用时避开）；`:40` 盘整延伸；`:42` 提及 600519 与 2005 年大盘 30 分钟图，无点位数字序列；`:50` 中枢定理一（含行内注，避开）；`:64` 中枢破坏定理三。全文未讨论前三个连续次级别无重叠时前导段归属。 |
| `020-第20课.md` | `:94` | 正文全部 1 至 93 行；界后关键词检索 | **未找到** | `:16` 重申中枢由前三个连续次级别走势类型重叠确定；`:34` 举开盘封涨停与连续涨停及庄股同价位之定性例，不属首三段不成核后继成核走势；`:48`、`:52`、`:54` 将公式化简为 `[max（a2,c2），min（a1,c1）]`，未讨论 `max > min` 无重叠时的前导段归属；`:62` 提及工商银行 12 月 14 日等第三类买卖点（末尾含行内编注），无点位数字序列。 |
| `038-第38课.md` | `:44` | 正文全部 1 至 43 行；界后关键词检索 | **未找到** | `:18` 分解唯一性；`:20`、`:22`（后半句含括号异文三字 `（延伸成）`，不作取证依据）、`:24`、`:26`、`:28` 规定同级别分解在目标级别不定义中枢延伸、允许盘整加盘整、三段重合即成枢、满足结合律与唯一性；`:36` 机械化操作程式。全文无数字走势点位，未规定首三段不成核时前导段留白、吸收还是跳过。 |

**判法第一条结果**：在所查四课博文正本中，**未找到任何可数字化的首三段不成核走势判例**，亦未找到规定前导段归属的明文条款。因此，正文判例在当前四课范围内**不能淘汰 A、B、C 中的任何一个候选**。

### 3.2 旧线先例与旁证登记（不作新塔裁定，未修改生产代码）

1. **横向口径 S 先例**：`.chanlun/definitions/fenjie.md:18, 42` 与 `docs/adr/0011-operation-decomposition-layer.md` 指向 `rust/src/theta_v0/classifier/operation.rs:84-108` 的 `operation_decompose`。核心循环位于 `operation.rs:91-100`：`while i + 2 < units.len()`，若 `build(&units[i], &units[i + 1], &units[i + 2])` 返回 `Some(c)` 则记录中枢并记窗口 `(i, i + 2)` 后 `i += 3`，否则 `i += 1`（该单元不进任何中枢，注释称为「趋势连接段的构成件」）。这是候选 C（具体对应 C1a 与 C3）的旧线横向先例。
2. **纵向构造塔扫描与行号出入登记**：`.chanlun/definitions/fenjie.md:41` 曾将 `rust/src/theta_v0/classifier/recursive_tower.rs` 的扫描行号记为 `:792-797, :821-857`，但在当前主干基线 `76b852ba9d` 中，实际扫描函数 `detect_centers_windowed_resume` 的循环位于 `rust/src/theta_v0/classifier/recursive_tower.rs:521-591`（`while i + 2 < units.len()` 在 `:521`，`None => { i += 1; }` 在 `:588-590`）。与 `formal_math` 的 `carryNineRule` / `cleanSplitRule` / `noCapRule`（用 `firstSeedFrom` 把前导段并入块）不同，旧 Rust 构造塔在 `None` 分支同样是 `i += 1` 跳过前导单元、不将其并入 `centers` 的窗口 `(i, j - 1)`。此处仅作旁证出入登记，不对 `rust/` 作任何改动。
