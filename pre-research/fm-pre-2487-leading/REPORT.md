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

## 二、结构性质

本节全部定理位于 `ChanExplore.Leading2487.LawsCore`、`ChanExplore.Leading2487.LawsAB`、`ChanExplore.Leading2487.LawsC`。

### 2.1 四条贯通全篇的一般定理

1. **C 读法与 `LawSeeded` 的一般不相容定理**（`ChanExplore.Leading2487.skip_nonseeded_lead_incompatible_with_LawSeeded`）：
```lean
theorem ChanExplore.Leading2487.skip_nonseeded_lead_incompatible_with_LawSeeded
    (r : BlockRule.{u}) (hseed : LawSeeded r)
    (k : Nat) (xs : List (Seg P)) (past : List Nat) {i s j : Nat}
    (hno : ∀ n, i ≤ n → n + 3 ≤ s → CanSeedCenter xs n = false)
    (hjs : j ≤ s) :
    r.rank k xs past i j = none
```
推论 `ChanExplore.Leading2487.no_InterfaceLaws_rule_splits_b10323_lead` 证得：不存在任何满足五项 `InterfaceLaws`（甚至仅满足 `LawSeeded`）的块规则 `r` 在 `b10323` 上产出第 0 层切点行为 `[0, 1, 4]` 的合法塔；`ChanExplore.Leading2487.anchoredZero_rejects_unanchored_1_4` 证得：现行 `LevelTower.anchored` 约束直接排除 `[1, 4]` 作为切点行。换言之，在现行「锚定 0 的无间隙块切分加 `LawSeeded`」框架下，C 读法无法写成满足接口律的 `BlockRule`，这是一个结构性不可能性结论，而不只是某一种写法疏漏。

2. **通用非空性充要刻画**（`ChanExplore.Leading2487.localCanonical_nonempty_iff_ends0`）：
```lean
theorem ChanExplore.Leading2487.localCanonical_nonempty_iff_ends0 {r : BlockRule.{u}}
    {dir : CoarseDirPolicy} {base : AltSeq P} (t : LocalCanonicalDecomp r dir base) :
    t.val.cuts ≠ [] ↔ r.ends 0 base.items [] 0 ≠ []
```

3. **共端折线连续无核不可能定理**（`ChanExplore.Leading2487.zigzag_seed_or_next_seed` 与 `zigzag_firstSeedFrom_le_succ`）：
```lean
theorem ChanExplore.Leading2487.zigzag_seed_or_next_seed (z : Zigzag P) {i : Nat}
    (hi : i + 4 ≤ z.val.items.length) :
    CanSeedCenter z.val.items i = true ∨ CanSeedCenter z.val.items (i + 1) = true

theorem ChanExplore.Leading2487.zigzag_firstSeedFrom_le_succ (z : Zigzag P) {i s : Nat}
    (h : firstSeedFrom z.val.items i = some s) : s = i ∨ s = i + 1
```
该定理表明：在任意严格交替共端折线 `Zigzag` 上，前导不成核段至多只有 1 段；而在允许跳空的非共端 `AltSeq` 上，前导不成核段可以任意长。

4. **一般缩长与停层存在唯一定理**（`ChanExplore.Leading2487.localCanonical_exists_unique_of_shrink`）：不依赖 `MinThree`，仅凭 `DeterministicRule` 加「非空行走严格缩短上层段数或下一层停层」即保证新规范塔存在且切点唯一。

### 2.2 全候选结构性质汇总表

下表中 `d = 0` 表示目标深度 0（不调用子规则，对任意 `sub` 无条件成立）；正深度 `d > 0` 的 A0、B1、B2、B3、C1a、C1b 以委托子规则 `sub` 满足对应前置性质为前提。

| 候选 | `DeterministicRule` | `MinThree` | `LawContracts` | `LawSeeded` | `LawOrderInvariant` | `LawMirrorInvariant` | `LawStable` | 总 `InterfaceLaws` | 新规范存在与切点唯一 | 非空性充要条件（`d = 0` 或全层） | 空塔 / 非空见证 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| **A0** (`sameLevelRule`) | 主干 `sameLevel_zero_det` / `sameLevel_det` | 主干 `sameLevel_zero_minThree` / `sameLevel_minThree` | 主干 `sameLevel_contracts` | 主干 `sameLevel_seeded` | 主干 `sameLevel_orderInvariant` | 主干 `sameLevel_mirrorInvariant` | 主干 `sameLevel_stable` | 主干 `sameLevel_zero_interfaceLaws` / `sameLevel_interfaceLaws` | 主干 `localCanonical_sameLevel_zero_unique` / `localCanonical_sameLevel_unique` | `CanSeedCenter base.items 0 = true`（`ruleA0_zero_nonempty_iff`） | 空：`altNoSeed3`（及 `b10323`）；非空：`altSeed3` (`[[0, 3]]`) |
| **A1** (`ruleA1`) | `ruleA1_det` | `ruleA1_minThree` | `ruleA1_contracts` | `ruleA1_seeded` | `ruleA1_orderInvariant` | `ruleA1_mirrorInvariant` | `ruleA1_stable` | `ruleA1_interfaceLaws` | `ruleA1_localCanonical_unique` | `CanSeedCenter base.items 0 = true`（`ruleA1_nonempty_iff`） | 空：`altNoSeed3`（及 `b10323`）；非空：`altSeed3` (`[[0, 3]]`) |
| **B1** (`ruleB1`) | `ruleB1_zero_det` / `ruleB1_det` | `ruleB1_zero_minThree` / `ruleB1_minThree` | `ruleB1_contracts` | `ruleB1_seeded` | `ruleB1_orderInvariant` | `ruleB1_mirrorInvariant` | `ruleB1_stable` | `ruleB1_zero_interfaceLaws` / `ruleB1_interfaceLaws` | `ruleB1_zero_localCanonical_unique` / `ruleB1_localCanonical_unique` | 一般：`(firstSeedFrom base.items 0).isSome = true`（`ruleB1_zero_nonempty_iff`）；`Zigzag`：`4 ≤ len ∨ (len = 3 ∧ CanSeed 0)`（`ruleB1_zero_nonempty_zigzag_iff`）；另证 `ruleB1_zero_carryBounded3` | 空：`altNoSeed3`；非空：`altSeed3` (`[[0, 3]]`) 及 `b10323` (`[[0, 4]]`) |
| **B2** (`ruleB2`) | `ruleB2_zero_det` / `ruleB2_det` | `ruleB2_zero_minThree` / `ruleB2_minThree` | `ruleB2_contracts` | `ruleB2_seeded` | `ruleB2_orderInvariant` | `ruleB2_mirrorInvariant` | `ruleB2_stable` | `ruleB2_zero_interfaceLaws` / `ruleB2_interfaceLaws` | `ruleB2_zero_localCanonical_unique` / `ruleB2_localCanonical_unique` | `(firstSeedFrom base.items 0).isSome = true`（`ruleB2_zero_nonempty_iff`） | 空：`altNoSeed3`；非空：`altSeed3` (`[[0, 3]]`) 及 `b10323` (`[[0, 4]]`) |
| **B3** (`ruleB3`) | `ruleB3_zero_det` / `ruleB3_det` | `ruleB3_zero_minThree` / `ruleB3_minThree` | `ruleB3_contracts` | `ruleB3_seeded` | `ruleB3_orderInvariant` | `ruleB3_mirrorInvariant` | `ruleB3_stable` | `ruleB3_zero_interfaceLaws` / `ruleB3_interfaceLaws` | `ruleB3_zero_localCanonical_unique` / `ruleB3_localCanonical_unique` | 一般：`CanSeed 0 ∨ CanSeed 1`（`ruleB3_zero_nonempty_iff`）；`Zigzag`：`4 ≤ len ∨ (len = 3 ∧ CanSeed 0)`（`ruleB3_zero_nonempty_zigzag_iff`） | 空：`altNoSeed3`；非空：`altSeed3` (`[[0, 3]]`) 及 `b10323` (`[[0, 4]]`) |
| **B4** (`ruleB4`) | `ruleB4_det` | `ruleB4_minThree` | `ruleB4_contracts` | `ruleB4_seeded` | `ruleB4_orderInvariant` | `ruleB4_mirrorInvariant` | `ruleB4_stable` | `ruleB4_interfaceLaws` | `ruleB4_localCanonical_unique` | `(firstSeedFrom base.items 0).isSome = true`（`ruleB4_nonempty_iff`）；`Zigzag` 同 B1（`ruleB4_nonempty_zigzag_iff`） | 空：`altNoSeed3`；非空：`altSeed3` (`[[0, 3]]`) 及 `b10323` (`[[0, 4]]`) |
| **C1a** (`ruleC1a`) | `ruleC1a_zero_det` / `ruleC1a_det` | **反例** `ruleC1a_not_minThree` | `ruleC1a_contracts` | **反例** `ruleC1a_not_seeded` | `ruleC1a_orderInvariant` | `ruleC1a_mirrorInvariant` | `ruleC1a_stable` | **反例** `ruleC1a_not_interfaceLaws` | `ruleC1a_zero_localCanonical_unique` / `ruleC1a_localCanonical_unique` | `3 ≤ base.items.length`（`ruleC1a_zero_nonempty_iff`） | 空：`altLen2`；非空：`b10323` (`[[0, 1, 4]]`) |
| **C1b** (`ruleC1b`) | `ruleC1b_zero_det` / `ruleC1b_det` | **反例** `ruleC1b_not_minThree` | `ruleC1b_contracts` | **反例** `ruleC1b_not_seeded` | `ruleC1b_orderInvariant` | `ruleC1b_mirrorInvariant` | `ruleC1b_stable` | **反例** `ruleC1b_not_interfaceLaws` | `ruleC1b_zero_localCanonical_unique` / `ruleC1b_localCanonical_unique` | `(firstSeedFrom base.items 0).isSome = true`（`ruleC1b_zero_nonempty_iff`） | 空：`altNoSeed3`；非空：`b10323` (`[[0, 1, 4]]`) |
| **C1c** (`ruleC1c`) | `ruleC1c_zero_det` / `ruleC1c_det` | **反例** `ruleC1c_not_minThree` | `ruleC1c_contracts` | **反例** `ruleC1c_not_seeded` | `ruleC1c_orderInvariant` | `ruleC1c_mirrorInvariant` | **反例** `ruleC1c_not_stable` | **反例** `ruleC1c_not_interfaceLaws` | `d = 0`：`ruleC1c_zero_localCanonical_unique` | `1 ≤ base.items.length`（`ruleC1c_zero_nonempty_iff`） | 空：`altEmpty`；非空：`altLen1` (`[[0, 1]]`) |
| **C1aAll** (`ruleC1aAll`) | `ruleC1aAll_det` | **反例** `ruleC1aAll_not_minThree` | 同 C1a 目标层逻辑 | **反例** `ruleC1aAll_not_seeded` | 同 C1a | 同 C1a | 同 C1a | **反例** `ruleC1aAll_not_interfaceLaws` | `ruleC1aAll_localCanonical_unique`（严格缩长 `i + tail.length + 2 ≤ len`） | `3 ≤ base.items.length`（`ruleC1aAll_nonempty_iff`） | 空：`altLen2`；非空：`b10323` (`[[0, 1, 4]]`) |
| **C1bAll** (`ruleC1bAll`) | `ruleC1bAll_det` | **反例** `ruleC1bAll_not_minThree` | 同 C1b 目标层逻辑 | **反例** `ruleC1bAll_not_seeded` | 同 C1b | 同 C1b | 同 C1b | **反例** `ruleC1bAll_not_interfaceLaws` | `ruleC1bAll_localCanonical_unique`（严格缩长 `i + 2 * tail.length ≤ len`） | `(firstSeedFrom base.items 0).isSome = true`（`ruleC1bAll_nonempty_iff`） | 空：`altNoSeed3`；非空：`b10323` (`[[0, 1, 4]]`) |
| **C1cAll** (`ruleC1cAll`) | `ruleC1cAll_det` | **反例** `ruleC1cAll_not_minThree` | 同 C1c 目标层逻辑 | **反例** `ruleC1cAll_not_seeded` | 同 C1c | 同 C1c | **反例** `ruleC1cAll_not_stable` | **反例**（违反 `LawSeeded` 与 `LawStable`） | **反例** `ruleC1cAll_no_localCanonical_on_len1`（长度为 1 的 `altLen1` 上无有限深度规范塔） | 仅空列有空塔，非空列无有限规范塔 | 空：`altEmpty`；非空塔不存在（`altLen1` 证伪） |

空塔与非空塔见证由内核定理 `ChanExplore.Leading2487.witnesses_empty_and_nonempty_AB` 与 `ChanExplore.Leading2487.witnesses_empty_and_nonempty_C` 统一核实。

**判法第二条小结**：
- 候选族 **A（A0、A1）** 与候选族 **B（B1、B2、B3、B4）** 全部通过 `DeterministicRule`、`MinThree`、五项 `InterfaceLaws` 及新规范下规范塔存在与切点唯一，均幸存。
- 候选族 **C** 写入 `BlockRule` 时，由一般不可能性定理 `skip_nonseeded_lead_incompatible_with_LawSeeded`，任何把不成核前导切为独立块的写法必然违反 `LawSeeded` 与 `MinThree`（故违反主干 `InterfaceLaws`）；若再省去余量门控（C1c），还会违反 `LawStable`，全层版 C1cAll 更在 1 段输入上失去有限规范塔。不过 C1a 与 C1b（含全层版 C1aAll、C1bAll）仍满足 `DeterministicRule`、`LawContracts`、`LawOrderInvariant`、`LawMirrorInvariant`、`LawStable` 与新规范存在唯一。若要保留 C 读法语义而不破坏主干接口律，需在 `LevelTower` 之外使用独立横向扫描模型（形式化 C3：`opScanWindows` / `opScanTagged`）。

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

---

## 四、一致域与最短分歧见证

本节全部定理与见证位于 `ChanExplore.Leading2487.Relations`。其中 `a0Stop xs` 定义为 A0 从起点 0 出发沿每次步进 3 直到首个不成核位置所得的终止位置（`a0StopAux xs 0`）。

### 4.1 候选两两一致域定理与最短分歧表（目标深度 `d = 0`）

以下「最小长度」均配有相应的长度下界定理与内核见证。

| 对照双方 | 一致域定理（全限定名与陈述） | 分歧长度下界定理 | 最短分歧见证（内核求值） |
|---|---|---|---|
| **A0 vs B1** | `ChanExplore.Leading2487.a0_eq_b1_zero_iff`：`tA.val.cuts = tB.val.cuts ↔ firstSeedFrom base.items (a0Stop base.items) = none`（充要条件） | `a0_eq_b1_zero_of_len_le_3`（`len ≤ 3` 恒相等） | **最小长度 4**（`b10323`，`Zigzag`）：A0 得 `[]`，B1 得 `[[0, 4]]` |
| **B1 vs B2** | 规范塔全称一致 `ChanExplore.Leading2487.b1_eq_b2_zero_all`：`t1.val.cuts = t2.val.cuts`（对全部 `AltSeq P` 恒成立） | `ValidDecomp` 层面下界 `b1_eq_b2_valid_of_len_le_3`（`len ≤ 3` 合法块集相同） | 规范塔永不分歧；`ValidDecomp` 层面**最小长度 4**（`altSeed4` 即 `0, 2, 1, 2, 1`，`Zigzag`）：切点 `[0, 4]` 在 B2 合法、在 B1 非法 |
| **B1 vs B3** | 共端折线全称一致 `ChanExplore.Leading2487.b1_eq_b3_zero_zigzag`（对全部 `Zigzag P` 恒相等） | 一般 `AltSeq` 下界 `b1_eq_b3_zero_of_len_le_4`（`len ≤ 4` 恒相等） | `Zigzag` 上永不分歧；一般 `AltSeq` **最小长度 5**（`altGap5`，跳空两段前导，`firstSeedFrom = some 2`）：B1 得 `[[0, 5]]`，B3 得 `[]` |
| **A0 vs C1a** | `ChanExplore.Leading2487.a0_eq_c1a_zero_iff`：`tA.val.cuts = tC.val.cuts ↔ base.items.length < a0Stop base.items + 3`（充要条件） | `a0_eq_c1a_zero_of_len_le_2`（`len ≤ 2` 恒相等） | **最小长度 3**（`altNoSeed3` 即 `1, 0, 3, 2`，`Zigzag`）：A0 得 `[]`，C1a 得 `[[0, 1]]` |
| **A0 vs C1b** | `ChanExplore.Leading2487.a0_eq_c1b_zero_iff`：`tA.val.cuts = tC.val.cuts ↔ firstSeedFrom base.items (a0Stop base.items) = none`（充要条件） | `a0_eq_c1b_zero_of_len_le_3`（`len ≤ 3` 恒相等） | **最小长度 4**（`b10323`，`Zigzag`）：A0 得 `[]`，C1b 得 `[[0, 1, 4]]` |
| **B1 vs C1b** | `ChanExplore.Leading2487.b1_eq_c1b_zero_iff`：`tB.val.cuts = tC.val.cuts ↔ firstSeedFrom base.items (a0Stop base.items) = none`（充要条件，即两者一致当且仅当皆无真前导并同等于 A0） | `b1_eq_c1b_zero_of_len_le_3`（`len ≤ 3` 恒相等） | **最小长度 4**（`b10323`，`Zigzag`）：B1 得 `[[0, 4]]`，C1b 得 `[[0, 1, 4]]` |
| **B1 vs C1a** | `ChanExplore.Leading2487.b1_eq_c1a_zero_iff`：`tB.val.cuts = tC.val.cuts ↔ base.items.length < a0Stop base.items + 3`（充要条件） | `b1_eq_c1a_zero_of_len_le_2`（`len ≤ 2` 恒相等） | **最小长度 3**（`altNoSeed3`）：B1 得 `[]`，C1a 得 `[[0, 1]]` |
| **C1a vs C1b** | 充分条件 `ChanExplore.Leading2487.c1a_eq_c1b_zero_of_a0_domain`（在 `len < a0Stop + 3` 上相等）；另有 `b10323` 上亦同切 `[[0, 1, 4]]` | `c1a_eq_c1b_zero_of_len_le_2`（`len ≤ 2` 恒相等） | 一般**最小长度 3**（`altNoSeed3`）：C1a 得 `[[0, 1]]`，C1b 得 `[]`；有核双前导跳空见证（已知见证，长度 5，`altGap5`）：C1a 得 `[[0, 1, 2, 5]]`，C1b 得 `[[0, 2, 5]]` |
| **C1a vs C1c** | 长度 0 时同为空塔（`c1a_eq_c1c_zero_of_len_0`） | `c1a_eq_c1c_zero_of_len_0`（`len = 0` 恒相等） | **最小长度 1**（`altLen1`）：C1a 得 `[]`，C1c 得 `[[0, 1]]` |

全部见证均由内核定理 `ChanExplore.Leading2487.shortest_divergence_witnesses_eval`（`decide +kernel`）核实。

### 4.2 正深度 `atDepth > 0` 的通用前缀层一致定理

定理 `ChanExplore.Leading2487.prefix_layers_eq_of_same_sub`：

```lean
theorem ChanExplore.Leading2487.prefix_layers_eq_of_same_sub
    {r1 r2 : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P} (d : Nat)
    (hsame : ∀ k < d, ∀ (xs : List (Seg P)) (past : List Nat) (i j : Nat),
      r1.rank k xs past i j = r2.rank k xs past i j)
    (t1 : LocalCanonicalDecomp r1 dir base) (t2 : LocalCanonicalDecomp r2 dir base) :
    t1.val.cuts.take d = t2.val.cuts.take d
```

当 A0、B1、B2、B3、C1a、C1b、C1c 在同一目标深度 `d > 0` 上委托同一个子规则 `sub` 时，它们的前 `d` 层（第 `0` 至 `d - 1` 层）切点行逐行相等，所有分歧仅出现在第 `d` 层。

---

## 五、与 #2476、#2477 的关系

本节全部定理与见证位于 `ChanExplore.Leading2487.UpperAndCleanSplit`。

### 5.1 C 引入的前导单元在上一层记成什么

在主干 `Stage.ascend` 与 `BlockRule.coarsen`（`Chan/Defs/Level/Rule.lean:81-91`、`Tower.lean:24-29`）机制下，若将 C 写成 `BlockRule`（C1a 或 C1b）并按 `.firstSegment` 升层，前导块会**直接成为上一层段列里的一段**：

1. **单段前导块**（`ChanExplore.Leading2487.coarsen_singleton_eq`）：
```lean
theorem ChanExplore.Leading2487.coarsen_singleton_eq (xs : List (Seg P)) {i : Nat}
    (hi : i < xs.length) (dir : CoarseDirPolicy) :
    BlockRule.coarsen xs i (i + 1) dir = some (xs[i]'hi)
```
对 C1a（任意段列）以及 C1b（共端折线 `Zigzag` 上前导至多 1 段），前导块 `[i, i + 1)` 升层后原样作为上一层的一段，方向 `dir`、区间 `range`、来源 `source`、入口价 `entry`、出口价 `exit` 与底层该段逐字段相同。

2. **多段前导块**（`ChanExplore.Leading2487.coarsen_lead_span_fields`）：
```lean
theorem ChanExplore.Leading2487.coarsen_lead_span_fields (xs : List (Seg P)) {i s : Nat}
    (his : i < s) (hs : s ≤ xs.length) :
    ∃ g : Seg P,
      BlockRule.coarsen xs i s .firstSegment = some g ∧
      g.dir = (xs[i]'(by omega)).dir ∧
      g.entry = (xs[i]'(by omega)).entry ∧
      g.exit = (xs[s - 1]'(by omega)).exit ∧
      ∃ tail, xs.extract i s = (xs[i]'(by omega)) :: tail ∧
        g.range = hullInterval (xs[i]'(by omega)).range (tail.map Seg.range)
```
对 C1b 在跳空段列上产生的多段前导 `[i, s)`，升层后仍作为上一层的一段，方向取首段 `xs[i].dir`，区间取 `[i, s)` 凸包，端价取 `xs[i].entry` 与 `xs[s - 1].exit`。

### 5.2 与 #2477（上层段列是否交替）的关系

- **一般奇数长块保交替定理**（`ChanExplore.Leading2487.ascend_odd_blocks_alternating`）：
```lean
theorem ChanExplore.Leading2487.ascend_odd_blocks_alternating (base : AltSeq P)
    {row lc : List Nat} {up : Stage P}
    (hasc : (Stage.bottom base).ascend .firstSegment row = some (lc, up))
    (hodd : ∀ p ∈ lc.zip lc.tail, (p.2 - p.1) % 2 = 1)
    (hinc : lc.IsChain (· < ·)) :
    up.items.IsChain (fun a b => a.dir ≠ b.dir)
```
- **C1a 与 C1b 在共端折线 `Zigzag` 上不破坏第 1 层交替**（`ChanExplore.Leading2487.zigzag_c1a_upper_alternating` 与 `zigzag_c1b_upper_alternating`）：在任意共端折线 `Zigzag P` 上，C1a 步长恒为 1 或 3，C1b 由 `zigzag_firstSeedFrom_le_succ` 同样步长恒为 1 或 3（全为奇数），故经 `.firstSegment` 粗化所得的第 1 层段列**必然严格方向交替**。
- **C1b 在跳空 `AltSeq` 上可破坏第 1 层交替**：内核见证 `altGap5`（5 段跳空，两段前导）上 C1b 切 `[0, 2, 5]`，前导块 `[0, 2)` 长度为 2（偶数），第 1 层两段起笔方向均为 `.down`（`upC1b_g5 = some [.down, .down]`）。
- **B1 在共端折线 `Zigzag` 上即破坏第 1 层交替**：内核见证 `zigB1BreakAlt7`（7 段共端折线 `1, 0, 3, 2, 3, 2, 3, 2`）上，B1 吸收 1 段前导切 `[0, 4, 7]`（首块偶长 4），第 1 层两段起笔同向 `[.down, .down]`；同一输入上 C1a 与 C1b 切 `[0, 1, 4, 7]`，第 1 层三段起笔严格交替 `[.down, .up, .down]`。

### 5.3 C 前导单元对上一层成核的双向影响

在允许继续升层的规则下，将前导单元单独记入上一层段列会对上一层成核产生双向影响（均由 `ChanExplore.Leading2487.upper_and_cleanSplit_witnesses_eval` 内核核实）：

1. **混入非中枢前导段提前拼出上层中枢**：在 7 段共端折线 `zigCLeadMixedSeed7`（`1, 0, 3, 2, 3, 0, 1, 0`）上，C1aAll 与 C1bAll 第 0 层切 `[0, 1, 4, 7]`，粗化后第 1 层 3 段为前导段 `[0, 1]` 加两个中枢块 `[0, 3]`、`[0, 3]`，公共交 `[0, 1]` 非空，于第 1 层直接切出第 2 层切点 `[0, 7]`（2 层塔 `[[0, 1, 4, 7], [0, 7]]`），其中第 0 段并非本层中枢；而 B4 第 0 层切 `[0, 4, 7]`，第 1 层仅 2 段，无法成核（1 层塔 `[[0, 4, 7]]`）。
2. **拆出前导段使上层起点 0 不成核，将前导问题上传一层**：见 5.4 节 `zigCleanLead10` 见证。

### 5.4 与 #2476（`cleanSplitRule` 首核前导段处理）的关系

1. **主干 `cleanSplitRule` 采用的是 B 族吸收前导策略**：定理 `ChanExplore.Leading2487.cleanSplitRule_first_block_absorbs_lead` 证明，当 `evalCleanSplitState xs past i = .fresh`、`firstSeedFrom xs i = some s` 且 `cleanNineAt xs s = true` 时，`cleanSplitRule` 的唯一合法且占优首块右端与 `ruleB1` 完全相同，均为 `s + 3`（将前导 `[i, s)` 并入首块 `[i, s + 3)`，后续再切 `[s + 3, s + 6)` 与 `[s + 6, s + 9)`）。主干 `Chan.Proofs.CleanSplit.cleanNine_coarsen_upper_seeds` 正是利用吸收前导只扩大首块凸包这一单调性，保证上层 3 段 `[g1, g2, g3]` 在位置 0 成核。
2. **改按 C 拆出前导段时的上层成核位移定理**（`ChanExplore.Leading2487.cleanNine_skip_lead_upper_seed_at_one`）：
```lean
theorem ChanExplore.Leading2487.cleanNine_skip_lead_upper_seed_at_one (xs : List (Seg P))
    {i s : Nat} (his : i < s) (hclean : cleanNineAt xs s = true) (dir : CoarseDirPolicy) :
    ∃ gLead g1 g2 g3 : Seg P,
      BlockRule.coarsen xs i s dir = some gLead ∧
      BlockRule.coarsen xs s (s + 3) dir = some g1 ∧
      BlockRule.coarsen xs (s + 3) (s + 6) dir = some g2 ∧
      BlockRule.coarsen xs (s + 6) (s + 9) dir = some g3 ∧
      Center.CanSeedCenter [gLead, g1, g2, g3] 1 = true ∧
      (Center.window? [gLead, g1, g2, g3] 1 4).isSome = true
```
即洁净九段三组仍在上层**位置 1** 成核，但位置 0 是否成核无保证。
3. **10 段共端折线 `zigCleanLead10`（`1, 0, 3, 2, 3, 2, 3, 2, 3, 2, 3`）统一内核对照**（`upper_and_cleanSplit_witnesses_eval`）：
   - 输入性质：`CanSeedCenter 0 = false`，`firstSeedFrom 0 = some 1`，`cleanNineAt 1 = true`；
   - `cleanSplitRule` 与 B1：第 0 层同切 `[0, 4, 7, 10]`；第 1 层 3 段为 `[(.down, 0, 3), (.down, 2, 3), (.up, 2, 3)]`，**位置 0 成核**，但段 0 与段 1 **同向 `.down`（破坏交替）**；
   - C1b（与仿 C 拆前导三分）：第 0 层切 `[0, 1, 4, 7, 10]`；第 1 层 4 段为 `[(.down, 0, 1), (.up, 0, 3), (.down, 2, 3), (.up, 2, 3)]`，**严格交替**，且方向与区间逐段同构于 `b10323`，**位置 0 不成核、位置 1 成核**（前导段不成核问题自相似传递至上一层）；
   - A0：因起点 0 不成核，产出空塔 `[]`。

---

## 六、卫生核验、工程上的差别与未决事项

### 6.1 全量编译、公理审计与基线核对结果

- **全量编译**（`logs/build-research.log`）：42 个模块（36 个基线模块加 6 个研究模块 `Defs`、`LawsCore`、`LawsAB`、`LawsC`、`Relations`、`UpperAndCleanSplit`）在 `-D autoImplicit=false -D relaxedAutoImplicit=false -D linter.unusedVariables=true -D warningAsError=true` 下从零编译全部通过，零错误、零警告。
- **传递公理全量审计**（`ChanExplore/Leading2487/AuditAllAxioms.lean`，日志 `logs/axioms-audit.log`）：
  `AXIOM_SUMMARY total_theorems=725 total_defs=128 union_axioms=[propext, Quot.sound, Classical.choice]`。
  全部 725 个定理（含全部 `private` 与自动生成引理）与 128 个定义无新增 `axiom`、无 `unsafe`、无 `sorryAx`、无 `Lean.ofReduceBool`、无 `Lean.trustCompiler`。
- **源码卫生扫描**（`logs/hygiene-check.log`）：`HYGIENE_PASS files=6 patterns=11 violations=0`（`sorry`、`admit`、`native_decide`、`axiom` 声明、`unsafe`、`partial`、`implemented_by`、`extern`、`ofReduceBool`、`trustCompiler`、破折号全部零命中）。
- **主干基线完整度**（`logs/baseline-diff.log`）：`baseline-before.sha256` 与 `baseline-after.sha256` 逐字节比对 74/74 文件完全一致，差异 0 字节。

### 6.2 正文依据与工程上的差别（分开陈述，不替原文选）

**正文依据结论**：
- 按票面判法，博文正本第 17、18、20、38 课中未找到可数字化的首三段不成核判例，亦未明文规定前导段归属。
- 在主干现行 `BlockRule` 加 `InterfaceLaws` 契约下，候选族 **A（A0、A1）** 与候选族 **B（B1、B2、B3、B4）** 全部通过结构检验而幸存；候选族 **C** 写成 `BlockRule` 时必然违反 `LawSeeded` 与 `MinThree`（由一般不可能性定理 `skip_nonseeded_lead_incompatible_with_LawSeeded` 证立），但若脱离 `BlockRule` 写成独立横向扫描（形式化 C3，对应旧线 `operation.rs:84-100`），则不受 `LevelTower` 的无间隙切点与 `LawSeeded` 束缚。
- 幸存候选不止一个，按判法第三条，本报告**不替原文选，不给推荐**。

**工程上的差别（独立于正文裁定）**：
1. **与现行 `BlockRule` 接口的兼容度**：A0、B1、B2、B3 均直接满足全部五项 `InterfaceLaws`、`DeterministicRule`、`MinThree` 与新规范存在唯一，无需修改 `LevelTower` 或 `InterfaceLaws`；若将 C 接入 `LevelTower`，要么放宽 `LawSeeded` 与 `MinThree`（使非中枢前导块进入切点行），要么另设旁路横向数据结构（如 C3，仿 ADR 0011 纵向构造与横向读法分离，不回流塔）。
2. **空塔与覆盖行为**：在起点 0 不成核但后续成核的折线（如 `b10323`、乃至含 9 段洁净中枢的 `zigCleanLead10`）上，A0 产出空塔，B1/B2/B3 吸收前导并切出后续中枢块；在共端折线 `Zigzag` 上，B1 与 B3 完全一致且长度至少 4 即必然非空，而 A0 在任意长度只要首三段无交即为空塔。
3. **上层交替与上层成核的权衡**：B1（以及主干 `cleanSplitRule`）吸收 1 段前导产生的 4 段偶数块会破坏第 1 层起笔方向交替，但通过放大首块凸包保持了洁净九段在上一层位置 0 的成核；C1a/C1b 在 `Zigzag` 上因全奇数块长保持了第 1 层起笔方向交替，但一方面允许非中枢前导段与两个中枢块提前混成上层中枢（`zigCLeadMixedSeed7`），另一方面会把前导不成核问题原样传递至上一层（`zigCleanLead10`）。

### 6.3 未做完或未决的事项清单

1. **原文查验范围限定**：本轮按票面要求完整核查了博文正本第 17、18、20、38 课正文及界后关键词检索，未对全套 108 课其余课文做全量数字判例普查；是否存在其他课文给出首三段不成核的可数字化实例，当前未决。
2. **正深度 `atDepth > 0` 委托具体子规则的分歧最小长度**：已证一般前缀层一致定理 `prefix_layers_eq_of_same_sub`（前 `d` 层完全一致，分歧只在第 `d` 层），但未对正深度 `d ≥ 1` 委托 `carryNineRule` 或 `cleanSplitRule` 时使第 `d` 层出现前导不成核的底层最短段数做下界穷举。
3. **A0/B1/B2/B3 之间及与独立横向层 C3 之间的最终裁定**：因正文未淘汰且多个候选满足结构性质，留待后续决策流程按显式参数或架构分层裁定，本票只交付研究产物，未改动任何主干受锁声明。
