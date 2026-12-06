# 票 #2493 第 3 项研究报告：双类上层单元（「丙」方案）的 Lean 形式化与检验

- 对应工单：Newchanlun/NewChanlun `#2493` 第 3 项（上层单元分两种：含中枢的块与不含中枢的连接单元）
- 固定主干基线提交：`405fb24662acd41e689149b9f3dd318ab6b2e6e9`（`formal_math/` 全部 46 个基线文件零改动，前后 SHA-256 完全一致）
- Lean 工具链：`leanprover/lean4:v4.36.0`（只读复用宿主机 Mathlib 预编译包，零 `.lake` 拷贝，零源码重编）
- 产物根目录：`/Volumes/AgentStorage/fm/tmp/fm-pre-2493-units/`

---

## 一、结论汇总

「上层单元分两种（含中枢块 `.center` + 连接单元 `.conn`）」（票面「丙」方案）在形式化接口层**立得住**：我们给出两种差异显著的具体设计（设计一贴近旧教义与旧横向扫描，设计二追求数学最简并保持主干顶层停层口径），二者在同级别、默认九段、无上限三套规则下全部通过了规则级唯一占优（`DeterministicUnitRule`）、主干五项接口律的双类对应版（`UnitInterfaceLaws`，含前缀稳定 `ULawStable`），以及各自口径下的局部规范塔存在唯一性定理（共 163 条公开定理与 49 条 `private` 辅助定理，零 `sorry`，零 `native_decide`，零自定义公理）。

但形式化检验同时揭示了**两处绕不开的结构代价**，其中第二处是本次内核求值新发现的关键风险：

1. **上层形状不恒为共端交替折线**：两种设计都无法保证上层恒共端（连同级别规则也在 6 段共端折线 `notJoined6` 上失共端）；默认九段与无上限规则在 5 至 6 段共端折线上均同时打破上层方向交替、共端与无逆向单元。
2. **「单中枢伪升层」结构漏洞（关键发现）**：只要粗化函数 `coarsenUnit` 把 `.center` 与 `.conn` 一律抹平为普通上层 `Seg P`（擦除 `UnitKind`），并直接把上层段列交给普通三段重叠判据 `Center.window?`，那么**仅含 1 个下层中枢的序列**也会靠前后两段连接 `[.conn, .center, .conn]`（见证 `lead1Closed6`，`1,0,3,2,3,0,1`）或 `[.center, .conn, .conn]`（见证 `twoConnZigzag10`）在上层构成三段重叠，从而凭空生成第 1 层中枢（设计二甚至直接升至第 2 层）。如果后续主干采纳丙方案，上层成核判据必须携带 `UnitKind` 标签（例如要求三单元中至少含两个 `.center`，或限制连接单元参与成核的构型），不能无条件按普通 `Seg P` 重叠。

### 1.1 两种设计能力边界总览

| 检验维度 | 设计一（贴近旧教义与旧横向扫描） | 设计二（数学最简，保主干顶层口径） |
|---|---|---|
| 规则级唯一占优与五项接口律 | 三套规则全部成立（含 `ULawStable`） | 三套规则全部成立（含 `ULawStable`） |
| 局部规范塔存在唯一性 | 成立，但**必须改顶层口径**为 `IsLocalCanonicalD1`（升层须含 `.center`，顶层从 0 行走无 `.center`）；已证不满足主干原样 `ends 0 = []` | 成立，且**原样保持主干顶层口径** `IsLocalCanonicalD2`（`r.ends k top.items [] 0 = []`），靠规则级 `HasCenterIfNonEmpty` 保证每层严格缩长 |
| 扩展（`dExpOnly7` 7 段 / `dPath2FailGe9` 9 段） | **做不到**：先按弱延伸吸收离开段，再按 Z-5 跳过回试段，直接破坏后枢，上层仅剩 2 段且不交替不成核 | **做到**：精确产出 `[前枢, 连接, 后枢]`，上层为共端交替折线，按普通三单元重叠成核（层深 2） |
| 扩展（`exp9Doctrine` 9 段，首核后直接脱核） | **做到**：Z-5 跳过脱核段，产出共端交替 `[前枢, 连接, 后枢, 尾连接]` 且上层成核（层深 2） | **绕开连接**：因 `s3` 未走 `thirdAt` 离开分支，直接切为 `[0,3):C, [3,6):C, [6,7):L]`，上层仍成核但不共端 |
| 扩展（`exp10Strict` 10 段，双枢严格闭合） | 产出 `[前枢, 连接, 后枢, 尾连接]` 且上层成核，但前枢偶数长导致上层不交替、不共端、含逆向 | 前三单元 `[前枢, 连接, 后枢]` 共端交替并成核 `[0,1]`（层深 2），第 4 单元尾连接因后枢偶数长失交替 |
| 前导段（`1,0,3,2,3`） | 同级别给出 `[0,1):L, [1,4):C]`；默认九段与无上限因无开放前沿块不升层（第 0 层行走止于 `[0,1):L`） | 三套规则一律给出 `[0,1):L, [1,4):C]`，上层为共端交替 2 段 |
| 两段前导段（`Zigzag` 上已证不存在，仅非共端 `AltSeq`） | 拆为两个单段 `[0,1):L, [1,2):L`，**保持上层交替与无逆向** | 合并为 2 段 `[0,2):L`，**打破上层交替并产生逆向连接单元** |
| 同核九段 `k6Pure9` | 同级别与默认九段均拆 3 个 3 段 `.center`，上层共端交替成核 `[0,1]`；无上限不升层 | 同级别与默认九段均拆 3 个 3 段 `.center`，默认九段直接进第 2 层；无上限产出 1 个 9 段延伸 `.center` 不升级 |
| 末组不成核九段 `k6LastFail9` | 按 Z-4 自身重算发现 `[6,9)` 不成核，切 `[0,3):C, [3,6):C, [6,7):L]`，**丢弃末两段 `s7, s8`**，上层核缩为单点 `[2,2]` | 把不成核末组记为 3 段 `[6,9):L`，完整覆盖 9 段，上层按普通三单元重叠成完整核 `[0,2]`（但 `[6,9):L` 逆向） |
| 上层形状（同级别规则） | 在**任意 `AltSeq`** 上第 0 层恒交替、恒无逆向；在 6 段 `Zigzag` 上失共端 | 在第 0 层 `Zigzag` 上因前导至多 1 段恒交替、恒无逆向；在一般 `AltSeq`（5 段）失交替且逆向，在 6 段 `Zigzag` 失共端 |
| 连接并回相邻块与主干切点关系 | 无 `.conn` 时同级别等于主干；有 `.conn` 时无论左并还是右并，三套规则一般均不等于主干 | 无 `.conn` 时同级别等于主干；同级别**右并恒等于 `#2487` 候选 E-B**（`sameLevelAbsorbLeadRule`）；默认九段与无上限无论左并右并一般均不等于主干 |
| 单中枢伪升层漏洞（`lead1Closed6`） | 第 1 层 `L1_seed = some 0`（核 `[0,1]`），默认九段因未闭合暂未升第 2 层 | 默认九段与无上限均直接从 `[L, C, L]`（仅 1 个下层中枢）升至第 2 层成核 `[0,1]` |

---

## 二、A 项接口与对照表

### 2.1 双类上层单元接口定义（`Explore/ChanExplore/Units2493/Interface.lean`）

#### 单元数据与规则签名

```lean
inductive UnitKind where
  | center
  | conn
  deriving DecidableEq, Repr

structure UnitEdge where
  start : Nat
  stop : Nat
  kind : UnitKind
  deriving DecidableEq, Repr

structure UnitRule.{u} where
  rank : ∀ {P : Type u} [LinearOrder P],
    Nat → List (Seg P) → List UnitEdge → Nat → Nat → UnitKind → Option Nat
  confirmed : ∀ {P : Type u} [LinearOrder P],
    Nat → List (Seg P) → List UnitEdge → Nat → Nat → UnitKind → Bool
```

设计要点说明：

1. **种类显式进入接口而非事后猜测**：`rank` 与 `confirmed` 的参数包含目标种类 `kd : UnitKind`，历史轨迹 `past : List UnitEdge` 记录已走过每条边的 `(start, stop, kind)`，因此规则本身显式决定每步是产出一个含中枢块（`.center`）还是一个不含中枢的连接单元（`.conn`）。
2. **局部边界与最小长度下界**：允许 `.conn` 最小长度为 1 段（`1 ≤ j - i`），`.center` 保持最小长度为 3 段（`3 ≤ j - i`）。对应的候选枚举 `UnitRule.ends` 在 `j ∈ [i + 1, xs.length]` 与 `kd ∈ [.center, .conn]` 上收集全部 `rank ≠ none` 的三元组 `(j, kd, sc)`。
3. **规则级唯一占优与在线确认**：
   - `UnitRule.preferred k xs past i j kd` 要求 `(j, kd)` 有合法分数 `sc`，且同一 `(k, xs, past, i)` 下不存在严格更高分数的候选；
   - `DeterministicUnitRule r` 定义为：对任意 `(P, k, xs, past, i)`，只要 `ends` 非空，则占优候选列表 `winnersUnit` 长度恰为 1（既有唯一终点，也有唯一种类）；
   - 在线确认由 `confirmed` 标志与前缀稳定律 `ULawStable` 共同刻画：只要一个候选 `(j, kd)` 在当前前缀 `xs` 上已被标为 `confirmed = true`，则对任意右延拓 `ys`（`xs <+: ys`），该候选保持合法、保持同分数、保持唯一占优且保持已确认。

#### 主干五项 `InterfaceLaws` 到双类接口 `UnitInterfaceLaws` 的精确对应

| 主干五项接口律（`Chan/Proofs/InterfaceLaws.lean`） | 双类接口对应律（`Interface.lean`） | 差异与调整理由 |
|---|---|---|
| `LawContracts`：`rank ≠ none → i < j ∧ j ≤ xs.length` | `ULawContracts`：`rank ≠ none → i < j ∧ j ≤ xs.length` | 逐字对应，保证每条单元边严格右进且不越界 |
| `LawSeeded`：`rank ≠ none → ∃ s, i ≤ s ∧ s + 3 ≤ j ∧ CanSeedCenter xs s` | `ULawKindValid`：按种类分拆为两条：<br>1. `kd = .center → i + 3 ≤ j ∧ hasSeedInside xs i j`<br>2. `kd = .conn → i + 1 ≤ j ∧ noSeedInside xs i j` | 核心变化：把原来一刀切的「每块必含三段成核」按单元种类拆成互补条件。`.center` 必至少 3 段且内部存在三段成核；`.conn` 至少 1 段且**任意连续三段均不成核**（防止把已成中枢的段伪装成连接单元） |
| `LawOrderInvariant`：单调序嵌入 `OrderEmb` 下 `rank` 与 `confirmed` 不变 | `ULawOrderInvariant`：`OrderEmb` 下对任意 `kd` 的 `rank` 与 `confirmed` 均不变 | 逐字对应，保证双类切分只依赖价格相对序而非绝对数值 |
| `LawMirrorInvariant`：价格反序 `dualSeg` 下 `rank` 与 `confirmed` 不变 | `ULawMirrorInvariant`：`dualSeg` 下对任意 `kd` 的 `rank` 与 `confirmed` 均不变 | 逐字对应，保证多空对称 |
| `LawStable`：`confirmed = true` 在任意前缀延拓下保合法、保分数、保占优、保确认 | `ULawStable`：同构搬移至 `(j, kd)` | 逐字对应；特别要求**未闭合前沿块必须设 `confirmed = false`**（设计二通过此项保住 `ULawStable`） |

#### 粗化策略与上层是否恒为共端交替折线

`coarsenUnit` 沿用主干 `BlockRule.coarsen` 的几何约定（方向采用 `CoarseDirPolicy.firstSegment`，区间取单元内全部下层段的凸包，来源跨度取首尾包络），并在 `coarsenUnit_singleton` 中证明：对任意单段单元（特别是 1 段 `.conn`），粗化结果精确等于该下层段自身（方向、区间、来源全部恒等）。

关于上层是否恒为交替共端折线：

- **方向交替**：`coarsenUnit_alternating_iff_nonfinalOdd` 证明，底层交替时，粗化后的上层段列交替**当且仅当所有非末单元长度为奇数**。一旦规则切出偶数长单元（如 4 段中枢块，或设计二合并的 2 段前导连接），上层立刻失交替。
- **端点共端（`Joined`）**：即使全为奇数长单元（同级别规则），3 段中枢块粗化后区间的端点取整块凸包极值而非首尾段起止价，在 6 段共端折线 `notJoined6`（`[1,3,0,2,1,2,1]`）上两块粗化为 `[0,3]↑, [1,2]↓`，端点 `3 ≠ 2`，直接打破共端。
- **结论**：按当前 `CoarseDirPolicy.firstSegment` + 凸包粗化，**两种设计的上层都不恒为共端交替折线**。

### 2.2 两种具体设计的结构对比

| 设计轴 | 设计一（`Design1.lean`，贴近旧教义与旧横向扫描） | 设计二（`Design2.lean`，数学最简） |
|---|---|---|
| 定位 | 忠实直译 `operation.rs` 口径 S + `zhongshu.md` Z-4 / Z-5 / Z-8 / §4.1 | 最小化状态与特判，直接保持主干顶层停层口径 `ends 0 = []` |
| 前导不成核段 | 逐段产出 1 段 `.conn`（`i → i + 1`），严格对应 `operation.rs` 口径 S 的「不成核前进一格」 | 当 `firstSeedFrom xs i = some s` 且 `s > i` 时，把整个无核前导区间合并为单个 `.conn [i, s)`；若后续再无成核则停止 |
| 离开段 / 连接段 | Z-5 规则：中枢因脱核结束于 `j` 后，状态机置 `skipNext`，强制把下一个单段 `[j, j + 1)` 标为 `.conn` 跳过（仅在无核；1 段天然无核） | 依据 `firstOnlineBreakLeave?`：出现第三类离开（`k, k + 1`）时，前枢在离开段前截于 `k`，离开段本身 `[k, k + 1)` 单独产出为 `.conn`，后枢从回试段 `k + 1` 起算 |
| 九段延伸 | Z-4 规则：连续延伸满 9 段时按 3+3+3 重切；但按 Z-4 自身重算，第 2、3 组若不成核则退回单段 `.conn`（且不强行把末三段打成中枢） | 连续延伸满 9 段时按 3+3+3 重切为三段窗口：成核的子窗标 `.center`，不成核的子窗（因仅 3 段且自身不成核天然满足 `noSeedInside`）直接标 3 段 `.conn`，完整覆盖 9 段 |
| 右端未闭合中枢 | **不产出**未闭合前沿块（仅在满足同级别 3 段、脱核闭合或满 9 段时产出，全部标 `confirmed = true`） | 允许在序列最右端产出开放延伸中枢 `[i, i + extRun xs i)`，但设 `confirmed = false`（分数 0），既不违反 `ULawStable` 又保住 `HasCenterIfNonEmpty` |
| 顶层停层口径与升层前提 | `IsLocalCanonicalD1`：升层需至少含 1 个 `.center`（`up.length ≤ s.length - 2`）；顶层停层为自 0 行走不含 `.center` | `IsLocalCanonicalD2`：沿用主干原样 `r.ends k top.items [] 0 = []`，由规则级定理 `HasCenterIfNonEmpty` 自动保证有产出必含 `.center` |
| 连续相邻 `.conn` | 允许（如非共端两段前导、或 Z-5 跳过后紧接不成核段 `twoConnZigzag10`） | `d2SameLevelRule 0` 已证不可能出现相邻两个 `.conn`（`d2SameLevel_zero_no_adj_conn`）；`d2Carry`/`d2NoCap` 仅在「离开段 `.conn` 后紧接前导 `.conn`」时可能相邻 |
| 宇宙层级 | `d1SameLevelRule` 位于 `Type u`；`d1CarryRule`、`d1NoCapRule` 位于 `Type 0` | `d2SameLevelRule` 位于 `Type u`；`d2CarryRule`、`d2NoCapRule` 位于 `Type 0` |

### 2.3 设计一：旧教义与生产实现到 Lean 的逐项对照表

| 规则条款 | 旧教义 / 生产源码出处（固定提交 `405fb246`） | Lean 对应定义（`Design1.lean`） | 是否自选及理由 |
|---|---|---|---|
| 同级别扫描：成核进 3、不成核进 1 | `rust/src/theta_v0/classifier/operation.rs:84-100`、`operation.rs:741-751`（口径 S：`i += 3` / `i += 1`） | `d1SameLevelStep`、`d1SameLevelRule` | 忠实直译；把被 `i += 1` 跳过的单个单元显式记为 `[i, i+1):.conn`（原 Rust 仅丢弃不入 `centers`） |
| 中枢弱延伸：逐段触及固定首核 `[ZD, ZG]` | `.chanlun/definitions/zhongshu.md:238-255`（§4.1 延伸）、`recursive_tower.rs:542-549` | 复用主干 `extRun xs i` 与 `Center.window? xs i (i + e)` | 忠实对应主干与教义固定首核弱延伸 |
| 扩展连接段算一个单元 | `.chanlun/definitions/zhongshu.md:95-126`（Z-8：前枢、连接、后枢三单元） | `UnitKind.conn` 经 `coarsenUnit` 进上层段列参与普通三段成核 | 忠实对应 Z-8 构想；但同时用 `lead1Closed6` 暴露了无标签粗化导致 `[L, C, L]` 伪升层的副作用 |
| Z-5 续扫锚跳过突破段（`last + 2`） | `.chanlun/definitions/zhongshu.md:398-402`（Z-5：突破段不属于任何中枢） | `D1CarryState.skipNext` / `D1NoCapState.skipNext`，在中枢闭合后单步产出 `[j, j+1):.conn` | **部分自选**：旧教义只说跳过突破段不入中枢，未规定「在有界窗口末尾紧接突破段但后续再无中枢时是否把该突破段作为尾 `.conn` 产出」；我们选择产出（保前缀在线确认 `ULawStable`） |
| Z-4 九段重切后按自身三段重算 | `.chanlun/definitions/zhongshu.md:308-316`（Z-4）、`recursive_tower.rs:565-599`（旧线不复验直接切；Z-4 裁定须重算） | `D1CarryState.nineRem k`：满 9 段时把首组 `[i, i+3)` 标 `.center`，置 `nineRem 2`，后两组仍按 `CanSeedCenter` 逐组自查 | **自选落法**：`recursive_tower.rs:573-576` 会把 10 至 11 段余数并入末子中枢，而在线确认要求不超前看无限长延伸，故我们固定在满 9 段（`extRun ≥ 9`）即触发 `nineRem`，每组独立验 `CanSeedCenter`，不成核时退化为单段 `.conn` |
| 无上限版本闭合条件 | 主干 `Chan/Defs/Level/NoCap.lean:17-27`（`firstOnlineBreakOrExpand? xs i false`） | `d1NoCapStep`、`d1NoCapRule` | **自选组合**：用主干无上限第三类闭合事件确定前枢终点，再叠加设计一的前导单段 `.conn` 与 Z-5 `skipNext` 跳过段 |
| 顶层停层与升层条件 | 主干 `CanonicalTowerBase.lean` 用 `ends 0 = []` | `IsLocalCanonicalD1`：升层需含至少 1 个 `.center`，顶层从 0 行走无 `.center` | **必选调整（有反例迫使）**：`d1_noCenter3_not_hasCenterIfNonEmpty` 证明设计一在无中枢输入上仍从 0 产出 `.conn`，不能沿用主干原样 `ends 0 = []`，否则同长死循环 |
| 同级别规则深度截止 `k = d` | 主干 `Chan/Defs/Level/SameLevel.lean` | `d1SameLevelRule d sub`：`k < d` 委派 `sub`，`k = d` 跑 `d1SameLevelStep`，`k > d` 停层 | 与主干 `sameLevelRule` 结构一致 |

### 2.4 设计二：数学最简方案到主干 / 教义的逐项对照表

| 规则条款 | 对应来源（主干 / 教义） | Lean 对应定义（`Design2.lean`） | 是否自选及理由 |
|---|---|---|---|
| 前导段合并为单个连接单元 `[i, s)` | 主干 `CarryNine.lean:46-48`（`firstSeedFrom`）、`#2487` 候选 E-B/E-C | `firstSeedFrom xs i = some s` 且 `s ≠ i` 时产出 `(s, .conn, confirmed = true)` | **自选**：把全部前导无核段一次收成单个 `.conn`，由 `firstSeedFrom_noSeedInside` 自动保证 `noSeedInside xs i s`，并在 `d2SameLevelRule 0` 中彻底消除相邻双 `.conn` |
| 离开段作为连接单元（`thirdAt` 析出） | 主干 `CarryNine.lean:85-105`（`firstBreakOrExpand?`）+ `020:44` / `zhongshu.md` Z-8 | `firstOnlineBreakLeave?` 找到首个第三类离开 `k` 后，前枢截于 `k`（`.center`），紧接由状态 `.leaveConn (k + 1)` 产出 `[k, k+1):.conn` | **核心自选**：把原先被前枢吞入（导致 `dExpOnly7` 无法拆三单元）的离开段 `s_k` 独立析出为 `.conn`，同时把回试段 `s_{k+1}` 留给后枢作首段，从而在 `dExpOnly7` 与 `dPath2FailGe9` 上自然形成 `[前枢, 连接, 后枢]` |
| 非 `thirdAt` 的直接脱核（`coreBroken`） | 主干 `CarryNine.lean:157-160` | `d2CarryStep` 在 `e < 9` 且 `i + e < xs.length` 但 `firstOnlineBreakLeave? = none` 时直接切 `(i + e, .center, true, .fresh)` | **自选**：保留主干 `coreBroken` 单段脱核语义，不额外跳段；代价是在 `exp9Doctrine` 上不产出 `[3,4):.conn`（已在 C.1 如实测出） |
| 九段延伸 3+3+3 拆解 | `033:16`（九段每三段构成中枢）+ `CarryNine.lean:56-63` | `D2CarryState.nineRem k`：满 9 段即按 3 段一组切 3 次；每组 `CanSeedCenter` 为真标 `.center`，为假标 3 段 `.conn` | **自选**：长度 3 且 `¬ CanSeedCenter` 恰好等价于 `noSeedInside`，使 `k6LastFail9` 不丢弃末两段且满足 `ULawKindValid` |
| 序列最右端开放前沿中枢 | 保障 `HasCenterIfNonEmpty` 以沿用主干顶层停层口径 | 无闭合事件且未满 9 段时产出 `(i + extRun xs i, .center, confirmed = false)` | **核心自选**：把开放前沿块标记为 `confirmed = false`（分数 0），同时实现三件事：满足 `ULawStable`、保证有产出必含 `.center`、使 `dExpOnly7` 与 `k6Pure9` 的上层直接成核进第 2 层 |
| 顶层停层口径 | 主干 `CanonicalTowerBase.lean` 原样口径 | `IsLocalCanonicalD2`：`r.ends k top.items [] 0 = []` | 零改动沿用主干顶层「只查起点 0」口径 |

---

## 三、B 项：立不立得住

### 3.1 B.1 规则级唯一占优与规范塔存在唯一

#### 一般存在唯一性框架（`Interface.lean`）

在 `Interface.lean` 中，我们对任意满足接口约束的双类规则 `r : UnitRule.{u}` 证明了两条一般规范塔定理：

1. **口径一（`d1_localCanonical_exists_unique`）**：只要 `r` 满足 `DeterministicUnitRule r` 与 `UnitMinBounds r`，则对任意输入 `s : AltSeq P`，满足 `IsLocalCanonicalD1 r s`（每层沿唯一占优行走、至少含 1 个 `.center` 故长度严格减 2 以上、顶层从 0 行走不含 `.center`）的规范塔**存在且外延唯一**（`ValidUnitDecomp.ExtEq`：塔层数、每层段列、每层单元边列逐位相等）。
2. **口径二（`d2_localCanonical_exists_unique`）**：只要 `r` 满足 `DeterministicUnitRule r`、`UnitMinBounds r` 且满足 `HasCenterIfNonEmpty r`（只要从 0 有候选，确定性行走必含至少 1 个 `.center`），则对任意输入 `s : AltSeq P`，满足 `IsLocalCanonicalD2 r s`（**直接沿用主干「顶层只查起点 0 无候选」** `r.ends k top.items [] 0 = []`）的规范塔**存在且外延唯一**。

#### 各具体规则的 B.1 检验结果总表

| 规则 | 规则级唯一占优 `DeterministicUnitRule` | 五项接口律 `UnitInterfaceLaws`（含 `ULawStable`） | `UnitMinBounds` | `HasCenterIfNonEmpty`（能否保主干顶层 `ends 0 = []`） | 规范塔存在唯一性 |
|---|---|---|---|---|---|
| `d1SameLevelRule 0 sub` | 定理 `d1SameLevel_zero_det` | 定理 `d1SameLevel_zero_interfaceLaws` | 定理 `d1SameLevel_zero_minBounds` | **反例证伪** `d1SameLevel0_not_hasCenterIfNonEmpty` | 定理 `d1SameLevel_zero_tower_unique`（`IsLocalCanonicalD1`） |
| `d1SameLevelRule d d1CarryRule` | 定理 `d1SameLevel_det` + `d1Carry_det` | 定理 `d1SameLevel_interfaceLaws` + `d1Carry_interfaceLaws` | 定理 `d1SameLevel_minBounds` + `d1Carry_minBounds` | 不成立（`k = d` 处同上） | 定理 `d1SameLevel_carry_tower_unique`（`IsLocalCanonicalD1`） |
| `d1CarryRule` | 定理 `d1Carry_det` | 定理 `d1Carry_interfaceLaws` | 定理 `d1Carry_minBounds` | **反例证伪** `d1_noCenter3_not_hasCenterIfNonEmpty` | 定理 `d1Carry_tower_unique`（`IsLocalCanonicalD1`） |
| `d1NoCapRule` | 定理 `d1NoCap_det` | 定理 `d1NoCap_interfaceLaws` | 定理 `d1NoCap_minBounds` | **反例证伪** `d1_noCenter3_not_hasCenterIfNonEmpty` | 定理 `d1NoCap_tower_unique`（`IsLocalCanonicalD1`） |
| `d2SameLevelRule 0 sub` | 定理 `d2SameLevel_zero_det` | 定理 `d2SameLevel_zero_interfaceLaws` | 定理 `d2SameLevel_zero_minBounds` | 定理 `d2SameLevel_zero_hasCenterIfNonEmpty` | 定理 `d2SameLevel_zero_tower_unique`（`IsLocalCanonicalD2`） |
| `d2SameLevelRule d d2CarryRule` | 定理 `d2SameLevel_det` + `d2Carry_det` | 定理 `d2SameLevel_interfaceLaws` + `d2Carry_interfaceLaws` | 定理 `d2SameLevel_minBounds` + `d2Carry_minBounds` | 定理 `d2SameLevel_hasCenterIfNonEmpty` + `d2Carry_hasCenterIfNonEmpty` | 定理 `d2SameLevel_carry_tower_unique`（`IsLocalCanonicalD2`） |
| `d2CarryRule` | 定理 `d2Carry_det` | 定理 `d2Carry_interfaceLaws` | 定理 `d2Carry_minBounds` | 定理 `d2Carry_hasCenterIfNonEmpty` | 定理 `d2Carry_tower_unique`（`IsLocalCanonicalD2`） |
| `d2NoCapRule` | 定理 `d2NoCap_det` | 定理 `d2NoCap_interfaceLaws` | 定理 `d2NoCap_minBounds` | 定理 `d2NoCap_hasCenterIfNonEmpty` | 定理 `d2NoCap_tower_unique`（`IsLocalCanonicalD2`） |

**关于主干「顶层只查起点 0」口径的适配结论**：

- 主干 `MinThree` 保证任意非空块长 `≥ 3`，所以只要 `ends 0 ≠ []`，下一层必严格缩短，顶层只需检查 `ends 0 = []`。
- 引入 1 段 `.conn` 后，`MinThree` 降为 `UnitMinBounds`（`.conn` 允许长 1）。若一条规则在全无中枢的序列上仍从 0 产出 `.conn`（设计一即如此，见 `d1_noCenter3_not_hasCenterIfNonEmpty`：`[0,1]↓, [2,3]↑, [4,5]↓` 上设计一产出 `[0,1):L`），则沿用主干原样 `ends 0 = []` 会把全连接层送入升层导致长度不减或死循环。因此设计一**必须**改用 `IsLocalCanonicalD1`。
- 设计二则只在 `firstSeedFrom xs i = some s` 时产出前导 `.conn [i, s)`，且在 `s` 处必定能产出 `.center`（闭合或开放前沿），从而对全部三条规则证得 `HasCenterIfNonEmpty`，**原样保留了主干 `r.ends k top.items [] 0 = []` 顶层口径**。

### 3.2 B.2 上层形状：是否恒交替、恒共端、无逆向单元

#### 四条一般形状定律（`ShapeAndRelation.lean`）

1. `coarsenUnit_alternating_iff_nonfinalOdd`：底层段列方向交替且单元边连续时，粗化后的上层段列方向交替 **当且仅当** 全部非末单元长度为奇数。
2. `atomic_unit_notReversed`：任意 1 段单元恒不逆向。
3. `seeded3_alt_notReversed`：方向交替段列上，任意 3 段成核单元恒不逆向（因为首尾两段同向且相交，必满足起止价顺向）。
4. `no_two_consecutive_nonseed_on_zigzag`：**在任意交替共端折线 `Zigzag` 上，不可能存在相邻两个位置 `i` 与 `i + 1` 同时不成核**（证明极简：若 `s_i` 与 `s_{i+2}` 不相交，以 `s_i` 向上为例必有 `s_i.hi < s_{i+2}.lo`；而共端迫使 `s_{i+1}` 向下覆盖 `[s_{i+2}.lo, s_i.hi]` 产生矛盾，或者反向时 `s_{i+1}` 与 `s_{i+3}` 必相交）。直接推论：任何 `Zigzag` 上的前导不成核段长度至多为 1。

#### 各规则上层形状判定总表

| 规则 | 输入类 | 恒交替 `Alternating` | 恒共端 `Joined` | 恒无逆向单元 `AllUnitsNotReversed` | 证明或最短反例见证 |
|---|---|---|---|---|---|
| `d1SameLevelRule 0` | 任意 `AltSeq`（含 `Zigzag`） | **是**（定理） | **否**（6 段 `Zigzag`） | **是**（定理） | 正向：`d1SameLevel0_upper_alt_and_noRev`；反例：`notJoined6`（`b2_sameLevel_counterexamples`） |
| `d2SameLevelRule 0` | `Zigzag`（第 0 层） | **是**（定理） | **否**（6 段 `Zigzag`） | **是**（定理） | 正向：`d2SameLevel0_zigzag_odd_alt_noRev`；反例：`notJoined6` |
| `d2SameLevelRule 0` | 一般 `AltSeq`（如上层） | **否**（5 段 `AltSeq`） | **否**（5 段 `AltSeq`） | **否**（5 段 `AltSeq`） | 反例：`lead2RevAlt5`（`[0,2):L` 为 2 段偶数逆向连接，`b2_sameLevel_counterexamples`） |
| `d1CarryRule` | `Zigzag` | **否**（5 段 `Zigzag`） | **否**（5 段 `Zigzag`） | **否**（5 段 `Zigzag`） | 反例：`d1BadShape5`（`[2,3,2,3,0,1]`，切出 `[0,4):C, [4,5):L`，`b2_carry_and_nocap_counterexamples`） |
| `d1NoCapRule` | `Zigzag` | **否**（6 段 `Zigzag`） | **否**（6 段 `Zigzag`） | **否**（6 段 `Zigzag`） | 反例：`d1NoCapNonAlt6`（`[2,3,2,3,0,1,0]`，切出 `[0,4):C, [4,5):L`，`b2_d1NoCap_nonAlt_counterexample`） |
| `d2CarryRule` | `Zigzag` | **否**（6 段 `Zigzag`） | **否**（6 段 `Zigzag`） | **否**（6 段 `Zigzag`） | 反例：`d2BadShape6`（`[2,4,3,4,0,6,5]`，切出 `[0,4):C, [4,5):L`，`b2_carry_and_nocap_counterexamples`） |
| `d2NoCapRule` | `Zigzag` | **否**（6 段 `Zigzag`） | **否**（6 段 `Zigzag`） | **否**（6 段 `Zigzag`） | 反例：`d2BadShape6`（`[2,4,3,4,0,6,5]`，切出 `[0,4):C, [4,5):L`，`b2_carry_and_nocap_counterexamples`） |

### 3.3 B.3 与主干规则的关系（连接单元并回相邻块）

我们在 `ShapeAndRelation.lean` 中定义了两种自然归并算子：

- `mergeConnRight es`：把每段 `.conn` 向右并入紧随其后的 `.center` 块（尾部孤立 `.conn` 丢弃），返回块切点列；
- `mergeConnLeft es`：把每段 `.conn` 向左并入紧接其前的 `.center` 块（头部孤立 `.conn` 丢弃），返回块切点列。

#### 正面等价定理

1. **无连接退化等价主干（`d1SameLevel0_noConn_eq_main`、`d2SameLevel0_noConn_eq_main`）**：在任意输入上，只要设计一或设计二的同级别行走不产出 `.conn`，其切点列与主干 `sameLevelRule 0` 的合法行走完全一致。
2. **设计二同级别右并精确还原 `#2487` 候选 E-B（`d2SameLevel0_mergeConnRight_eq_absorbLead`）**：对**任意输入段列 `xs`**（无论是否含前导段、是否共端），设计二同级别规则 `d2SameLevelRule 0` 的第 0 层行走经 `mergeConnRight` 并回后，精确等于 `#2487` 吸收前导段的同级别候选 `sameLevelAbsorbLeadRule` 的合法块列。

#### 一般情形的分歧见证（全六条规则均不能普遍还原主干）

| 规则族 | 见证输入 | 主干切点 `evalMainLayer0` | 设计一（右并 / 左并） | 设计二（右并 / 左并） | 核验定理 |
|---|---|---|---|---|---|
| 同级别 | `lead1Witness`（`1,0,3,2,3`） | `[]`（E-B 为 `[0, 4]`） | `[0, 4]` / `[1, 4]`（均 `≠ []`） | `[0, 4]` / `[1, 4]`（均 `≠ []`，右并等于 E-B） | `b3_sameLevel_divergence_lead1` |
| 默认九段 | `k6Pure9`（9 段同核） | `[0, 9]` | `[0, 3, 6, 9]` / `[0, 3, 6, 9]`（无 `.conn` 仍分歧） | `[0, 3, 6, 9]` / `[0, 3, 6, 9]`（无 `.conn` 仍分歧） | `b3_carry_divergences` |
| 默认九段 | `dExpOnly7`（7 段扩展） | `[0, 7]` | `[0, 4]` / `[0, 5]`（均 `≠ [0, 7]`） | `[0, 3, 7]` / `[0, 4, 7]`（均 `≠ [0, 7]`） | `b3_carry_divergences` |
| 无上限 | `exp10Strict`（10 段双枢） | `[0, 4, 9]` | `[0, 4, 9]` / `[0, 5, 10]` | `[0, 3, 8]` / `[0, 4, 9]` | `b3_nocap_divergences` |
| 无上限 | `d1NoCapMergeDiverge9`（9 段） | `[0, 4, 8]` | `[0, 4]` / `[0, 5]`（均 `≠ [0, 4, 8]`） | `[0, 3, 7]` / `[0, 4, 8]` | `b3_nocap_divergences` |
| 无上限 | `lead1Closed6`（6 段） | `[0, 5]` | `[0, 5]` / `[1, 6]` | `[0, 4]` / `[1, 5]`（均 `≠ [0, 5]`） | `b3_nocap_divergences` |

结论：把连接单元并回相邻块**不能**把双类单元方案还原回主干现行切法，原因有三层结构性差异：九段上双类方案故意拆成 3+3+3 而主干压成单个 `[0, 9]` 块；扩展上设计二拆为 `[前枢, 连接, 后枢]` 而主干默认九段把扩展整体包成一个块 `[0, 7]`；前导段上主干同级别直接报错停空而双类方案把前导段作为 `.conn` 保留下来。

---

## 四、C 项求值表与原文直接对应分析

记号约定：单元边 `[a,b):C` 表示含中枢块 `.center`，`[a,b):L` 表示连接单元 `.conn`；上层段 `[lo,hi]↑` 或 `[lo,hi]↓` 表示方向与价格区间；形状三元 `(A,J,R)` 依次表示 `(Alternating, Joined, AllUnitsNotReversed)`，以 `T/F` 简记；「第 1 层成核」列写 `firstSeedFrom` 与三段核区间 `[lo,hi]`，括注进第 2 层塔边列 `L1→2`（若无进层写 `无`）。下表每一行均有 `WitnessEval.lean` 中对应的 `decide +kernel` 定理担保。

### 4.1 C.1 扩展见证求值表

| 见证与特征 | 规则 | 层深 | 第 0 层单元列 / 主干切点 | 第 1 层段列 | 第 1 层成核与 `L1→2` | 形状 `(A,J,R)` |
|---|---|---|---|---|---|---|
| `dExpOnly7`<br>7 段 `Zigzag`<br>`[0,3,2,3,0,1,0,1]`<br>（`eval_c1_dExpOnly7`） | 主干 `sameLevel0` / `carryDef` / `noCap` | 参照 | `[0,3,6]` / `[0,7]` / `[0,4]` | `carryDef` 仅 1 段不成核 | 否 | 参照 |
| | 设计一 `d1SameLevel0` | 1 | `[0,3):C, [3,6):C` | `[0,3]↑, [0,3]↓` | 否（无） | `(T,T,T)` |
| | 设计一 `d1Carry` / `d1NoCap` | 1 | `[0,4):C, [4,5):L` | `[0,3]↑, [0,1]↑` | **否**（Z-5 破坏后枢，无） | `(F,F,T)` |
| | 设计二 `d2SameLevel0` | 1 | `[0,3):C, [3,6):C` | `[0,3]↑, [0,3]↓` | 否（无） | `(T,T,T)` |
| | **设计二 `d2Carry` / `d2NoCap`** | **2** | **`[0,3):C, [3,4):L, [4,7):C`** | **`[0,3]↑, [0,3]↓, [0,1]↑`** | **是**：核 `[0,1]`（`[0,3):C`） | **`(T,T,T)`** |
| `dPath2FailGe9`<br>9 段 `Zigzag`<br>`[1,0,1,0,2,0,3,2,3,2]`<br>（`eval_c1_dPath2FailGe9`） | 主干 `sameLevel0` / `carryDef` / `noCap` | 参照 | `[0,3,6,9]` / `[0,9]` / `[0,6]` | `carryDef` 仅 1 段不成核 | 否 | 参照 |
| | 设计一 `d1SameLevel0` | 1 | `[0,3):C, [3,6):C, [6,9):C` | `[0,1]↓, [0,3]↑, [2,3]↓` | 否（无） | `(T,T,T)` |
| | 设计一 `d1Carry` / `d1NoCap` | 1 | `[0,6):C, [6,7):L` | `[0,3]↓, [2,3]↓` | **否**（Z-5 破坏后枢，无） | `(F,F,F)` |
| | 设计二 `d2SameLevel0` | 1 | `[0,3):C, [3,6):C, [6,9):C` | `[0,1]↓, [0,3]↑, [2,3]↓` | 否（无） | `(T,T,T)` |
| | **设计二 `d2Carry` / `d2NoCap`** | **2** | **`[0,5):C, [5,6):L, [6,9):C`** | **`[0,2]↓, [0,3]↑, [2,3]↓`** | **是**：核 `[2,2]`（`[0,3):C`） | **`(T,T,T)`** |
| `exp10Strict`<br>10 段 `Zigzag`<br>`[0,3,2,3,0,1,0,1,0,5,4]`<br>（`eval_c1_exp10Strict`） | 主干 `sameLevel0` / `carryDef` / `noCap` | 参照 | `[0,3,6,9]` / `[0,7]` / `[0,4,9]` | `noCap` 仅 2 段不成核 | 否 | 参照 |
| | 设计一 `d1Carry` | 2 | `[0,4):C, [4,5):L, [5,9):C, [9,10):L` | `[0,3]↑, [0,1]↑, [0,5]↓, [4,5]↓` | 是：核 `[0,1]`（`[0,3):C, [3,4):L`） | `(F,F,F)` |
| | 设计一 `d1NoCap` | 1 | `[0,4):C, [4,5):L, [5,9):C, [9,10):L` | `[0,3]↑, [0,1]↑, [0,5]↓, [4,5]↓` | 是：核 `[0,1]`（未闭合，无） | `(F,F,F)` |
| | 设计二 `d2Carry` / `d2NoCap` | 2 | `[0,3):C, [3,4):L, [4,8):C, [8,9):L` | `[0,3]↑, [0,3]↓, [0,1]↑, [0,5]↑` | 是：核 `[0,1]`（`[0,4):C`） | `(F,F,T)` |
| `exp9Doctrine`<br>9 段 `Zigzag`<br>`[0,3,2,5,4,6,4,8,7,8]`<br>（`eval_c1_exp9Doctrine`） | 主干 `sameLevel0` / `carryDef` / `noCap` | 参照 | `[0,3,6,9]` / `[0,3,7]` / `[]` | `carryDef` 仅 2 段 | 否 | 参照 |
| | **设计一 `d1Carry`** | **2** | **`[0,3):C, [3,4):L, [4,7):C, [7,8):L`** | **`[0,5]↑, [4,5]↓, [4,8]↑, [7,8]↓`** | **是**：核 `[4,5]`（`[0,3):C, [3,4):L`） | **`(T,T,T)`** |
| | 设计一 `d1NoCap` | 0 | `[]`（未升层） | `[]` | 否 | 参照 |
| | 设计二 `d2Carry` | 2 | `[0,3):C, [3,6):C, [6,7):L` | `[0,5]↑, [4,6]↓, [4,8]↑` | 是：核 `[4,5]`（`[0,3):C`） | `(T,F,T)` |
| | 设计二 `d2NoCap` | 1 | `[0,3):C` | `[0,5]↑` | 否（无） | `(T,T,T)` |

**C.1 结论**：设计二在 7 段 `dExpOnly7` 与 9 段 `dPath2FailGe9` 上**严格实现了「前枢、连接、后枢」三个单元组成共端交替上层段列、按普通三单元重叠构成上层中枢**；而设计一在常规第三类离开（离开段触核、回试段脱核）的扩展见证上，因先弱延伸吸收离开段再按 Z-5 跳过回试段，恰把后枢首段吃掉，只有在首核末段即冲出核区间的 `exp9Doctrine` 上才能干净走出 `[前枢, 连接, 后枢]`。

### 4.2 C.2 前导段见证求值表

| 见证与特征 | 规则 | 层深 | 第 0 层单元列 / 主干切点 | 第 1 层段列 | 第 1 层成核与 `L1→2` | 形状 `(A,J,R)` |
|---|---|---|---|---|---|---|
| `lead1Witness`<br>4 段 `Zigzag`<br>`[1,0,3,2,3]`<br>（`eval_c2_lead1Witness`） | 主干三条规则 | 参照 | `[]` / `[]` / `[]` | `[]` | 否 | 参照 |
| | 设计一 `d1SameLevel0` | 1 | `[0,1):L, [1,4):C` | `[0,1]↓, [0,3]↑` | 否（无） | `(T,T,T)` |
| | 设计一 `d1Carry` / `d1NoCap` | 0 | 未升层（walk0 = `[0,1):L`） | `[]` | 否 | 参照 |
| | 设计二三条规则 | 1 | `[0,1):L, [1,4):C` | `[0,1]↓, [0,3]↑` | 否（无） | `(T,T,T)` |
| `lead1Closed6`<br>6 段 `Zigzag`<br>`[1,0,3,2,3,0,1]`<br>（`eval_c2_lead1Closed6_and_spurious_upgrade`） | 主干 `sameLevel0` / `carryDef` / `noCap` | 参照 | `[]` / `[0,5]` / `[0,5]` | `carryDef` / `noCap` 仅 1 段 | 否 | 参照 |
| | 设计一 `d1SameLevel0` | 1 | `[0,1):L, [1,4):C` | `[0,1]↓, [0,3]↑` | 否（无） | `(T,T,T)` |
| | 设计一 `d1Carry` / `d1NoCap` | 1 | `[0,1):L, [1,5):C, [5,6):L` | `[0,1]↓, [0,3]↑, [0,1]↑` | **伪成核 `[0,1]`**（未闭合，无） | `(F,F,T)` |
| | 设计二 `d2SameLevel0` | 1 | `[0,1):L, [1,4):C` | `[0,1]↓, [0,3]↑` | 否（无） | `(T,T,T)` |
| | **设计二 `d2Carry` / `d2NoCap`** | **2** | **`[0,1):L, [1,4):C, [4,5):L`** | **`[0,1]↓, [0,3]↑, [0,3]↓`** | **伪成核 `[0,1]` 且进第 2 层（`[0,3):C`）** | `(T,T,T)` |
| `lead2RevAlt5`<br>5 段非共端 `AltSeq`<br>两段前导（开放）<br>（`eval_c2_lead2_witnesses`） | 主干三条规则 | 参照 | `[]` / `[]` / `[]` | `[]` | 否 | 参照 |
| | 设计一 `d1SameLevel0` | 1 | `[0,1):L, [1,2):L, [2,5):C` | `[0,1]↓, [2,3]↑, [4,5]↓` | 否（无） | `(T,F,T)` |
| | 设计一 `d1Carry` | 0 | 未升层（walk0 = `[0,1):L, [1,2):L`） | `[]` | 否 | 参照 |
| | 设计二 `d2SameLevel0` / `d2Carry` | 1 | `[0,2):L, [2,5):C` | `[0,3]↓, [4,5]↓` | 否（无） | `(F,F,F)` |
| `lead2ClosedAlt7`<br>7 段非共端 `AltSeq`<br>两段前导（闭合）<br>（`eval_c2_lead2_witnesses`） | 主干 `sameLevel0` / `carryDef` / `noCap` | 参照 | `[]` / `[0,5]` / `[0,5]` | 1 段 | 否 | 参照 |
| | 设计一 `d1Carry` / `d1NoCap` | 1 | `[0,1):L, [1,2):L, [2,5):C, [5,6):L` | `[0,1]↓, [2,3]↑, [4,5]↓, [6,7]↑` | 否（无） | `(T,F,T)` |
| | 设计二 `d2Carry` | 1 | `[0,2):L, [2,5):C` | `[0,3]↓, [4,5]↓` | 否（无） | `(F,F,F)` |
| | 设计二 `d2NoCap` | 1 | `[0,2):L, [2,5):C, [5,6):L` | `[0,3]↓, [4,5]↓, [6,7]↑` | 否（无） | `(F,F,F)` |
| `twoConnZigzag10`<br>10 段 `Zigzag`<br>`[2,0,1,0,4,2,3,0,1,0,1]`<br>（`eval_c2_twoConnZigzag10`） | 设计一 `d1Carry` | 1 | `[0,4):C, [4,5):L, [5,6):L` | `[0,4]↓, [2,4]↓, [2,3]↑` | **伪成核 `[2,3]`**（单中枢配两连接） | `(F,F,F)` |
| | 设计二 `d2Carry` | 2 | `[0,3):C, [3,4):L, [4,7):C, [7,10):C` | `[0,2]↓, [0,4]↑, [0,4]↓, [0,1]↑` | 是：核 `[0,2]`（`[0,4):C`） | `(T,T,T)` |

**C.2 结论**：在 `Zigzag` 上由 `no_two_consecutive_nonseed_on_zigzag` 可知不可能出现两段前导段，单段前导 `1,0,3,2,3` 在设计二三套规则和设计一同级别规则下均自然拆为 `[0,1):L, [1,4):C]`；在非共端 `AltSeq` 的两段前导见证上，设计一保留两个单段 `.conn` 从而保住交替与不逆向，设计二合并为 `[0,2):L` 导致失交替与逆向。更关键的是 `lead1Closed6` 揭示的**单中枢伪升层**现象：`[0,1):L, [1,4):C, [4,5):L]` 在无类型标签的上层直接构成第 1 层中枢并进第 2 层。

### 4.3 C.3 九段见证求值表

| 见证与特征 | 规则 | 层深 | 第 0 层单元列 / 主干切点 | 第 1 层段列 | 第 1 层成核与 `L1→2` | 形状 `(A,J,R)` |
|---|---|---|---|---|---|---|
| `k6Pure9`<br>9 段同核 `Zigzag`<br>`[0,1,0,1,0,1,0,1,0,1]`<br>（`eval_c3_k6Pure9`） | 主干 `sameLevel0` / `carryDef` / `noCap` | 参照 | `[0,3,6,9]` / `[0,9]` / `[]` | `carryDef` 仅 1 段不成核 | 否 | 参照 |
| | 设计一 `d1SameLevel0` / `d1Carry` | 1 | `[0,3):C, [3,6):C, [6,9):C` | `[0,1]↑, [0,1]↓, [0,1]↑` | **是**：核 `[0,1]`（未闭合，无） | `(T,T,T)` |
| | 设计一 `d1NoCap` | 0 | `[]`（未升层） | `[]` | 否 | 参照 |
| | 设计二 `d2SameLevel0` | 1 | `[0,3):C, [3,6):C, [6,9):C` | `[0,1]↑, [0,1]↓, [0,1]↑` | **是**：核 `[0,1]`（深度 1 停层） | `(T,T,T)` |
| | **设计二 `d2Carry`** | **2** | **`[0,3):C, [3,6):C, [6,9):C`** | **`[0,1]↑, [0,1]↓, [0,1]↑`** | **是**：核 `[0,1]`（`[0,3):C`） | **`(T,T,T)`** |
| | 设计二 `d2NoCap` | 1 | `[0,9):C` | `[0,1]↑` | 否（不设九段上限，无） | `(T,T,T)` |
| `k6LastFail9`<br>9 段末组不成核 `Zigzag`<br>`[0,2,0,2,0,3,2,3,0,1]`<br>（`eval_c3_k6LastFail9`） | 主干 `sameLevel0` / `carryDef` / `noCap` | 参照 | `[0,3,6]` / `[0,9]` / `[]` | `carryDef` 仅 1 段 | 否 | 参照 |
| | 设计一 `d1SameLevel0` / `d1Carry` | 1 | `[0,3):C, [3,6):C, [6,7):L` | `[0,2]↑, [0,3]↓, [2,3]↑` | 核缩为单点 `[2,2]`（且丢弃 `s7, s8`，无） | `(T,F,T)` |
| | 设计一 `d1NoCap` | 0 | `[]`（未升层） | `[]` | 否 | 参照 |
| | 设计二 `d2SameLevel0` | 1 | `[0,3):C, [3,6):C` | `[0,2]↑, [0,3]↓` | 否（仅 2 段，无） | `(T,F,T)` |
| | **设计二 `d2Carry`** | **2** | **`[0,3):C, [3,6):C, [6,9):L`** | **`[0,2]↑, [0,3]↓, [0,3]↑`** | **是**：完整核 `[0,2]`（`[0,3):C`） | `(T,F,F)` |
| | 设计二 `d2NoCap` | 1 | `[0,9):C` | `[0,3]↑` | 否（无） | `(T,T,T)` |

**C.3 结论**：在纯九段 `k6Pure9` 上，两种设计的九段规则都把九段拆成三个 3 段 `.center` 并在第 1 层按普通三段重叠成核 `[0,1]`，而主干 `carryNineRule default` 只给第 1 层 1 段。在末组不成核 `k6LastFail9` 上，两种设计出现分叉：设计一坚持每组重算且只允许 1 段 `.conn`，丢弃了 `s7, s8` 并将上层核缩成单点 `[2,2]`；设计二把不成核的末三段记为 3 段 `.conn [6,9)`，完整覆盖 9 段且在第 1 层形成完整核 `[0,2]`（代价是该 3 段连接单元逆向）。

### 4.4 缠师原文直接对应评估与四步核对表

#### 原文四步核对（正本路径：`docs/chanlun/text/blog/`，固定提交 `405fb246`）

| 课号与行号 | 界线位置（`↑正文` 行号） | 行首注检查 | 行内注检查 | 权威归属 | 逐字摘引 |
|---|---|---|---|---|---|
| `020-第20课.md:34` | L34 < L94（界内） | 无 | 无 | **【正文】** | 「一个简单的例子就能区别以上的情况：例如，一个股票开盘立刻封涨停，那么，只能算是一分钟级别上出现了走势中枢的延伸，无论这个延伸有多长时间，都不可能产生更大级别的走势中枢。」 |
| `020-第20课.md:44` | L44 < L94（界内） | 无 | 无 | **【正文】** | 「缠中说禅走势级别延续定理二：更大级别缠中说禅走势中枢产生，当且仅当围绕连续两个同级别缠中说禅走势中枢产生的波动区间产生重叠。」 |
| `020-第20课.md:58` | L58 < L94（界内） | 无 | 无 | **【正文】** | 「缠中说禅走势中枢中心定理二：前后同级别的两个缠中说禅走势中枢，后GG<前DD，等价于下跌及其延续；后DD>前GG等价于上涨及其延续。后ZG<前ZD且后GG>=前DD，或后ZD>前ZG且后DD=<前GG，则等价于形成高级别的走势中枢。」 |
| `033-第33课.md:16` | L16 < L52（界内） | 无 | 无 | **【正文】** | 「例如，5分钟级别的中枢不断延伸，出现9段以上的1分钟次级别走势。站在30分钟级别的中枢角度，3个5分钟级别的走势重合就形成了，而9段以上的1分钟次级别走势，每3段构成一个5分钟的中枢，这样也就可以解释成这是一个30分钟的中枢。这种情况，只要对中枢延伸的数量进行限制，就可以消除多义性，一般来说，中枢的延伸不能超过5段，也就是一旦出现6段的延伸，加上形成中枢本身那三段，就构成更大级别的中枢了。」 |
| `038-第38课.md:18` | L18 < L44（界内） | 无 | 无 | **【正文】** | 「显然，一个好的分解，其分解规则下，必须保证分解的唯一性，否则这种分解就绝对不可能是好的分解。其中，最简单的就是进行同级别分解。所谓同级别分解，就是把所有走势按一固定级别的走势类型进行分解。」（注：`038:14` 与 `038:42` 为编者注，不采作正文依据） |
| `038-第38课.md:22` | L22 < L44（界内） | 无 | 无 | **【正文】** | 「注意，在这种同级别的分解中，是不需要中枢延伸或扩展的概念的，对30分钟来说，只要5分钟级别的三段上下上或下上下类型有价格区间的重合就构成中枢。如果这5分钟次级别延伸出（延伸成）6段，那么就当成两个30分钟盘整类型的连接，在这种分解中，是允许盘整+盘整情况的。」 |
| `038-第38课.md:24` | L24 < L44（界内） | 无 | 无 | **【正文】** | 「你完全可以采取这样的分解形式，就是只要某级别中进行同级别分解，而继续用中枢扩展、延伸等确定其次级别，这里只涉及一个组合规则的问题，而组合的规则，是为了方便操作以及判断，只要不违反连接的结合律以及分解的唯一性，就是允许的，而问题的关键在于是否明晰且易于操作。」 |
| `038-第38课.md:26` | L26 < L44（界内） | 无 | 无 | **【正文】** | 「因此，完全合理、不违反任何理论原则的，可以制定出这样的同级别分解规则：在某级别中，不定义中枢延伸，允许该级别上的盘整+盘整连接；与此同时，规定该级别以下的所有级别，都允许中枢延伸，不允许盘整+盘整连接；至于该级别以上级别，根本不考虑，因为所有走势都按该级别给分解了。」 |
| `038-第38课.md:28` | L28 < L44（界内） | 无 | 无 | **【正文】** | 「按照以上的同级别分解规则，用结合律很容易证明，这种分解下，其分解也是唯一的。这种分解，对于一种机械化操作十分有利。」 |
| `049-第49课.md:138` | L138 > L78（**界外**） | 无 | 无 | **【答疑 / 二级旁证】** | 「怎么会只有两个次级别？相应连接两个次级别的，包含一个第三类买点，所以肯定也是一个次级别，不就已经有了三个次级别？」（`zhongshu.md` Z-8 据此把连接段算第三个次级别单元，但须如实注明该句在 49 课正文界外，不属正文权威） |

#### 三处原文在双类接口下是否「直接对应，不绕弯」

1. **`033:16`（九段延伸）**：**有直接对应，但末组不成核时仍有分支抉择**。
   - 当九段的三组三段各自成核时（`k6Pure9`），设计一与设计二的九段规则都直接给出三个 3 段 `.center`，粗化到第 1 层恰为 3 段并在普通三段判据下成中枢，完全消除了主干 `carryNineRule default` 把 9 段压成 1 个上层段的绕弯。
   - 但 `033:16` 写的是「每 3 段构成一个 5 分钟的中枢」，在末组三段自身不成核（`k6LastFail9`）时原文并未涵盖：设计一严格按每组自验成核就会切碎并丢弃末两段；设计二借 `.conn` 容纳不成核末组才保住完整九段覆盖与完整上层核 `[0,2]`。
2. **`020:44` 与 `020:58`（走势级别延续定理二 / 中枢中心定理二）**：**设计二在常规第三类离开上高度直接，但整体尚未做到「充要等价、零绕弯」**。
   - 在常规离开与回试（`dExpOnly7`、`dPath2FailGe9`）上，设计二把离开段单列为 `.conn`，使上层自然变成 `[前枢, 连接, 后枢]`，按普通三单元重叠生成上层中枢，直接打通了主干 7 段无法拆 3 块的死结。
   - 但仍存在两处不对齐（绕弯或漏网）：
     - 第一，**充分性偏宽（假阳性）**：因为 `coarsenUnit` 抹平了 `UnitKind`，单个中枢配前后两段连接 `[.conn, .center, .conn]`（`lead1Closed6`）也会在上层按三段重叠成核，违反 `020:44` 要求「连续两个同级别走势中枢」的「当且仅当」；
     - 第二，**设计二在直接脱核 `exp9Doctrine` 上未析出连接段**，而设计一在 `dExpOnly7` / `dPath2FailGe9` 上因 Z-5 吃掉后枢首段直接失效。此外，将连接段算作第三个次级别单元的明确说法来自 `049:138`（答疑二级旁证），并非 20 课正文。
3. **`038` 课同级别分解（`038:18, 22, 24, 26, 28`）**：**基本直接对应，且精确支持「某层同级别、其下用延伸/扩展」的混合塔**。
   - `d1SameLevelRule d d1CarryRule` 与 `d2SameLevelRule d d2CarryRule` 直接对应 `038:24, 26` 的分层组合（`k < d` 跑延伸与九段，`k = d` 跑 3 段同级别不延伸、允许盘整+盘整，`k > d` 停止不再考虑更高级别），并且二者均已证明全局规范塔唯一性（呼应 `038:18, 28` 的唯一性要求）。
   - 唯一须说明的细微处是前导不成核段的处理：`038` 课正文未单独讨论起点首三段不成核的残段；设计一将其逐段记为 1 段 `.conn`（贴合 `operation.rs` 口径 S），设计二将其合并记为单个 `.conn`（右并后精确等于 `#2487` 候选 E-B）。

---

## 五、每条定理的陈述原文

本节逐字照抄 `Explore/ChanExplore/Units2493/` 五个模块全部 163 条公开定理的 Lean 原始陈述（不改写、不省略）。另外 49 条 `private theorem` 辅助引理（`Interface.lean` 7 条、`Design1.lean` 21 条、`Design2.lean` 21 条）已连同全部公开定理与编译器生成辅助方程共 713 项定理条目一并由 `AuditAxioms.lean` 完成全量公理审计，详见 `AXIOMS.log`。

### 5.1 `Interface.lean`（双类接口、五项接口律、局部规范塔与共享引理，60 条公开定理）

#### `coarsenUnit_singleton`（`Interface.lean:L58`）

```lean
theorem coarsenUnit_singleton (xs : List (Seg P)) (i : Nat) (hi : i < xs.length) (kd : UnitKind) :
    coarsenUnit xs i (i + 1) kd .firstSegment = some (xs[i]'hi)
```

#### `unitInterfaceLaws_of_clauses`（`Interface.lean:L187`）

```lean
theorem unitInterfaceLaws_of_clauses {r : UnitRule.{u}}
    (hc : ULawContracts r) (hk : ULawKindValid r)
    (ho : ULawOrderInvariant r) (hm : ULawMirrorInvariant r) (hst : ULawStable r) :
    UnitInterfaceLaws r
```

#### `unitMinBounds_of_kindValid`（`Interface.lean:L219`）

```lean
theorem unitMinBounds_of_kindValid {r : UnitRule.{u}} (hk : ULawKindValid r) :
    UnitMinBounds r
```

#### `mem_ends_unit`（`Interface.lean:L240`）

```lean
theorem mem_ends_unit (r : UnitRule.{u}) {k : Nat} {xs : List (Seg P)} {past : List UnitEdge}
    {i j sc : Nat} {kd : UnitKind} (h : (j, kd, sc) ∈ r.ends k xs past i) :
    i < j ∧ j ≤ xs.length ∧ r.rank k xs past i j kd = some sc
```

#### `ranked_mem_unit`（`Interface.lean:L257`）

```lean
theorem ranked_mem_unit (r : UnitRule.{u}) {k : Nat} {xs : List (Seg P)} {past : List UnitEdge}
    {i j sc : Nat} {kd : UnitKind} (hij : i < j) (hj : j ≤ xs.length)
    (hr : r.rank k xs past i j kd = some sc) :
    (j, kd, sc) ∈ r.ends k xs past i
```

#### `pref_info_unit`（`Interface.lean:L268`）

```lean
theorem pref_info_unit (r : UnitRule.{u}) {k : Nat} {xs : List (Seg P)} {past : List UnitEdge}
    {i j : Nat} {kd : UnitKind} (h : r.preferred k xs past i j kd = true) :
    ∃ sc, r.rank k xs past i j kd = some sc ∧ i < j ∧ j ≤ xs.length ∧
      ∀ e ∈ r.ends k xs past i, e.2.2 ≤ sc
```

#### `ends_unit_nodup_key`（`Interface.lean:L279`）

```lean
theorem ends_unit_nodup_key (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    (past : List UnitEdge) (i : Nat) :
    ((r.ends k xs past i).map fun p => (p.1, p.2.1)).Nodup
```

#### `det_at_unit`（`Interface.lean:L338`）

```lean
theorem det_at_unit (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    (past : List UnitEdge) (i : Nat)
    (hu : ∀ j1 k1 j2 k2, r.preferred k xs past i j1 k1 = true →
      r.preferred k xs past i j2 k2 = true → j1 = j2 ∧ k1 = k2)
    (hn : r.ends k xs past i ≠ []) :
    ((r.ends k xs past i).filter fun e => r.preferred k xs past i e.1 e.2.1).length = 1
```

#### `det_of_unique_rank`（`Interface.lean:L381`）

```lean
theorem det_of_unique_rank (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    (past : List UnitEdge) (i : Nat)
    (huniq : ∀ j1 k1 sc1 j2 k2 sc2,
      r.rank k xs past i j1 k1 = some sc1 →
      r.rank k xs past i j2 k2 = some sc2 → j1 = j2 ∧ k1 = k2)
    (hn : r.ends k xs past i ≠ []) :
    ((r.ends k xs past i).filter fun e => r.preferred k xs past i e.1 e.2.1).length = 1
```

#### `preferred_of_unique_rank`（`Interface.lean:L396`）

```lean
theorem preferred_of_unique_rank (r : UnitRule.{u}) {k : Nat} {xs : List (Seg P)}
    {past : List UnitEdge} {i j sc : Nat} {kd : UnitKind}
    (hij : i < j) (hj : j ≤ xs.length) (hr : r.rank k xs past i j kd = some sc)
    (huniq : ∀ j' kd' sc', r.rank k xs past i j' kd' = some sc' → j' = j ∧ kd' = kd) :
    r.preferred k xs past i j kd = true
```

#### `winner_mem_unit`（`Interface.lean:L412`）

```lean
theorem winner_mem_unit (r : UnitRule.{u}) {k : Nat} {xs : List (Seg P)} {past : List UnitEdge}
    {i j : Nat} {kd : UnitKind} (h : winnersUnit r k xs past i = [(j, kd)]) :
    ∃ sc, (j, kd, sc) ∈ r.ends k xs past i
```

#### `walkUnit_unique`（`Interface.lean:L430`）

```lean
theorem walkUnit_unique (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    {p i a b} (ha : WalkUnit r k xs p i a) (hb : WalkUnit r k xs p i b) : a = b
```

#### `walkUnit_exists`（`Interface.lean:L447`）

```lean
theorem walkUnit_exists (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    (hd : DeterministicUnitRule r) (p : List UnitEdge) (i : Nat) :
    ∃ es, WalkUnit r k xs p i es
```

#### `execWalkUnit_of_walkUnit`（`Interface.lean:L474`）

```lean
theorem execWalkUnit_of_walkUnit (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    {p i es} (w : WalkUnit r k xs p i es) {fuel : Nat} (hf : xs.length - i ≤ fuel) :
    execWalkUnit r k xs p i fuel = some es
```

#### `walkUnit_of_execWalkUnit`（`Interface.lean:L493`）

```lean
theorem walkUnit_of_execWalkUnit (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    {p i fuel es} (h : execWalkUnit r k xs p i fuel = some es) :
    WalkUnit r k xs p i es
```

#### `edgesOfMarksKinds_of_walk`（`Interface.lean:L546`）

```lean
theorem edgesOfMarksKinds_of_walk (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    {p i es} (w : WalkUnit r k xs p i es) :
    edgesOfMarksKinds (marksOfEdges i es) (kindsOfEdges es) = es
```

#### `deterministicUnits_of_walk`（`Interface.lean:L560`）

```lean
theorem deterministicUnits_of_walk (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    {es} (w : WalkUnit r k xs [] 0 es) :
    DeterministicUnits r k xs (marksOfEdges 0 es) (kindsOfEdges es) = true
```

#### `walk_of_deterministicUnits`（`Interface.lean:L612`）

```lean
theorem walk_of_deterministicUnits (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    {marks : List Nat} {kinds : List UnitKind}
    (h : DeterministicUnits r k xs marks kinds = true) :
    let es
```

#### `unique_local_unit_row`（`Interface.lean:L673`）

```lean
theorem unique_local_unit_row (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    {m1 m2 : List Nat} {k1 k2 : List UnitKind}
    (h1 : DeterministicUnits r k xs m1 k1 = true)
    (h2 : DeterministicUnits r k xs m2 k2 = true) :
    m1 = m2 ∧ k1 = k2
```

#### `walkUnit_size_center`（`Interface.lean:L684`）

```lean
theorem walkUnit_size_center (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    (hmin : UnitMinBounds r) {p i es} (w : WalkUnit r k xs p i es) (hi : i ≤ xs.length) :
    i + es.length + (if es.any (fun e => e.kind == .center) then 2 else 0) ≤ xs.length
```

#### `walkUnit_geometry`（`Interface.lean:L703`）

```lean
theorem walkUnit_geometry (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    (dir : CoarseDirPolicy) {p i es} (w : WalkUnit r k xs p i es) (hi : i ≤ xs.length) :
    (marksOfEdges i es).IsChain (· < ·) ∧
    (∀ a ∈ marksOfEdges i es, a ≤ xs.length) ∧
    ∃ bs, (((marksOfEdges i es).zip (marksOfEdges i es).tail).zip (kindsOfEdges es)).mapM
      (fun t => coarsenUnit xs t.1.1 t.1.2 t.2 dir) = some bs ∧
      bs.length = es.length
```

#### `rank_valid_unit`（`Interface.lean:L742`）

```lean
theorem rank_valid_unit (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    {marks : List Nat} {kinds : List UnitKind}
    (hc : DeterministicUnits r k xs marks kinds = true) :
    let es
```

#### `ascendUnits_info`（`Interface.lean:L872`）

```lean
theorem ascendUnits_info (s : Stage P) (raw lc : List Nat) (kinds lk : List UnitKind) (up : Stage P)
    (h : ascendUnits s dir raw kinds = some ((lc, lk), up)) :
    2 ≤ lc.length ∧ lk = kinds ∧ kinds.length + 1 = raw.length ∧
    raw = lc.map (fun i => s.raw[i]?.getD 0)
```

#### `lift_unit_row`（`Interface.lean:L902`）

```lean
theorem lift_unit_row (r : UnitRule.{u}) (k : Nat) (dir : CoarseDirPolicy)
    {s : Stage P} {n : Nat} (g : Good n s) {e : UnitEdge} {es : List UnitEdge}
    (w : WalkUnit r k s.items [] 0 (e :: es)) :
    ∃ (row : UnitChain n) (up : Stage P),
      row.anchoredZero ∧ (∀ x ∈ row.marks, x ∈ s.raw) ∧
      ascendUnits s dir row.marks row.kinds =
        some ((marksOfEdges 0 (e :: es), kindsOfEdges (e :: es)), up) ∧
      Good n up ∧ up.raw = row.marks ∧ up.items.length = (e :: es).length
```

#### `UnitFit.anch`（`Interface.lean:L963`）

```lean
theorem UnitFit.anch {n} {raw} {rows : List (UnitChain n)} (f : UnitFit raw rows) :
    ∀ row ∈ rows, row.anchoredZero
```

#### `UnitFit.nest`（`Interface.lean:L969`）

```lean
theorem UnitFit.nest {n} {raw} {rows : List (UnitChain n)} (f : UnitFit raw rows) :
    ∀ p ∈ rows.zip rows.tail, ∀ j ∈ p.2.marks, j ∈ p.1.marks
```

#### `unitChain_eq_of_fields`（`Interface.lean:L981`）

```lean
theorem unitChain_eq_of_fields {n : Nat} {a b : UnitChain n}
    (hm : a.marks = b.marks) (hk : a.kinds = b.kinds) : a = b
```

#### `nestedUnitCuts_eq_of_rows`（`Interface.lean:L985`）

```lean
theorem nestedUnitCuts_eq_of_rows {n : Nat} {a b : NestedUnitCuts n}
    (h : a.rows.map (fun r => (r.marks, r.kinds)) = b.rows.map (fun r => (r.marks, r.kinds))) :
    a = b
```

#### `unitTower_eq_of_sameUnits`（`Interface.lean:L1003`）

```lean
theorem unitTower_eq_of_sameUnits {a b : UnitLevelTower r dir base} (h : a.sameUnits b) : a = b
```

#### `runD1_unique`（`Interface.lean:L1022`）

```lean
theorem runD1_unique (r : UnitRule.{u}) {k : Nat} {s : Stage P} {a b}
    (ha : RunD1 r dir k s a) (hb : RunD1 r dir k s b) : a = b
```

#### `sameUnits_of_localCanonicalD1`（`Interface.lean:L1099`）

```lean
theorem sameUnits_of_localCanonicalD1 (a b : UnitLevelTower r dir base)
    (ha : IsLocalCanonicalD1 a = true) (hb : IsLocalCanonicalD1 b = true) :
    a.sameUnits b
```

#### `d1_localCanonical_exists_unique`（`Interface.lean:L1155`）

```lean
theorem d1_localCanonical_exists_unique (hd : DeterministicUnitRule r) (hmin : UnitMinBounds r) :
    ∃ a : LocalCanonicalDecompD1 r dir base,
      ∀ b : LocalCanonicalDecompD1 r dir base, a = b
```

#### `initial_nonempty_unit`（`Interface.lean:L1182`）

```lean
theorem initial_nonempty_unit (r : UnitRule.{u}) (k : Nat) {s : Stage P} {raw lc : List Nat}
    {kinds lk : List UnitKind} {up : Stage P}
    (hs : ascendUnits s dir raw kinds = some ((lc, lk), up))
    (hc : DeterministicUnits r k s.items lc lk = true) :
    r.ends k s.items [] 0 ≠ []
```

#### `runD2_unique`（`Interface.lean:L1194`）

```lean
theorem runD2_unique (r : UnitRule.{u}) {k : Nat} {s : Stage P} {a b}
    (ha : RunD2 r dir k s a) (hb : RunD2 r dir k s b) : a = b
```

#### `sameUnits_of_localCanonicalD2`（`Interface.lean:L1246`）

```lean
theorem sameUnits_of_localCanonicalD2 (a b : UnitLevelTower r dir base)
    (ha : IsLocalCanonicalD2 a = true) (hb : IsLocalCanonicalD2 b = true) :
    a.sameUnits b
```

#### `d2_localCanonical_exists_unique`（`Interface.lean:L1297`）

```lean
theorem d2_localCanonical_exists_unique (hd : DeterministicUnitRule r)
    (hmin : UnitMinBounds r) (hcen : HasCenterIfNonEmpty r) :
    ∃ a : LocalCanonicalDecompD2 r dir base,
      ∀ b : LocalCanonicalDecompD2 r dir base, a = b
```

#### `canSeedCenter_eq_window3_isSome`（`Interface.lean:L1321`）

```lean
theorem canSeedCenter_eq_window3_isSome (xs : List (Seg A)) (i : Nat) :
    CanSeedCenter xs i = (Center.window? xs i (i + 3)).isSome
```

#### `canSeedCenter_mapEmb`（`Interface.lean:L1347`）

```lean
theorem canSeedCenter_mapEmb (f : OrderEmb A B) (xs : List (Seg A)) (i : Nat) :
    CanSeedCenter (xs.map (Seg.mapEmb f)) i = CanSeedCenter xs i
```

#### `canSeedCenter_dual`（`Interface.lean:L1352`）

```lean
theorem canSeedCenter_dual (xs : List (Seg A)) (i : Nat) :
    CanSeedCenter (xs.map dualSeg) i = CanSeedCenter xs i
```

#### `canSeedCenter_prefix`（`Interface.lean:L1357`）

```lean
theorem canSeedCenter_prefix {xs ys : List (Seg A)} (h : xs <+: ys) {i : Nat}
    (hb : i + 3 ≤ xs.length) : CanSeedCenter ys i = CanSeedCenter xs i
```

#### `noSeedInside_of_len_lt3`（`Interface.lean:L1361`）

```lean
theorem noSeedInside_of_len_lt3 (xs : List (Seg A)) {i j : Nat} (hlt : j < i + 3) :
    noSeedInside xs i j = true
```

#### `noSeedInside_of_three_false`（`Interface.lean:L1367`）

```lean
theorem noSeedInside_of_three_false (xs : List (Seg A)) {i : Nat}
    (hf : CanSeedCenter xs i = false) :
    noSeedInside xs i (i + 3) = true
```

#### `noSeedInside_of_firstSeedFrom`（`Interface.lean:L1373`）

```lean
theorem noSeedInside_of_firstSeedFrom {xs : List (Seg A)} {i s : Nat}
    (h : firstSeedFrom xs i = some s) :
    noSeedInside xs i s = true
```

#### `hasSeedInside_of_start`（`Interface.lean:L1388`）

```lean
theorem hasSeedInside_of_start (xs : List (Seg A)) {i j : Nat}
    (h3 : i + 3 ≤ j) (hseed : CanSeedCenter xs i = true) :
    hasSeedInside xs i j = true
```

#### `extRun_prefix_of_lt`（`Interface.lean:L1397`）

```lean
theorem extRun_prefix_of_lt {xs ys : List (Seg A)} (h : xs <+: ys) {s : Nat}
    (hseed : CanSeedCenter xs s = true) (hlt : s + extRun xs s < xs.length) :
    extRun ys s = extRun xs s
```

#### `window?_extRun_of_canSeed`（`Interface.lean:L1468`）

```lean
theorem window?_extRun_of_canSeed {xs : List (Seg A)} {s : Nat}
    (h : CanSeedCenter xs s = true) :
    3 ≤ extRun xs s ∧ s + extRun xs s ≤ xs.length ∧
    (Center.window? xs s (s + extRun xs s)).isSome = true
```

#### `window?_le_extRun_of_canSeed`（`Interface.lean:L1539`）

```lean
theorem window?_le_extRun_of_canSeed {xs : List (Seg A)} {s j : Nat}
    (h : CanSeedCenter xs s = true) (h3 : s + 3 ≤ j) (hj : j ≤ s + extRun xs s) :
    (Center.window? xs s j).isSome = true
```

#### `window9_iff_extRun_ge9`（`Interface.lean:L1573`）

```lean
theorem window9_iff_extRun_ge9 (xs : List (Seg A)) (s : Nat) :
    (Center.window? xs s (s + 9)).isSome = true ↔ CanSeedCenter xs s = true ∧ 9 ≤ extRun xs s
```

#### `breaksWithLeaveConn_mapEmb`（`Interface.lean:L1648`）

```lean
theorem breaksWithLeaveConn_mapEmb (f : OrderEmb A B) (xs : List (Seg A)) (s e : Nat) :
    breaksWithLeaveConn (xs.map (Seg.mapEmb f)) s e = breaksWithLeaveConn xs s e
```

#### `breaksWithLeaveConn_dual`（`Interface.lean:L1657`）

```lean
theorem breaksWithLeaveConn_dual (xs : List (Seg A)) (s e : Nat) :
    breaksWithLeaveConn (xs.map dualSeg) s e = breaksWithLeaveConn xs s e
```

#### `breaksWithLeaveConn_prefix`（`Interface.lean:L1667`）

```lean
theorem breaksWithLeaveConn_prefix {xs ys : List (Seg A)} (h : xs <+: ys) {s e : Nat}
    (he : e < xs.length) :
    breaksWithLeaveConn ys s e = breaksWithLeaveConn xs s e
```

#### `firstBreakLeave?_bounds`（`Interface.lean:L1709`）

```lean
theorem firstBreakLeave?_bounds {xs : List (Seg A)} {seed k : Nat} {req : Bool}
    (h : firstBreakLeave? xs seed req = some k) :
    seed + 3 ≤ k ∧ k + 1 < xs.length
```

#### `firstOnlineBreakLeave?_bounds`（`Interface.lean:L1738`）

```lean
theorem firstOnlineBreakLeave?_bounds {xs : List (Seg A)} {seed k : Nat} {req : Bool}
    (h : firstOnlineBreakLeave? xs seed req = some k) :
    seed + 3 ≤ k ∧ k + 1 < xs.length
```

#### `firstBreakLeave?_mapEmb`（`Interface.lean:L1747`）

```lean
theorem firstBreakLeave?_mapEmb (f : OrderEmb A B) (xs : List (Seg A)) (seed : Nat) (req : Bool) :
    firstBreakLeave? (xs.map (Seg.mapEmb f)) seed req = firstBreakLeave? xs seed req
```

#### `firstOnlineBreakLeave?_mapEmb`（`Interface.lean:L1778`）

```lean
theorem firstOnlineBreakLeave?_mapEmb (f : OrderEmb A B) (xs : List (Seg A))
    (seed : Nat) (req : Bool) :
    firstOnlineBreakLeave? (xs.map (Seg.mapEmb f)) seed req =
      firstOnlineBreakLeave? xs seed req
```

#### `firstBreakLeave?_dual`（`Interface.lean:L1787`）

```lean
theorem firstBreakLeave?_dual (xs : List (Seg A)) (seed : Nat) (req : Bool) :
    firstBreakLeave? (xs.map dualSeg) seed req = firstBreakLeave? xs seed req
```

#### `firstOnlineBreakLeave?_dual`（`Interface.lean:L1825`）

```lean
theorem firstOnlineBreakLeave?_dual (xs : List (Seg A)) (seed : Nat) (req : Bool) :
    firstOnlineBreakLeave? (xs.map dualSeg) seed req = firstOnlineBreakLeave? xs seed req
```

#### `firstOnlineBreakLeave?_prefix`（`Interface.lean:L1832`）

```lean
theorem firstOnlineBreakLeave?_prefix {xs ys : List (Seg A)} (h : xs <+: ys)
    {seed k : Nat} {req : Bool}
    (hs : firstOnlineBreakLeave? xs seed req = some k) :
    firstOnlineBreakLeave? ys seed req = some k
```

#### `firstBreakOrExpand?_lt_len`（`Interface.lean:L1852`）

```lean
theorem firstBreakOrExpand?_lt_len {xs : List (Seg A)} {seed cutEnd : Nat} {req tag : Bool}
    (h : firstBreakOrExpand? xs seed req = some (cutEnd, tag)) :
    seed + 3 ≤ cutEnd ∧ cutEnd < xs.length
```

#### `firstOnlineBreakOrExpand?_lt_len`（`Interface.lean:L1879`）

```lean
theorem firstOnlineBreakOrExpand?_lt_len {xs : List (Seg A)} {seed cutEnd : Nat} {req tag : Bool}
    (h : firstOnlineBreakOrExpand? xs seed req = some (cutEnd, tag)) :
    seed + 3 ≤ cutEnd ∧ cutEnd < xs.length
```

### 5.2 `Design1.lean`（设计一：贴近旧教义与旧横向扫描，33 条公开定理）

#### `d1SameLevel_det`（`Design1.lean:L103`）

```lean
theorem d1SameLevel_det (d : Nat) (sub : UnitRule.{u}) (hs : DeterministicUnitRule sub) :
    DeterministicUnitRule (d1SameLevelRule d sub)
```

#### `d1SameLevel_zero_det`（`Design1.lean:L129`）

```lean
theorem d1SameLevel_zero_det (sub : UnitRule.{u}) :
    DeterministicUnitRule (d1SameLevelRule 0 sub)
```

#### `d1SameLevel_contracts`（`Design1.lean:L152`）

```lean
theorem d1SameLevel_contracts (d : Nat) (sub : UnitRule.{u}) (hsub : ULawContracts sub) :
    ULawContracts (d1SameLevelRule d sub)
```

#### `d1SameLevel_kindValid`（`Design1.lean:L171`）

```lean
theorem d1SameLevel_kindValid (d : Nat) (sub : UnitRule.{u}) (hsub : ULawKindValid sub) :
    ULawKindValid (d1SameLevelRule d sub)
```

#### `d1SameLevel_orderInvariant`（`Design1.lean:L191`）

```lean
theorem d1SameLevel_orderInvariant (d : Nat) (sub : UnitRule.{u}) (hsub : ULawOrderInvariant sub) :
    ULawOrderInvariant (d1SameLevelRule d sub)
```

#### `d1SameLevel_mirrorInvariant`（`Design1.lean:L198`）

```lean
theorem d1SameLevel_mirrorInvariant (d : Nat) (sub : UnitRule.{u}) (hsub : ULawMirrorInvariant sub) :
    ULawMirrorInvariant (d1SameLevelRule d sub)
```

#### `d1SameLevel_stable`（`Design1.lean:L205`）

```lean
theorem d1SameLevel_stable (d : Nat) (sub : UnitRule.{u}) (hsub : ULawStable sub) :
    ULawStable (d1SameLevelRule d sub)
```

#### `d1SameLevel_interfaceLaws`（`Design1.lean:L242`）

```lean
theorem d1SameLevel_interfaceLaws (d : Nat) (sub : UnitRule.{u})
    (hc : ULawContracts sub) (hk : ULawKindValid sub)
    (ho : ULawOrderInvariant sub) (hm : ULawMirrorInvariant sub) (hst : ULawStable sub) :
    UnitInterfaceLaws (d1SameLevelRule d sub)
```

#### `d1SameLevel_zero_interfaceLaws`（`Design1.lean:L253`）

```lean
theorem d1SameLevel_zero_interfaceLaws (sub : UnitRule.{u}) :
    UnitInterfaceLaws (d1SameLevelRule 0 sub)
```

#### `d1SameLevel_zero_minBounds`（`Design1.lean:L321`）

```lean
theorem d1SameLevel_zero_minBounds (sub : UnitRule.{u}) :
    UnitMinBounds (d1SameLevelRule 0 sub)
```

#### `d1SameLevel_zero_tower_unique`（`Design1.lean:L342`）

```lean
theorem d1SameLevel_zero_tower_unique {P : Type u} [LinearOrder P] {dir : CoarseDirPolicy}
    {base : AltSeq P} (sub : UnitRule.{u}) :
    ∃ a : LocalCanonicalDecompD1 (d1SameLevelRule 0 sub) dir base,
      ∀ b : LocalCanonicalDecompD1 (d1SameLevelRule 0 sub) dir base, a = b
```

#### `d1Carry_det`（`Design1.lean:L618`）

```lean
theorem d1Carry_det : DeterministicUnitRule d1CarryRule.{u}
```

#### `d1Carry_contracts`（`Design1.lean:L636`）

```lean
theorem d1Carry_contracts : ULawContracts d1CarryRule.{u}
```

#### `d1Carry_kindValid`（`Design1.lean:L650`）

```lean
theorem d1Carry_kindValid : ULawKindValid d1CarryRule.{u}
```

#### `d1Carry_orderInvariant`（`Design1.lean:L665`）

```lean
theorem d1Carry_orderInvariant : ULawOrderInvariant d1CarryRule.{u}
```

#### `d1Carry_mirrorInvariant`（`Design1.lean:L669`）

```lean
theorem d1Carry_mirrorInvariant : ULawMirrorInvariant d1CarryRule.{u}
```

#### `d1Carry_stable`（`Design1.lean:L673`）

```lean
theorem d1Carry_stable : ULawStable d1CarryRule.{u}
```

#### `d1Carry_interfaceLaws`（`Design1.lean:L708`）

```lean
theorem d1Carry_interfaceLaws : UnitInterfaceLaws d1CarryRule.{u}
```

#### `d1Carry_minBounds`（`Design1.lean:L713`）

```lean
theorem d1Carry_minBounds : UnitMinBounds d1CarryRule.{u}
```

#### `d1Carry_tower_unique`（`Design1.lean:L717`）

```lean
theorem d1Carry_tower_unique {P : Type u} [LinearOrder P] {dir : CoarseDirPolicy}
    {base : AltSeq P} :
    ∃ a : LocalCanonicalDecompD1 d1CarryRule.{u} dir base,
      ∀ b : LocalCanonicalDecompD1 d1CarryRule.{u} dir base, a = b
```

#### `d1SameLevel_carry_interfaceLaws`（`Design1.lean:L724`）

```lean
theorem d1SameLevel_carry_interfaceLaws (d : Nat) :
    UnitInterfaceLaws (d1SameLevelRule d d1CarryRule.{u})
```

#### `d1SameLevel_carry_tower_unique`（`Design1.lean:L730`）

```lean
theorem d1SameLevel_carry_tower_unique {P : Type u} [LinearOrder P] {dir : CoarseDirPolicy}
    {base : AltSeq P} (d : Nat) :
    ∃ a : LocalCanonicalDecompD1 (d1SameLevelRule d d1CarryRule.{u}) dir base,
      ∀ b : LocalCanonicalDecompD1 (d1SameLevelRule d d1CarryRule.{u}) dir base, a = b
```

#### `d1NoCap_det`（`Design1.lean:L925`）

```lean
theorem d1NoCap_det : DeterministicUnitRule d1NoCapRule
```

#### `d1NoCap_contracts`（`Design1.lean:L943`）

```lean
theorem d1NoCap_contracts : ULawContracts d1NoCapRule
```

#### `d1NoCap_kindValid`（`Design1.lean:L957`）

```lean
theorem d1NoCap_kindValid : ULawKindValid d1NoCapRule
```

#### `d1NoCap_orderInvariant`（`Design1.lean:L972`）

```lean
theorem d1NoCap_orderInvariant : ULawOrderInvariant d1NoCapRule
```

#### `d1NoCap_mirrorInvariant`（`Design1.lean:L976`）

```lean
theorem d1NoCap_mirrorInvariant : ULawMirrorInvariant d1NoCapRule
```

#### `d1NoCap_stable`（`Design1.lean:L980`）

```lean
theorem d1NoCap_stable : ULawStable d1NoCapRule
```

#### `d1NoCap_interfaceLaws`（`Design1.lean:L1015`）

```lean
theorem d1NoCap_interfaceLaws : UnitInterfaceLaws d1NoCapRule
```

#### `d1NoCap_minBounds`（`Design1.lean:L1020`）

```lean
theorem d1NoCap_minBounds : UnitMinBounds d1NoCapRule
```

#### `d1NoCap_tower_unique`（`Design1.lean:L1023`）

```lean
theorem d1NoCap_tower_unique {P : Type} [LinearOrder P] {dir : CoarseDirPolicy}
    {base : AltSeq P} :
    ∃ a : LocalCanonicalDecompD1 d1NoCapRule dir base,
      ∀ b : LocalCanonicalDecompD1 d1NoCapRule dir base, a = b
```

#### `d1_noCenter3_not_hasCenterIfNonEmpty`（`Design1.lean:L1047`）

```lean
theorem d1_noCenter3_not_hasCenterIfNonEmpty :
    (d1SameLevelRule 0 d1CarryRule).ends 0 noCenter3Base.items [] 0 = [(1, .conn, 0)] ∧
    d1CarryRule.ends 0 noCenter3Base.items [] 0 = [(1, .conn, 0)] ∧
    execWalkUnit (d1SameLevelRule 0 d1CarryRule) 0 noCenter3Base.items [] 0 4 =
      some [⟨0, 1, .conn⟩] ∧
    evalUnitTowerD1 (d1SameLevelRule 0 d1CarryRule) noCenter3Base = [] ∧
    evalUnitTowerD1 d1CarryRule noCenter3Base = []
```

#### `d1SameLevel0_not_hasCenterIfNonEmpty`（`Design1.lean:L1056`）

```lean
theorem d1SameLevel0_not_hasCenterIfNonEmpty :
    ¬ HasCenterIfNonEmpty (d1SameLevelRule 0 d1CarryRule.{0})
```

### 5.3 `Design2.lean`（设计二：数学最简，保持主干顶层停层口径，38 条公开定理）

#### `firstSeedFrom_eq_self_of_canSeed`（`Design2.lean:L37`）

```lean
theorem firstSeedFrom_eq_self_of_canSeed {xs : List (Seg A)} {s : Nat}
    (h : CanSeedCenter xs s = true) :
    firstSeedFrom xs s = some s
```

#### `firstSeedFrom_bounds`（`Design2.lean:L51`）

```lean
theorem firstSeedFrom_bounds {xs : List (Seg A)} {i s : Nat}
    (h : firstSeedFrom xs i = some s) :
    i ≤ s ∧ s + 3 ≤ xs.length ∧ CanSeedCenter xs s = true
```

#### `d2SameLevel_det`（`Design2.lean:L132`）

```lean
theorem d2SameLevel_det (d : Nat) (sub : UnitRule.{u}) (hs : DeterministicUnitRule sub) :
    DeterministicUnitRule (d2SameLevelRule d sub)
```

#### `d2SameLevel_zero_det`（`Design2.lean:L158`）

```lean
theorem d2SameLevel_zero_det (sub : UnitRule.{u}) :
    DeterministicUnitRule (d2SameLevelRule 0 sub)
```

#### `d2SameLevel_contracts`（`Design2.lean:L181`）

```lean
theorem d2SameLevel_contracts (d : Nat) (sub : UnitRule.{u}) (hsub : ULawContracts sub) :
    ULawContracts (d2SameLevelRule d sub)
```

#### `d2SameLevel_kindValid`（`Design2.lean:L200`）

```lean
theorem d2SameLevel_kindValid (d : Nat) (sub : UnitRule.{u}) (hsub : ULawKindValid sub) :
    ULawKindValid (d2SameLevelRule d sub)
```

#### `d2SameLevel_orderInvariant`（`Design2.lean:L220`）

```lean
theorem d2SameLevel_orderInvariant (d : Nat) (sub : UnitRule.{u}) (hsub : ULawOrderInvariant sub) :
    ULawOrderInvariant (d2SameLevelRule d sub)
```

#### `d2SameLevel_mirrorInvariant`（`Design2.lean:L227`）

```lean
theorem d2SameLevel_mirrorInvariant (d : Nat) (sub : UnitRule.{u}) (hsub : ULawMirrorInvariant sub) :
    ULawMirrorInvariant (d2SameLevelRule d sub)
```

#### `d2SameLevel_stable`（`Design2.lean:L234`）

```lean
theorem d2SameLevel_stable (d : Nat) (sub : UnitRule.{u}) (hsub : ULawStable sub) :
    ULawStable (d2SameLevelRule d sub)
```

#### `d2SameLevel_interfaceLaws`（`Design2.lean:L270`）

```lean
theorem d2SameLevel_interfaceLaws (d : Nat) (sub : UnitRule.{u})
    (hc : ULawContracts sub) (hk : ULawKindValid sub)
    (ho : ULawOrderInvariant sub) (hm : ULawMirrorInvariant sub) (hst : ULawStable sub) :
    UnitInterfaceLaws (d2SameLevelRule d sub)
```

#### `d2SameLevel_zero_interfaceLaws`（`Design2.lean:L281`）

```lean
theorem d2SameLevel_zero_interfaceLaws (sub : UnitRule.{u}) :
    UnitInterfaceLaws (d2SameLevelRule 0 sub)
```

#### `d2SameLevel_zero_minBounds`（`Design2.lean:L348`）

```lean
theorem d2SameLevel_zero_minBounds (sub : UnitRule.{u}) :
    UnitMinBounds (d2SameLevelRule 0 sub)
```

#### `d2SameLevel_hasCenterIfNonEmpty`（`Design2.lean:L394`）

```lean
theorem d2SameLevel_hasCenterIfNonEmpty (d : Nat) (sub : UnitRule.{u})
    (hsub : HasCenterIfNonEmpty sub) :
    HasCenterIfNonEmpty (d2SameLevelRule d sub)
```

#### `d2SameLevel_zero_hasCenterIfNonEmpty`（`Design2.lean:L455`）

```lean
theorem d2SameLevel_zero_hasCenterIfNonEmpty (sub : UnitRule.{u}) :
    HasCenterIfNonEmpty (d2SameLevelRule 0 sub)
```

#### `d2SameLevel_zero_tower_unique`（`Design2.lean:L503`）

```lean
theorem d2SameLevel_zero_tower_unique {P : Type u} [LinearOrder P] {dir : CoarseDirPolicy}
    {base : AltSeq P} (sub : UnitRule.{u}) :
    ∃ a : LocalCanonicalDecompD2 (d2SameLevelRule 0 sub) dir base,
      ∀ b : LocalCanonicalDecompD2 (d2SameLevelRule 0 sub) dir base, a = b
```

#### `d2SameLevel_zero_no_adj_conn`（`Design2.lean:L513`）

```lean
theorem d2SameLevel_zero_no_adj_conn {P : Type u} [LinearOrder P] (sub : UnitRule.{u})
    (k : Nat) (xs : List (Seg P)) {p : List UnitEdge} {i : Nat} {es : List UnitEdge}
    (w : WalkUnit (d2SameLevelRule 0 sub) k xs p i es) :
    es.IsChain (fun a b => ¬ (a.kind = .conn ∧ b.kind = .conn))
```

#### `d2Carry_det`（`Design2.lean:L856`）

```lean
theorem d2Carry_det : DeterministicUnitRule d2CarryRule.{u}
```

#### `d2Carry_contracts`（`Design2.lean:L874`）

```lean
theorem d2Carry_contracts : ULawContracts d2CarryRule.{u}
```

#### `d2Carry_kindValid`（`Design2.lean:L888`）

```lean
theorem d2Carry_kindValid : ULawKindValid d2CarryRule.{u}
```

#### `d2Carry_orderInvariant`（`Design2.lean:L903`）

```lean
theorem d2Carry_orderInvariant : ULawOrderInvariant d2CarryRule.{u}
```

#### `d2Carry_mirrorInvariant`（`Design2.lean:L907`）

```lean
theorem d2Carry_mirrorInvariant : ULawMirrorInvariant d2CarryRule.{u}
```

#### `d2Carry_stable`（`Design2.lean:L911`）

```lean
theorem d2Carry_stable : ULawStable d2CarryRule.{u}
```

#### `d2Carry_interfaceLaws`（`Design2.lean:L946`）

```lean
theorem d2Carry_interfaceLaws : UnitInterfaceLaws d2CarryRule.{u}
```

#### `d2Carry_minBounds`（`Design2.lean:L951`）

```lean
theorem d2Carry_minBounds : UnitMinBounds d2CarryRule.{u}
```

#### `d2Carry_hasCenterIfNonEmpty`（`Design2.lean:L954`）

```lean
theorem d2Carry_hasCenterIfNonEmpty : HasCenterIfNonEmpty d2CarryRule.{u}
```

#### `d2Carry_tower_unique`（`Design2.lean:L1027`）

```lean
theorem d2Carry_tower_unique {P : Type u} [LinearOrder P] {dir : CoarseDirPolicy}
    {base : AltSeq P} :
    ∃ a : LocalCanonicalDecompD2 d2CarryRule.{u} dir base,
      ∀ b : LocalCanonicalDecompD2 d2CarryRule.{u} dir base, a = b
```

#### `d2SameLevel_carry_interfaceLaws`（`Design2.lean:L1034`）

```lean
theorem d2SameLevel_carry_interfaceLaws (d : Nat) :
    UnitInterfaceLaws (d2SameLevelRule d d2CarryRule.{u})
```

#### `d2SameLevel_carry_tower_unique`（`Design2.lean:L1040`）

```lean
theorem d2SameLevel_carry_tower_unique {P : Type u} [LinearOrder P] {dir : CoarseDirPolicy}
    {base : AltSeq P} (d : Nat) :
    ∃ a : LocalCanonicalDecompD2 (d2SameLevelRule d d2CarryRule.{u}) dir base,
      ∀ b : LocalCanonicalDecompD2 (d2SameLevelRule d d2CarryRule.{u}) dir base, a = b
```

#### `d2NoCap_det`（`Design2.lean:L1251`）

```lean
theorem d2NoCap_det : DeterministicUnitRule d2NoCapRule
```

#### `d2NoCap_contracts`（`Design2.lean:L1269`）

```lean
theorem d2NoCap_contracts : ULawContracts d2NoCapRule
```

#### `d2NoCap_kindValid`（`Design2.lean:L1283`）

```lean
theorem d2NoCap_kindValid : ULawKindValid d2NoCapRule
```

#### `d2NoCap_orderInvariant`（`Design2.lean:L1298`）

```lean
theorem d2NoCap_orderInvariant : ULawOrderInvariant d2NoCapRule
```

#### `d2NoCap_mirrorInvariant`（`Design2.lean:L1302`）

```lean
theorem d2NoCap_mirrorInvariant : ULawMirrorInvariant d2NoCapRule
```

#### `d2NoCap_stable`（`Design2.lean:L1306`）

```lean
theorem d2NoCap_stable : ULawStable d2NoCapRule
```

#### `d2NoCap_interfaceLaws`（`Design2.lean:L1341`）

```lean
theorem d2NoCap_interfaceLaws : UnitInterfaceLaws d2NoCapRule
```

#### `d2NoCap_minBounds`（`Design2.lean:L1346`）

```lean
theorem d2NoCap_minBounds : UnitMinBounds d2NoCapRule
```

#### `d2NoCap_hasCenterIfNonEmpty`（`Design2.lean:L1349`）

```lean
theorem d2NoCap_hasCenterIfNonEmpty : HasCenterIfNonEmpty d2NoCapRule
```

#### `d2NoCap_tower_unique`（`Design2.lean:L1413`）

```lean
theorem d2NoCap_tower_unique {P : Type} [LinearOrder P] {dir : CoarseDirPolicy}
    {base : AltSeq P} :
    ∃ a : LocalCanonicalDecompD2 d2NoCapRule dir base,
      ∀ b : LocalCanonicalDecompD2 d2NoCapRule dir base, a = b
```

### 5.4 `ShapeAndRelation.lean`（B.2 上层形状定理与反例、B.3 与主干规则关系，22 条公开定理）

#### `alternatingBool_eq_true_iff`（`ShapeAndRelation.lean:L100`）

```lean
theorem alternatingBool_eq_true_iff {ys : List (Seg P)} :
    alternatingBool ys = true ↔ Alternating ys
```

#### `joinedBool_eq_true_iff`（`ShapeAndRelation.lean:L112`）

```lean
theorem joinedBool_eq_true_iff {ys : List (Seg P)} :
    joinedBool ys = true ↔ Joined ys
```

#### `allUnitsNotReversedBool_eq_true_iff`（`ShapeAndRelation.lean:L117`）

```lean
theorem allUnitsNotReversedBool_eq_true_iff {xs : List (Seg P)} {es : List UnitEdge} :
    allUnitsNotReversedBool xs es = true ↔ AllUnitsNotReversed xs es
```

#### `alternating_dir_at`（`ShapeAndRelation.lean:L148`）

```lean
theorem alternating_dir_at {xs : List (Seg P)} (halt : Alternating xs)
    {i : Nat} (hi : i < xs.length) (h0 : 0 < xs.length) :
    xs[i].dir = if i % 2 = 0 then xs[0].dir else xs[0].dir.flip
```

#### `coarsenUnit_dir`（`ShapeAndRelation.lean:L170`）

```lean
theorem coarsenUnit_dir {xs : List (Seg P)} {i j : Nat} {kd : UnitKind} {u : Seg P}
    (hc : coarsenUnit xs i j kd .firstSegment = some u) :
    ∃ (hi : i < xs.length), u.dir = (xs[i]'hi).dir
```

#### `coarsenUnit_alternating_iff_nonfinalOdd`（`ShapeAndRelation.lean:L194`）

```lean
theorem coarsenUnit_alternating_iff_nonfinalOdd {xs : List (Seg P)} {es : List UnitEdge}
    {up : List (Seg P)} (halt : Alternating xs) (hcont : ContiguousEdges xs es)
    (hco : coarsenEdges xs es = some up) :
    Alternating up ↔ NonfinalOdd es
```

#### `atomic_unit_notReversed`（`ShapeAndRelation.lean:L292`）

```lean
theorem atomic_unit_notReversed (xs : List (Seg P)) (i : Nat) :
    UnitNotReversed xs i (i + 1)
```

#### `seeded3_alt_notReversed`（`ShapeAndRelation.lean:L302`）

```lean
theorem seeded3_alt_notReversed {xs : List (Seg P)} (halt : Alternating xs) {i : Nat}
    (hseed : CanSeedCenter xs i = true) :
    UnitNotReversed xs i (i + 3)
```

#### `no_two_consecutive_nonseed_on_zigzag`（`ShapeAndRelation.lean:L338`）

```lean
theorem no_two_consecutive_nonseed_on_zigzag {xs : List (Seg P)}
    (halt : Alternating xs) (hjoin : Joined xs) {i : Nat} (hle : i + 4 ≤ xs.length) :
    CanSeedCenter xs i = true ∨ CanSeedCenter xs (i + 1) = true
```

#### `contiguous_of_walkUnit`（`ShapeAndRelation.lean:L482`）

```lean
theorem contiguous_of_walkUnit (r : UnitRule.{u}) (k : Nat) (xs : List (Seg P))
    {p : List UnitEdge} {i : Nat} {es : List UnitEdge}
    (w : WalkUnit r k xs p i es) :
    ContiguousEdges xs es
```

#### `d1SameLevel0_walk_odd_and_noRev`（`ShapeAndRelation.lean:L501`）

```lean
theorem d1SameLevel0_walk_odd_and_noRev (sub : UnitRule.{u}) {xs : List (Seg P)}
    (halt : Alternating xs) {p : List UnitEdge} {i : Nat} {es : List UnitEdge}
    (w : WalkUnit (d1SameLevelRule 0 sub) 0 xs p i es) :
    AllOdd es ∧ AllUnitsNotReversed xs es
```

#### `d1SameLevel0_upper_alt_and_noRev`（`ShapeAndRelation.lean:L547`）

```lean
theorem d1SameLevel0_upper_alt_and_noRev (sub : UnitRule.{u}) {xs : List (Seg P)}
    (halt : Alternating xs) {es : List UnitEdge} {up : List (Seg P)}
    (w : WalkUnit (d1SameLevelRule 0 sub) 0 xs [] 0 es)
    (hco : coarsenEdges xs es = some up) :
    Alternating up ∧ AllUnitsNotReversed xs es
```

#### `d2SameLevel0_zigzag_odd_alt_noRev`（`ShapeAndRelation.lean:L563`）

```lean
theorem d2SameLevel0_zigzag_odd_alt_noRev (sub : UnitRule.{u}) {xs : List (Seg P)}
    (halt : Alternating xs) (hjoin : Joined xs) {es : List UnitEdge} {up : List (Seg P)}
    (w : WalkUnit (d2SameLevelRule 0 sub) 0 xs [] 0 es)
    (hco : coarsenEdges xs es = some up) :
    AllOdd es ∧ Alternating up ∧ AllUnitsNotReversed xs es
```

#### `b2_sameLevel_counterexamples`（`ShapeAndRelation.lean:L679`）

```lean
theorem b2_sameLevel_counterexamples :
    joinedBool notJoined6.items = true ∧
    (evalUnitTowerD1 (d1SameLevelRule 0 d1CarryRule) notJoined6).head?.map
      (fun p => (p.1, alternatingBool p.2, joinedBool p.2, allUnitsNotReversedBool notJoined6.items p.1)) =
      some ([⟨0, 3, .center⟩, ⟨3, 6, .center⟩], true, false, true) ∧
    (evalUnitTowerD2 (d2SameLevelRule 0 d2CarryRule) notJoined6).head?.map
      (fun p => (p.1, alternatingBool p.2, joinedBool p.2, allUnitsNotReversedBool notJoined6.items p.1)) =
      some ([⟨0, 3, .center⟩, ⟨3, 6, .center⟩], true, false, true) ∧
    (evalUnitTowerD2 (d2SameLevelRule 0 d2CarryRule) lead2RevAlt5).head?.map
      (fun p => (p.1, alternatingBool p.2, joinedBool p.2, allUnitsNotReversedBool lead2RevAlt5.items p.1)) =
      some ([⟨0, 2, .conn⟩, ⟨2, 5, .center⟩], false, false, false)
```

#### `b2_carry_and_nocap_counterexamples`（`ShapeAndRelation.lean:L697`）

```lean
theorem b2_carry_and_nocap_counterexamples :
    joinedBool d1BadShape5.items = true ∧
    joinedBool d2BadShape6.items = true ∧
    (evalUnitTowerD1 d1CarryRule d1BadShape5).head?.map
      (fun p => (p.1, alternatingBool p.2, joinedBool p.2, allUnitsNotReversedBool d1BadShape5.items p.1)) =
      some ([⟨0, 4, .center⟩, ⟨4, 5, .conn⟩], false, false, false) ∧
    (evalUnitTowerD2 d2CarryRule d2BadShape6).head?.map
      (fun p => (p.1, alternatingBool p.2, joinedBool p.2, allUnitsNotReversedBool d2BadShape6.items p.1)) =
      some ([⟨0, 4, .center⟩, ⟨4, 5, .conn⟩], false, false, false) ∧
    (evalUnitTowerD2 d2NoCapRule d2BadShape6).head?.map
      (fun p => (p.1, alternatingBool p.2, joinedBool p.2, allUnitsNotReversedBool d2BadShape6.items p.1)) =
      some ([⟨0, 4, .center⟩, ⟨4, 5, .conn⟩], false, false, false)
```

#### `b2_d1NoCap_nonAlt_counterexample`（`ShapeAndRelation.lean:L718`）

```lean
theorem b2_d1NoCap_nonAlt_counterexample :
    joinedBool d1NoCapNonAlt6.items = true ∧
    (evalUnitTowerD1 d1NoCapRule d1NoCapNonAlt6).head?.map
      (fun p => (p.1, alternatingBool p.2, joinedBool p.2, allUnitsNotReversedBool d1NoCapNonAlt6.items p.1)) =
      some ([⟨0, 4, .center⟩, ⟨4, 5, .conn⟩], false, false, false)
```

#### `d1SameLevel0_noConn_eq_main`（`ShapeAndRelation.lean:L784`）

```lean
theorem d1SameLevel0_noConn_eq_main (subU : UnitRule.{u}) (subB : BlockRule.{u})
    {xs : List (Seg P)} {es : List UnitEdge}
    (w : WalkUnit (d1SameLevelRule 0 subU) 0 xs [] 0 es)
    (hno : ∀ e ∈ es, e.kind = .center) :
    DeterministicBlocks (sameLevelRule 0 subB) 0 xs (marksOfEdges 0 es) = true
```

#### `d2SameLevel0_noConn_eq_main`（`ShapeAndRelation.lean:L858`）

```lean
theorem d2SameLevel0_noConn_eq_main (subU : UnitRule.{u}) (subB : BlockRule.{u})
    {xs : List (Seg P)} {es : List UnitEdge}
    (w : WalkUnit (d2SameLevelRule 0 subU) 0 xs [] 0 es)
    (hno : ∀ e ∈ es, e.kind = .center) :
    DeterministicBlocks (sameLevelRule 0 subB) 0 xs (marksOfEdges 0 es) = true
```

#### `d2SameLevel0_mergeConnRight_eq_absorbLead`（`ShapeAndRelation.lean:L938`）

```lean
theorem d2SameLevel0_mergeConnRight_eq_absorbLead (subU : UnitRule.{u})
    {xs : List (Seg P)} {es : List UnitEdge}
    (w : WalkUnit (d2SameLevelRule 0 subU) 0 xs [] 0 es) :
    match mergeConnRightAux none es with
    | [] => (sameLevelAbsorbLeadRule.ends 0 xs [] 0) = []
    | (a, b) :: rest =>
      a = 0 ∧ DeterministicBlocks sameLevelAbsorbLeadRule 0 xs (a :: b :: rest.map Prod.snd) = true
```

#### `b3_sameLevel_divergence_lead1`（`ShapeAndRelation.lean:L1143`）

```lean
theorem b3_sameLevel_divergence_lead1 :
    evalMainLayer0 (sameLevelRule 0 (carryNineRule CarryNineParams.default)) lead1Witness.items = [] ∧
    evalMainLayer0 sameLevelAbsorbLeadRule lead1Witness.items = [0, 4] ∧
    (evalUnitTowerD1 (d1SameLevelRule 0 d1CarryRule) lead1Witness).head?.map
      (fun p => (p.1, mergeConnRight p.1, mergeConnLeft p.1)) =
      some ([⟨0, 1, .conn⟩, ⟨1, 4, .center⟩], [0, 4], [1, 4]) ∧
    (evalUnitTowerD2 (d2SameLevelRule 0 d2CarryRule) lead1Witness).head?.map
      (fun p => (p.1, mergeConnRight p.1, mergeConnLeft p.1)) =
      some ([⟨0, 1, .conn⟩, ⟨1, 4, .center⟩], [0, 4], [1, 4])
```

#### `b3_carry_divergences`（`ShapeAndRelation.lean:L1159`）

```lean
theorem b3_carry_divergences :
    evalMainLayer0 (carryNineRule CarryNineParams.default) k6Pure9.items = [0, 9] ∧
    (evalUnitTowerD1 d1CarryRule k6Pure9).head?.map
      (fun p => (p.1, mergeConnRight p.1, mergeConnLeft p.1)) =
      some ([⟨0, 3, .center⟩, ⟨3, 6, .center⟩, ⟨6, 9, .center⟩], [0, 3, 6, 9], [0, 3, 6, 9]) ∧
    (evalUnitTowerD2 d2CarryRule k6Pure9).head?.map
      (fun p => (p.1, mergeConnRight p.1, mergeConnLeft p.1)) =
      some ([⟨0, 3, .center⟩, ⟨3, 6, .center⟩, ⟨6, 9, .center⟩], [0, 3, 6, 9], [0, 3, 6, 9]) ∧
    evalMainLayer0 (carryNineRule CarryNineParams.default) dExpOnly7.items = [0, 7] ∧
    (evalUnitTowerD1 d1CarryRule dExpOnly7).head?.map
      (fun p => (p.1, mergeConnRight p.1, mergeConnLeft p.1)) =
      some ([⟨0, 4, .center⟩, ⟨4, 5, .conn⟩], [0, 4], [0, 5]) ∧
    (evalUnitTowerD2 d2CarryRule dExpOnly7).head?.map
      (fun p => (p.1, mergeConnRight p.1, mergeConnLeft p.1)) =
      some ([⟨0, 3, .center⟩, ⟨3, 4, .conn⟩, ⟨4, 7, .center⟩], [0, 3, 7], [0, 4, 7])
```

#### `b3_nocap_divergences`（`ShapeAndRelation.lean:L1193`）

```lean
theorem b3_nocap_divergences :
    evalMainLayer0 noCapRule exp10Strict.items = [0, 4, 9] ∧
    (evalUnitTowerD1 d1NoCapRule exp10Strict).head?.map
      (fun p => (p.1, mergeConnRight p.1, mergeConnLeft p.1)) =
      some ([⟨0, 4, .center⟩, ⟨4, 5, .conn⟩, ⟨5, 9, .center⟩, ⟨9, 10, .conn⟩], [0, 4, 9], [0, 5, 10]) ∧
    (evalUnitTowerD2 d2NoCapRule exp10Strict).head?.map
      (fun p => (p.1, mergeConnRight p.1, mergeConnLeft p.1)) =
      some ([⟨0, 3, .center⟩, ⟨3, 4, .conn⟩, ⟨4, 8, .center⟩, ⟨8, 9, .conn⟩], [0, 3, 8], [0, 4, 9]) ∧
    evalMainLayer0 noCapRule d1NoCapMergeDiverge9.items = [0, 4, 8] ∧
    (evalUnitTowerD1 d1NoCapRule d1NoCapMergeDiverge9).head?.map
      (fun p => (p.1, mergeConnRight p.1, mergeConnLeft p.1)) =
      some ([⟨0, 4, .center⟩, ⟨4, 5, .conn⟩], [0, 4], [0, 5]) ∧
    evalMainLayer0 noCapRule lead1Closed6.items = [0, 5] ∧
    (evalUnitTowerD2 d2NoCapRule lead1Closed6).head?.map
      (fun p => (p.1, mergeConnRight p.1, mergeConnLeft p.1)) =
      some ([⟨0, 1, .conn⟩, ⟨1, 4, .center⟩, ⟨4, 5, .conn⟩], [0, 4], [1, 5])
```

### 5.5 `WitnessEval.lean`（C 项三类问题完整内核求值见证，10 条公开定理）

#### `eval_c1_dExpOnly7`（`WitnessEval.lean:L124`）

```lean
theorem eval_c1_dExpOnly7 :
    evalMainTriple dExpOnly7 = ([0, 3, 6], [0, 7], [0, 4]) ∧
    evalD1Summary (d1SameLevelRule 0 d1CarryRule) dExpOnly7 =
      { depth := 1
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 6, .center⟩]
        layer1Segs := [(.up, 0, 3), (.down, 0, 3)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD1Summary d1CarryRule dExpOnly7 =
      { depth := 1
        layer0Edges := [⟨0, 4, .center⟩, ⟨4, 5, .conn⟩]
        layer1Segs := [(.up, 0, 3), (.up, 0, 1)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (false, false, true)
        layer1TowerEdges := none } ∧
    evalD1Summary d1NoCapRule dExpOnly7 =
      { depth := 1
        layer0Edges := [⟨0, 4, .center⟩, ⟨4, 5, .conn⟩]
        layer1Segs := [(.up, 0, 3), (.up, 0, 1)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (false, false, true)
        layer1TowerEdges := none } ∧
    evalD2Summary (d2SameLevelRule 0 d2CarryRule) dExpOnly7 =
      { depth := 1
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 6, .center⟩]
        layer1Segs := [(.up, 0, 3), (.down, 0, 3)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD2Summary d2CarryRule dExpOnly7 =
      { depth := 2
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 4, .conn⟩, ⟨4, 7, .center⟩]
        layer1Segs := [(.up, 0, 3), (.down, 0, 3), (.up, 0, 1)]
        layer1Seed := some 0
        layer1Core := some (0, 1)
        shapeFlags := (true, true, true)
        layer1TowerEdges := some [⟨0, 3, .center⟩] } ∧
    evalD2Summary d2NoCapRule dExpOnly7 =
      { depth := 2
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 4, .conn⟩, ⟨4, 7, .center⟩]
        layer1Segs := [(.up, 0, 3), (.down, 0, 3), (.up, 0, 1)]
        layer1Seed := some 0
        layer1Core := some (0, 1)
        shapeFlags := (true, true, true)
        layer1TowerEdges := some [⟨0, 3, .center⟩] }
```

#### `eval_c1_dPath2FailGe9`（`WitnessEval.lean:L181`）

```lean
theorem eval_c1_dPath2FailGe9 :
    evalMainTriple dPath2FailGe9 = ([0, 3, 6, 9], [0, 9], [0, 6]) ∧
    evalD1Summary (d1SameLevelRule 0 d1CarryRule) dPath2FailGe9 =
      { depth := 1
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 6, .center⟩, ⟨6, 9, .center⟩]
        layer1Segs := [(.down, 0, 1), (.up, 0, 3), (.down, 2, 3)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD1Summary d1CarryRule dPath2FailGe9 =
      { depth := 1
        layer0Edges := [⟨0, 6, .center⟩, ⟨6, 7, .conn⟩]
        layer1Segs := [(.down, 0, 3), (.down, 2, 3)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (false, false, false)
        layer1TowerEdges := none } ∧
    evalD1Summary d1NoCapRule dPath2FailGe9 =
      { depth := 1
        layer0Edges := [⟨0, 6, .center⟩, ⟨6, 7, .conn⟩]
        layer1Segs := [(.down, 0, 3), (.down, 2, 3)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (false, false, false)
        layer1TowerEdges := none } ∧
    evalD2Summary (d2SameLevelRule 0 d2CarryRule) dPath2FailGe9 =
      { depth := 1
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 6, .center⟩, ⟨6, 9, .center⟩]
        layer1Segs := [(.down, 0, 1), (.up, 0, 3), (.down, 2, 3)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD2Summary d2CarryRule dPath2FailGe9 =
      { depth := 2
        layer0Edges := [⟨0, 5, .center⟩, ⟨5, 6, .conn⟩, ⟨6, 9, .center⟩]
        layer1Segs := [(.down, 0, 2), (.up, 0, 3), (.down, 2, 3)]
        layer1Seed := some 0
        layer1Core := some (2, 2)
        shapeFlags := (true, true, true)
        layer1TowerEdges := some [⟨0, 3, .center⟩] } ∧
    evalD2Summary d2NoCapRule dPath2FailGe9 =
      { depth := 2
        layer0Edges := [⟨0, 5, .center⟩, ⟨5, 6, .conn⟩, ⟨6, 9, .center⟩]
        layer1Segs := [(.down, 0, 2), (.up, 0, 3), (.down, 2, 3)]
        layer1Seed := some 0
        layer1Core := some (2, 2)
        shapeFlags := (true, true, true)
        layer1TowerEdges := some [⟨0, 3, .center⟩] }
```

#### `eval_c1_exp10Strict`（`WitnessEval.lean:L238`）

```lean
theorem eval_c1_exp10Strict :
    evalMainTriple exp10Strict = ([0, 3, 6, 9], [0, 7], [0, 4, 9]) ∧
    evalD1Summary d1CarryRule exp10Strict =
      { depth := 2
        layer0Edges := [⟨0, 4, .center⟩, ⟨4, 5, .conn⟩, ⟨5, 9, .center⟩, ⟨9, 10, .conn⟩]
        layer1Segs := [(.up, 0, 3), (.up, 0, 1), (.down, 0, 5), (.down, 4, 5)]
        layer1Seed := some 0
        layer1Core := some (0, 1)
        shapeFlags := (false, false, false)
        layer1TowerEdges := some [⟨0, 3, .center⟩, ⟨3, 4, .conn⟩] } ∧
    evalD1Summary d1NoCapRule exp10Strict =
      { depth := 1
        layer0Edges := [⟨0, 4, .center⟩, ⟨4, 5, .conn⟩, ⟨5, 9, .center⟩, ⟨9, 10, .conn⟩]
        layer1Segs := [(.up, 0, 3), (.up, 0, 1), (.down, 0, 5), (.down, 4, 5)]
        layer1Seed := some 0
        layer1Core := some (0, 1)
        shapeFlags := (false, false, false)
        layer1TowerEdges := none } ∧
    evalD2Summary d2CarryRule exp10Strict =
      { depth := 2
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 4, .conn⟩, ⟨4, 8, .center⟩, ⟨8, 9, .conn⟩]
        layer1Segs := [(.up, 0, 3), (.down, 0, 3), (.up, 0, 1), (.up, 0, 5)]
        layer1Seed := some 0
        layer1Core := some (0, 1)
        shapeFlags := (false, false, true)
        layer1TowerEdges := some [⟨0, 4, .center⟩] } ∧
    evalD2Summary d2NoCapRule exp10Strict =
      { depth := 2
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 4, .conn⟩, ⟨4, 8, .center⟩, ⟨8, 9, .conn⟩]
        layer1Segs := [(.up, 0, 3), (.down, 0, 3), (.up, 0, 1), (.up, 0, 5)]
        layer1Seed := some 0
        layer1Core := some (0, 1)
        shapeFlags := (false, false, true)
        layer1TowerEdges := some [⟨0, 4, .center⟩] }
```

#### `eval_c1_exp9Doctrine`（`WitnessEval.lean:L279`）

```lean
theorem eval_c1_exp9Doctrine :
    evalMainTriple exp9Doctrine = ([0, 3, 6, 9], [0, 3, 7], []) ∧
    evalD1Summary d1CarryRule exp9Doctrine =
      { depth := 2
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 4, .conn⟩, ⟨4, 7, .center⟩, ⟨7, 8, .conn⟩]
        layer1Segs := [(.up, 0, 5), (.down, 4, 5), (.up, 4, 8), (.down, 7, 8)]
        layer1Seed := some 0
        layer1Core := some (4, 5)
        shapeFlags := (true, true, true)
        layer1TowerEdges := some [⟨0, 3, .center⟩, ⟨3, 4, .conn⟩] } ∧
    evalD1Summary d1NoCapRule exp9Doctrine =
      { depth := 0
        layer0Edges := []
        layer1Segs := []
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD2Summary d2CarryRule exp9Doctrine =
      { depth := 2
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 6, .center⟩, ⟨6, 7, .conn⟩]
        layer1Segs := [(.up, 0, 5), (.down, 4, 6), (.up, 4, 8)]
        layer1Seed := some 0
        layer1Core := some (4, 5)
        shapeFlags := (true, false, true)
        layer1TowerEdges := some [⟨0, 3, .center⟩] } ∧
    evalD2Summary d2NoCapRule exp9Doctrine =
      { depth := 1
        layer0Edges := [⟨0, 3, .center⟩]
        layer1Segs := [(.up, 0, 5)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none }
```

#### `eval_c2_lead1Witness`（`WitnessEval.lean:L322`）

```lean
theorem eval_c2_lead1Witness :
    evalMainTriple lead1Witness = ([], [], []) ∧
    evalD1Summary (d1SameLevelRule 0 d1CarryRule) lead1Witness =
      { depth := 1
        layer0Edges := [⟨0, 1, .conn⟩, ⟨1, 4, .center⟩]
        layer1Segs := [(.down, 0, 1), (.up, 0, 3)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD1Summary d1CarryRule lead1Witness =
      { depth := 0
        layer0Edges := [⟨0, 1, .conn⟩]
        layer1Segs := []
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD1Summary d1NoCapRule lead1Witness =
      { depth := 0
        layer0Edges := [⟨0, 1, .conn⟩]
        layer1Segs := []
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD2Summary (d2SameLevelRule 0 d2CarryRule) lead1Witness =
      { depth := 1
        layer0Edges := [⟨0, 1, .conn⟩, ⟨1, 4, .center⟩]
        layer1Segs := [(.down, 0, 1), (.up, 0, 3)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD2Summary d2CarryRule lead1Witness =
      { depth := 1
        layer0Edges := [⟨0, 1, .conn⟩, ⟨1, 4, .center⟩]
        layer1Segs := [(.down, 0, 1), (.up, 0, 3)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD2Summary d2NoCapRule lead1Witness =
      { depth := 1
        layer0Edges := [⟨0, 1, .conn⟩, ⟨1, 4, .center⟩]
        layer1Segs := [(.down, 0, 1), (.up, 0, 3)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none }
```

#### `eval_c2_lead1Closed6_and_spurious_upgrade`（`WitnessEval.lean:L379`）

```lean
theorem eval_c2_lead1Closed6_and_spurious_upgrade :
    evalMainTriple lead1Closed6 = ([], [0, 5], [0, 5]) ∧
    evalD1Summary (d1SameLevelRule 0 d1CarryRule) lead1Closed6 =
      { depth := 1
        layer0Edges := [⟨0, 1, .conn⟩, ⟨1, 4, .center⟩]
        layer1Segs := [(.down, 0, 1), (.up, 0, 3)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD1Summary d1CarryRule lead1Closed6 =
      { depth := 1
        layer0Edges := [⟨0, 1, .conn⟩, ⟨1, 5, .center⟩, ⟨5, 6, .conn⟩]
        layer1Segs := [(.down, 0, 1), (.up, 0, 3), (.up, 0, 1)]
        layer1Seed := some 0
        layer1Core := some (0, 1)
        shapeFlags := (false, false, true)
        layer1TowerEdges := none } ∧
    evalD1Summary d1NoCapRule lead1Closed6 =
      { depth := 1
        layer0Edges := [⟨0, 1, .conn⟩, ⟨1, 5, .center⟩, ⟨5, 6, .conn⟩]
        layer1Segs := [(.down, 0, 1), (.up, 0, 3), (.up, 0, 1)]
        layer1Seed := some 0
        layer1Core := some (0, 1)
        shapeFlags := (false, false, true)
        layer1TowerEdges := none } ∧
    evalD2Summary (d2SameLevelRule 0 d2CarryRule) lead1Closed6 =
      { depth := 1
        layer0Edges := [⟨0, 1, .conn⟩, ⟨1, 4, .center⟩]
        layer1Segs := [(.down, 0, 1), (.up, 0, 3)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD2Summary d2CarryRule lead1Closed6 =
      { depth := 2
        layer0Edges := [⟨0, 1, .conn⟩, ⟨1, 4, .center⟩, ⟨4, 5, .conn⟩]
        layer1Segs := [(.down, 0, 1), (.up, 0, 3), (.down, 0, 3)]
        layer1Seed := some 0
        layer1Core := some (0, 1)
        shapeFlags := (true, true, true)
        layer1TowerEdges := some [⟨0, 3, .center⟩] } ∧
    evalD2Summary d2NoCapRule lead1Closed6 =
      { depth := 2
        layer0Edges := [⟨0, 1, .conn⟩, ⟨1, 4, .center⟩, ⟨4, 5, .conn⟩]
        layer1Segs := [(.down, 0, 1), (.up, 0, 3), (.down, 0, 3)]
        layer1Seed := some 0
        layer1Core := some (0, 1)
        shapeFlags := (true, true, true)
        layer1TowerEdges := some [⟨0, 3, .center⟩] }
```

#### `eval_c2_lead2_witnesses`（`WitnessEval.lean:L436`）

```lean
theorem eval_c2_lead2_witnesses :
    evalMainTriple lead2RevAlt5 = ([], [], []) ∧
    evalD1Summary (d1SameLevelRule 0 d1CarryRule) lead2RevAlt5 =
      { depth := 1
        layer0Edges := [⟨0, 1, .conn⟩, ⟨1, 2, .conn⟩, ⟨2, 5, .center⟩]
        layer1Segs := [(.down, 0, 1), (.up, 2, 3), (.down, 4, 5)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, false, true)
        layer1TowerEdges := none } ∧
    evalD1Summary d1CarryRule lead2RevAlt5 =
      { depth := 0
        layer0Edges := [⟨0, 1, .conn⟩, ⟨1, 2, .conn⟩]
        layer1Segs := []
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD2Summary (d2SameLevelRule 0 d2CarryRule) lead2RevAlt5 =
      { depth := 1
        layer0Edges := [⟨0, 2, .conn⟩, ⟨2, 5, .center⟩]
        layer1Segs := [(.down, 0, 3), (.down, 4, 5)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (false, false, false)
        layer1TowerEdges := none } ∧
    evalD2Summary d2CarryRule lead2RevAlt5 =
      { depth := 1
        layer0Edges := [⟨0, 2, .conn⟩, ⟨2, 5, .center⟩]
        layer1Segs := [(.down, 0, 3), (.down, 4, 5)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (false, false, false)
        layer1TowerEdges := none } ∧
    evalMainTriple lead2ClosedAlt7 = ([], [0, 5], [0, 5]) ∧
    evalD1Summary d1CarryRule lead2ClosedAlt7 =
      { depth := 1
        layer0Edges := [⟨0, 1, .conn⟩, ⟨1, 2, .conn⟩, ⟨2, 5, .center⟩, ⟨5, 6, .conn⟩]
        layer1Segs := [(.down, 0, 1), (.up, 2, 3), (.down, 4, 5), (.up, 6, 7)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, false, true)
        layer1TowerEdges := none } ∧
    evalD1Summary d1NoCapRule lead2ClosedAlt7 =
      { depth := 1
        layer0Edges := [⟨0, 1, .conn⟩, ⟨1, 2, .conn⟩, ⟨2, 5, .center⟩, ⟨5, 6, .conn⟩]
        layer1Segs := [(.down, 0, 1), (.up, 2, 3), (.down, 4, 5), (.up, 6, 7)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, false, true)
        layer1TowerEdges := none } ∧
    evalD2Summary d2CarryRule lead2ClosedAlt7 =
      { depth := 1
        layer0Edges := [⟨0, 2, .conn⟩, ⟨2, 5, .center⟩]
        layer1Segs := [(.down, 0, 3), (.down, 4, 5)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (false, false, false)
        layer1TowerEdges := none } ∧
    evalD2Summary d2NoCapRule lead2ClosedAlt7 =
      { depth := 1
        layer0Edges := [⟨0, 2, .conn⟩, ⟨2, 5, .center⟩, ⟨5, 6, .conn⟩]
        layer1Segs := [(.down, 0, 3), (.down, 4, 5), (.up, 6, 7)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (false, false, false)
        layer1TowerEdges := none }
```

#### `eval_c2_twoConnZigzag10`（`WitnessEval.lean:L509`）

```lean
theorem eval_c2_twoConnZigzag10 :
    evalD1Summary d1CarryRule twoConnZigzag10 =
      { depth := 1
        layer0Edges := [⟨0, 4, .center⟩, ⟨4, 5, .conn⟩, ⟨5, 6, .conn⟩]
        layer1Segs := [(.down, 0, 4), (.down, 2, 4), (.up, 2, 3)]
        layer1Seed := some 0
        layer1Core := some (2, 3)
        shapeFlags := (false, false, false)
        layer1TowerEdges := none } ∧
    evalD2Summary d2CarryRule twoConnZigzag10 =
      { depth := 2
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 4, .conn⟩, ⟨4, 7, .center⟩, ⟨7, 10, .center⟩]
        layer1Segs := [(.down, 0, 2), (.up, 0, 4), (.down, 0, 4), (.up, 0, 1)]
        layer1Seed := some 0
        layer1Core := some (0, 2)
        shapeFlags := (true, true, true)
        layer1TowerEdges := some [⟨0, 4, .center⟩] }
```

#### `eval_c3_k6Pure9`（`WitnessEval.lean:L536`）

```lean
theorem eval_c3_k6Pure9 :
    evalMainTriple k6Pure9 = ([0, 3, 6, 9], [0, 9], []) ∧
    evalD1Summary (d1SameLevelRule 0 d1CarryRule) k6Pure9 =
      { depth := 1
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 6, .center⟩, ⟨6, 9, .center⟩]
        layer1Segs := [(.up, 0, 1), (.down, 0, 1), (.up, 0, 1)]
        layer1Seed := some 0
        layer1Core := some (0, 1)
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD1Summary d1CarryRule k6Pure9 =
      { depth := 1
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 6, .center⟩, ⟨6, 9, .center⟩]
        layer1Segs := [(.up, 0, 1), (.down, 0, 1), (.up, 0, 1)]
        layer1Seed := some 0
        layer1Core := some (0, 1)
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD1Summary d1NoCapRule k6Pure9 =
      { depth := 0
        layer0Edges := []
        layer1Segs := []
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD2Summary (d2SameLevelRule 0 d2CarryRule) k6Pure9 =
      { depth := 1
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 6, .center⟩, ⟨6, 9, .center⟩]
        layer1Segs := [(.up, 0, 1), (.down, 0, 1), (.up, 0, 1)]
        layer1Seed := some 0
        layer1Core := some (0, 1)
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD2Summary d2CarryRule k6Pure9 =
      { depth := 2
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 6, .center⟩, ⟨6, 9, .center⟩]
        layer1Segs := [(.up, 0, 1), (.down, 0, 1), (.up, 0, 1)]
        layer1Seed := some 0
        layer1Core := some (0, 1)
        shapeFlags := (true, true, true)
        layer1TowerEdges := some [⟨0, 3, .center⟩] } ∧
    evalD2Summary d2NoCapRule k6Pure9 =
      { depth := 1
        layer0Edges := [⟨0, 9, .center⟩]
        layer1Segs := [(.up, 0, 1)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none }
```

#### `eval_c3_k6LastFail9`（`WitnessEval.lean:L596`）

```lean
theorem eval_c3_k6LastFail9 :
    evalMainTriple k6LastFail9 = ([0, 3, 6], [0, 9], []) ∧
    evalD1Summary (d1SameLevelRule 0 d1CarryRule) k6LastFail9 =
      { depth := 1
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 6, .center⟩, ⟨6, 7, .conn⟩]
        layer1Segs := [(.up, 0, 2), (.down, 0, 3), (.up, 2, 3)]
        layer1Seed := some 0
        layer1Core := some (2, 2)
        shapeFlags := (true, false, true)
        layer1TowerEdges := none } ∧
    evalD1Summary d1CarryRule k6LastFail9 =
      { depth := 1
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 6, .center⟩, ⟨6, 7, .conn⟩]
        layer1Segs := [(.up, 0, 2), (.down, 0, 3), (.up, 2, 3)]
        layer1Seed := some 0
        layer1Core := some (2, 2)
        shapeFlags := (true, false, true)
        layer1TowerEdges := none } ∧
    evalD1Summary d1NoCapRule k6LastFail9 =
      { depth := 0
        layer0Edges := []
        layer1Segs := []
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none } ∧
    evalD2Summary (d2SameLevelRule 0 d2CarryRule) k6LastFail9 =
      { depth := 1
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 6, .center⟩]
        layer1Segs := [(.up, 0, 2), (.down, 0, 3)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, false, true)
        layer1TowerEdges := none } ∧
    evalD2Summary d2CarryRule k6LastFail9 =
      { depth := 2
        layer0Edges := [⟨0, 3, .center⟩, ⟨3, 6, .center⟩, ⟨6, 9, .conn⟩]
        layer1Segs := [(.up, 0, 2), (.down, 0, 3), (.up, 0, 3)]
        layer1Seed := some 0
        layer1Core := some (0, 2)
        shapeFlags := (true, false, false)
        layer1TowerEdges := some [⟨0, 3, .center⟩] } ∧
    evalD2Summary d2NoCapRule k6LastFail9 =
      { depth := 1
        layer0Edges := [⟨0, 9, .center⟩]
        layer1Segs := [(.up, 0, 3)]
        layer1Seed := none
        layer1Core := none
        shapeFlags := (true, true, true)
        layer1TowerEdges := none }
```


---

## 六、没做完或证不出的

本节照实列出本次形式化研究的边界、未覆盖的推广情形及无法成立之处：

1. **默认九段与无上限规则位于 `Type 0` 而非全宇宙 `Type u`**：`d1CarryRule`、`d1NoCapRule`、`d2CarryRule`、`d2NoCapRule` 复用了主干 `Chan/Defs/Level/CarryNine.lean` 中的 `firstBreakOrExpand?` 与 `NoCap.lean` 的架构，该主干函数固定在 `Type 0`。因此接口层 `Interface.lean`、两种设计的同级别规则 `d1SameLevelRule`/`d2SameLevelRule` 以及 B.2/B.3 的一般形状与归并定理全部证明于多态 `Type u`，而四条九段/无上限具体规则的定理声明于 `Type 0`。
2. **两种设计均不能使上层恒为共端交替折线**：这并非证明遗漏，而是已证反例确定的结构性不可能（同级别在 `notJoined6` 6 段 `Zigzag` 上即破共端；默认九段与无上限在 5 至 6 段 `Zigzag` 上即同时破交替、共端与无逆向）。
3. **设计一无法保持主干原样 `ends 0 = []` 顶层口径**：已由反例 `d1_noCenter3_not_hasCenterIfNonEmpty` 与 `d1SameLevel0_not_hasCenterIfNonEmpty` 证伪；故设计一的规范塔唯一性定理落在适配后的 `IsLocalCanonicalD1` 上，而非主干原样 `IsLocalCanonicalD2`。
4. **未新增第三套「上层携带 `UnitKind` 标签」的新塔接口**：`eval_c2_lead1Closed6_and_spurious_upgrade` 与 `eval_c2_twoConnZigzag10` 暴露了无标签粗化导致单中枢 `[L, C, L]` 或 `[C, L, L]` 伪升层的漏洞。修补此漏洞需要改动上层元素类型（从 `Seg P` 改为带 `UnitKind` 的段，并改写 `Center.window?` 使成核至少含两个 `.center`），这已超出复用主干 `AltSeq`/`Center.window?` 的范围，本次仅如实证明漏洞存在，未再造第三套带标签接口。
5. **设计二未把「无 `thirdAt` 的直接 `coreBroken` 脱核」与「`thirdAt` 离开段」统一析出连接段**：在 `exp9Doctrine` 上，`d2CarryRule` 因 `s3` 未满足 `thirdAt` 而在 `e = 3` 直接切块，未能像设计一那样产出 `[3,4):.conn`。如何同时在 `dExpOnly7` 与 `exp9Doctrine` 上产出精确 `[前枢, 连接, 后枢]` 且不触发 `lead1Closed6` 伪升层，留待后续方案收敛。
6. **第 2 层及以上的全规则一般形状分类未穷举**：B.2 对第 0 层给出了完整正反分类（含一般 `AltSeq` 与 `Zigzag` 区分），C 项在具体见证上给出了层深 2 的内核求值；因为第 1 层已失共端，第 2 层起一律落入一般 `AltSeq` 域（`d2SameLevelRule 0` 在 `lead2RevAlt5` 上已证失交替），未再对 2 层以上做单独的穷尽形状分类。
7. **部分反例见证未证全局最小段数**：`notJoined6`（6 段）、`lead2RevAlt5`（5 段）、`d1BadShape5`（5 段）、`d2BadShape6`（6 段）、`d1NoCapNonAlt6`（6 段）均为紧凑的具体短反例，已用 `decide +kernel` 核验；未对更短长度（例如是否存在 4 段 `d1BadShape` 或 5 段 `d2BadShape`）做全空间不可满足性穷举证明。

---

## 七、产物清单与 sha256、既有主干文件摘要对比、公理与构建日志位置、镜像提交 SHA

### 7.1 新增与审计产物清单及 SHA-256

全部产物位于 `/Volumes/AgentStorage/fm/tmp/fm-pre-2493-units/`：

| 文件（相对 `/Volumes/AgentStorage/fm/tmp/fm-pre-2493-units/`） | 字节数 | SHA-256 |
|---|---:|---|
| `Explore/ChanExplore/Units2493/Interface.lean` | 87968 | `d6ec751431d5826c19aaba1deffe8ccef38c9aa28a34c8a109cf6cfa3ebc59bd` |
| `Explore/ChanExplore/Units2493/Design1.lean` | 44722 | `74a6f35a7faa4ba36b433013530017ea9f032f576c7eb7400c21b075d0095aac` |
| `Explore/ChanExplore/Units2493/Design2.lean` | 61035 | `fbdbf5f0e11568e5b532f59dc0825cce0fb0d6721d11f3ce4a17e0556d07925b` |
| `Explore/ChanExplore/Units2493/ShapeAndRelation.lean` | 59543 | `165390ee88ea548ce848d82268e3ee26b7bc3678e0896e032a4d95bb2c3ba5d0` |
| `Explore/ChanExplore/Units2493/WitnessEval.lean` | 29691 | `05da39187ecce049c2c7bf2cf388a3a8a7af4213dd0a65bb87e81c400bfa8bee` |
| `AuditAxioms.lean` | 3381 | `bbe98c2ab877d4b4f7679dc3139188d4593f7bd89b1820100be789cd629db90a` |
| `build.py` | 3830 | `250942e4c0b72f91d945bd9f51a070558d500fae39c53468f039c03867466b74` |
| `BUILD.log` | 265 | `b094e450e1feea36f49cb0b4b0f971c76612bc274ed5a2f1a7a36c4fc5817596` |
| `AXIOMS.log` | 71176 | `f05035d9224c88762ce5bb710cda5306a0bc0bd62a7aeed8f888f2d9f6851986` |
| `HYGIENE.log` | 270 | `950ffc2be63c5633607d12bd11f95963818a90081201f24b362a8c49aa98a570` |
| `baseline-before.sha256` | 4376 | `e43769430624a589ae986faf46ccf18fac5972173a71e8c76a4177e1da384aa4` |
| `baseline-after.sha256` | 4376 | `e43769430624a589ae986faf46ccf18fac5972173a71e8c76a4177e1da384aa4` |
| `BASELINE_DIFF.log` | 0 | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `SHA256SUMS.sha256` | 1210 | `ccde4a91b0068170ef7dea22155792aec8060ed02446a2cb9104fde7d3cbff93` |

注：`REPORT.md` 自身不包含自身哈希，其最终字节以镜像提交为准；构建缓存与临时对照快照均置于 `build/` 下（同步脚本默认跳过，不进入镜像）。

### 7.2 既有主干基线文件前后摘要对比

- 对比范围：`src/` 下自固定提交 `405fb24662acd41e689149b9f3dd318ab6b2e6e9` 提取的全部 46 个既有文件（`Chan/`、`Chan.lean`、`lakefile.toml`、`lake-manifest.json`、`lean-toolchain`）。
- 操作前清单：`baseline-before.sha256`（SHA-256：`e43769430624a589ae986faf46ccf18fac5972173a71e8c76a4177e1da384aa4`）
- 操作后清单：`baseline-after.sha256`（SHA-256：`e43769430624a589ae986faf46ccf18fac5972173a71e8c76a4177e1da384aa4`）
- `diff -u` 输出：`BASELINE_DIFF.log` 精确为 **0 字节**（全部 46 个既有基线文件零修改）。
- 卫生扫描：`HYGIENE.log` 对 `Explore/ChanExplore/Units2493/*.lean` 全文检索 `sorry`、`admit`、`native_decide`、`axiom`、`unsafe`、`implemented_by`、`extern`，全部 **0 命中**（`TOTAL_HITS=0`）。

### 7.3 公理审计日志与构建日志位置

- 构建日志：`/Volumes/AgentStorage/fm/tmp/fm-pre-2493-units/BUILD.log`（`python3 build.py explore --force --werror`，5 个模块从零编译全部通过，耗时 14.1s，`EXIT=0`，零警告零错误）。
- 公理审计日志：`/Volumes/AgentStorage/fm/tmp/fm-pre-2493-units/AXIOMS.log`（`AuditAxioms.lean` 通过 `Lean.collectAxioms` 遍历环境中全部 `ChanExplore.Units2493.*` 及 `_private.*ChanExplore.Units2493*` 常量，共审计 713 条定理条目，100% 覆盖全部 163 条公开定理与 49 条 `private` 定理，以及 366 条定义；出现公理仅限 `[Classical.choice, Quot.sound, propext]`，`forbidden=0`）。
- 卫生日志：`/Volumes/AgentStorage/fm/tmp/fm-pre-2493-units/HYGIENE.log`。

### 7.4 镜像同步

- 同步命令：`/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "2493-units"`
- 同步输出日志与最终镜像提交 SHA 见同目录 `/Volumes/AgentStorage/fm/tmp/fm-pre-2493-units/MIRROR.log` 以及最终交付回复。
