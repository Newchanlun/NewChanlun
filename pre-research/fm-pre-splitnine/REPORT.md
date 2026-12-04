# 单变量九段三分原型（`splitNineRule`）预研报告

- **工作目录**：`/Volumes/AgentStorage/fm/tmp/fm-pre-splitnine/`（Lean 工作副本：`NEW4/`，以 APFS CoW 从 `/Volumes/AgentStorage/fm/tmp/fm-pre-regroup/NEW4/` 克隆，未修改任何既有目录与主仓分支，`Chan/Defs` 27 个文件零字节改动）
- **新增 Lean 文件**：
  - `NEW4/ChanExplore/SplitNine.lean`（原型定义、S1 全套定理、S2 除序/镜像外的全部定理、第九段同时确认定理、代表性输入三方内核核验）
  - `NEW4/ChanExplore/SplitNineLaws.lean`（S2 序不变性、镜像不变性、四项接口律汇总、13 段深度 2 见证、非共端中间块不成核见证）
- **配套脚本与日志**：`AuditAxioms.lean` → `AXIOMS.log`；`enum_splitnine.cpp` → `ENUM_S3_S4.log`、`samples_splitnine.txt`；`verify_splitnine.lean` → `VERIFY_SAMPLES.log`；`BUILD.log`、`BUILD.wfail.log`；`defs-original.sha256`、`defs-work.sha256`、`DEFS.diff`；`MIRROR.log`。
- **性质声明**：本报告仅作技术预研与事实记录，不作任何语义裁定。

---

## 1. 结论（三句话）

1. 本任务构造了现行默认档 `carryNineRule CarryNineParams.default` 的**真单变量九段三分原型 `splitNineRule`**，并由 Lean 内核无 `sorry` 证出：**规则级逐点等价（S1a/S1b）**与**单层规范切点行 / `TopZeroDecomp` 规范塔第 0 层双向合并恒等（S1c）**——在 `0..4`（9–13 段）与 `0..5`（9–12 段）全部非退化交替共端链上，合并三分块后与现行默认档切点 **0 处分歧**（更长的 `0..5` 13 段存在第 0 层合并完全相等、但第 1 层因三分块多出闭合块 `[0,9]` 而塔深升至 2 层的见证 `depth2Witness13`）。
2. 性质上，`splitNineRule` 满足 `DeterministicRule`、`MinThree`、`TopZeroUnique` 及五项 `InterfaceLaws` 中的四项（`contracts`、`orderInvariant`、`mirrorInvariant`、`stable`，含普通九段封顶确认通道与第九段到来时三块同时确认），**唯独违反 `seeded`**：因为保留了现行「九段满即升、不要求第三组自己成核」，第三块 `[seed+6, seed+9)` 在真实规范塔执行中可以不成核（内核反例 `k3dWitness` 的第三块 `(past=[3,0], i=6, j=9)`），在枚举域中占原型比现行多出 L1 中枢条数的约 **0.87%–2.41%**。
3. 在同一批 9 档交替共端链上，`splitNineRule` 与 `regroupRule` 的全部切点差异（`0..4` 9–13 段 1,416 至 56,904 条；`0..5` 9–12 段 12,008 至 320,176 条）**100% 源自「每组须含中枢」及其与「取消九段封顶」的耦合**（整窗门 0、前导段归属 0、纯九段封顶 0、确认条件 0），其精确条数与原型末块不成核条数逐档相等；离开 `Zigzag` 进入一般 `AltSeq` 时，纯九段封顶与确认条件差异也在 `nonZigzagWitness` 上直接显现。

---

## 2. 原型定义原文与 `carryClass` 逐条件对照表

### 2.1 原型定义原文（`NEW4/ChanExplore/SplitNine.lean:24-149`）

```lean
/-- 九段三分状态机：由 `past` 重建当前块首 `i` 处于九段三分中的哪一段。 -/
inductive SplitNineState where
  | fresh
  | mid (e2 e3 : Nat)
  | last (e3 : Nat)
  | invalid
  deriving DecidableEq

/-- 沿一条块首步进 `cur → next` 更新九段三分状态。
    - 九段窗口成立且 `nineAt` 成立：唯一合法首块尾为 `s + 3`，推进至 `.mid (s + 6) (s + 9)`；
    - 九段窗口成立且 `nineAt` 不成立（普通九段封顶）：唯一合法块尾为 `s + 9`，推进回 `.fresh`；
    - 未满九段窗口：仅当已脱核（`s + extRun xs s < xs.length`）时允许非三分步进回 `.fresh`，
      以保证任意非 `.invalid` 状态在前缀延拓 `xs <+: ys` 下完全不变。 -/
def stepSplitNineState (xs : List (Seg P)) (st : SplitNineState) (cur next : Nat) : SplitNineState :=
  if !(cur < next && next ≤ xs.length) then .invalid
  else match st with
  | .invalid => .invalid
  | .mid e2 e3 => if next == e2 then .last e3 else .invalid
  | .last e3 => if next == e3 then .fresh else .invalid
  | .fresh =>
    match firstSeedFrom xs cur with
    | none => .invalid
    | some s =>
      if (Center.window? xs s (s + 9)).isSome then
        if nineAt xs s then
          if next == s + 3 then .mid (s + 6) (s + 9) else .invalid
        else
          if next == s + 9 then .fresh else .invalid
      else
        if s + extRun xs s < xs.length then .fresh else .invalid

/-- 沿升序块首链 `p_0, p_1, ..., i` 推进状态机。 -/
def walkSplitNineState (xs : List (Seg P)) : SplitNineState → List Nat → SplitNineState
  | st, [] => st
  | st, [_] => st
  | st, cur :: next :: rest =>
    walkSplitNineState xs (stepSplitNineState xs st cur next) (next :: rest)

/-- 由 `BlockRule` 的 `past`（逆序既往块首）和当前块首 `i` 计算状态。 -/
def evalSplitNineState (xs : List (Seg P)) (past : List Nat) (i : Nat) : SplitNineState :=
  walkSplitNineState xs .fresh (past.reverse ++ [i])

/-- 位置 `i` 在段列 `xs` 上是否触发现行默认九段升级（即首核 `s` 满足 `nineAt xs s = true`）。 -/
def isNineUpgradeAt (xs : List (Seg P)) (i : Nat) : Bool :=
  (firstSeedFrom xs i).any (nineAt xs)

/-- 单变量原型的块类别：与 `carryClass CarryNineParams.default` 逐条件一致，
    仅在 `.fresh` 且 `nineAt xs seed = true` 时，把唯一升级尾由 `seed + 9` 改为 `seed + 3`，
    再由状态机 `.mid` / `.last` 依次给出 `[seed+3, seed+6)` 与 `[seed+6, seed+9)`。 -/
def splitNineClass (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Option Nat :=
  if j > xs.length || j ≤ i then none
  else match evalSplitNineState xs past i with
  | .invalid => none
  | .mid e2 _ => if j == e2 then some 1 else none
  | .last e3 => if j == e3 then some 1 else none
  | .fresh =>
    match firstSeedFrom xs i with
    | none => none
    | some seed =>
      if j < seed + 3 then none
      else
        let cap := seed + 9
        if nineAt xs seed then
          if j == seed + 3 then some 1 else none
        else if cap ≤ j && (Center.window? xs seed cap).isSome then
          if j != cap then none else some 0
        else if earlyTimingPullback xs seed j && blockExtWithin 9 (xs.extract i j) then some 1
        else if cap ≤ j then none
        else
          match Center.window? xs seed j, xs[j]? with
          | some z, some leave => if decide (¬ z.extendsWith leave) then some 0 else none
          | _, _ => none

/-- 优先级打分（与 `carryScore` 完全同构）：首个 `some 1` 得 2，后续 `some 1` 得 1，`some 0` 得 0。 -/
def splitNineScore (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Option Nat :=
  match splitNineClass xs past i j with
  | some 1 => some (if (List.range j).any (fun t => splitNineClass xs past i t == some 1) then 1 else 2)
  | some 0 => some 0
  | _ => none

/-- 确认标志（与 `carryNineRule CarryNineParams.default` 完全对齐）：
    - 首个升级块（得分 2，包含三分后的三块与最早途径二）确认；
    - 在 `.fresh` 状态下，没有更早 `some 1` 的普通九段封顶块（`atCarryCap`）照现行确认。 -/
def splitNineConfirmed (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Bool :=
  splitNineScore xs past i j == some 2 ||
    (evalSplitNineState xs past i == .fresh &&
      atCarryCap CarryNineParams.default xs i j &&
      !(List.range j).any (fun t => splitNineClass xs past i t == some 1))

/-- 单变量九段三分原型 `BlockRule`：可直接接入 `LevelTower`、`TopZero` 与 `InterfaceLaws`。 -/
def splitNineRule : BlockRule.{u} where
  rank _ xs past i j := splitNineScore xs past i j
  confirmed _ xs past i j := splitNineConfirmed xs past i j

/-- 将现行默认规则在 `xs` 上的局部切点行中的每个九段升级块 `[i, s+9)` 展开为
    `[i, s+3, s+6, s+9]`，其余块原样保留。 -/
def expandNineSplits (xs : List (Seg P)) : List Nat → List Nat
  | [] => []
  | [i] => [i]
  | i :: j :: rest =>
    match firstSeedFrom xs i with
    | some s =>
      if nineAt xs s && j == s + 9 then
        i :: (s + 3) :: (s + 6) :: expandNineSplits xs (j :: rest)
      else
        i :: expandNineSplits xs (j :: rest)
    | none => i :: expandNineSplits xs (j :: rest)

/-- 逆操作：将原型在 `xs` 上的局部切点行中的每个九段三分块组
    `i :: (s+3) :: (s+6) :: (s+9) :: rest` 合并回 `i :: (s+9) :: rest`。 -/
def collapseNineSplits (xs : List (Seg P)) : List Nat → List Nat
  | [] => []
  | [i] => [i]
  | i :: j1 :: rest =>
    match firstSeedFrom xs i with
    | some s =>
      if nineAt xs s && j1 == s + 3 then
        match rest with
        | [] => [i, j1]
        | [j2] => [i, j1, j2]
        | j2 :: j3 :: tail =>
          if j2 == s + 6 && j3 == s + 9 then
            i :: collapseNineSplits xs (j3 :: tail)
          else i :: collapseNineSplits xs (j1 :: j2 :: j3 :: tail)
      else i :: collapseNineSplits xs (j1 :: rest)
    | none => i :: collapseNineSplits xs (j1 :: rest)
termination_by l => l.length
```

### 2.2 与 `carryClass CarryNineParams.default` 及 `carryNineRule` 逐条件对照表

默认参数：`CarryNineParams.default = ⟨.coreBroken, .afterNine, .mayIncludeFirst, true⟩`，故 `carryStart = i`、`carrySeed? = firstSeedFrom xs i`、`carryBound = 9`、`nineEnd? = if nineAt xs seed then some (seed + 9) else none`。

| 判定环节 | 现行默认 `carryNineRule CarryNineParams.default`（`Chan/Defs/Level/CarryNine.lean:144-186`） | 单变量原型 `splitNineRule`（`ChanExplore/SplitNine.lean:72-115`） | 是否改动 |
|---|---|---|---|
| 前导段与首核搜索 | `carryStart = i`，`carrySeed? = firstSeedFrom xs i`；前导段 `[i, seed)` 并入第一块 | 相同：`firstSeedFrom xs i`；前导段 `[i, seed)` 并入第一块 `[i, seed+3)` 或普通块 | **未改** |
| 合法边界门 | `j > xs.length \|\| j < seed + 3` 返回 `none`（因 `i ≤ seed`，隐含 `j > i`） | 相同：`j > xs.length \|\| j ≤ i` 及 `j < seed + 3` 返回 `none` | **未改** |
| 整窗门（九段窗口） | `(Center.window? xs seed (seed+9)).isSome`（且 `nineAt` 内部隐含此整窗条件，见 `nineAt_imp_window9`） | 相同：`nineAt xs seed` 与普通九段分支均以 `(Center.window? xs seed (seed+9)).isSome` 为前提 | **未改** |
| **★ 九段升级块记账**（`window9 = true ∧ nineAt xs seed = true`） | 在 `j = seed + 9` 处返回 `some 1`（其它 `j` 均 `none`），一整块 `[i, seed+9)` | **【唯一改动】** `.fresh` 在 `j = seed + 3` 返回 `some 1`（其它 `j` 均 `none`），状态机推进到 `.mid (seed+6) (seed+9)` 输出 `[seed+3, seed+6)`（`some 1`），再推进到 `.last (seed+9)` 输出 `[seed+6, seed+9)`（`some 1`），完成后归 `.fresh`。三块全在 `seed+9` 到来时同时确认，不要求末组含中枢 | **★ 唯一改动** |
| 普通九段封顶（`window9 = true ∧ nineAt xs seed = false`） | `cap ≤ j && window9` 时仅 `j = seed + 9` 返回 `some 0`；未满九段分支对 `j < seed + 9` 在有途径二或普通脱核时正常评估（注：整窗未脱核下 `j < cap` 既无普通脱核，也由引理 `window9_imp_no_earlyPullback` 证得无途径二，故实际唯一候选仍是 `j = seed + 9`） | 相同：`!nineAt` 且 `cap ≤ j && window9` 时仅 `j = seed + 9` 返回 `some 0`，状态机走 `next == s + 9 → .fresh`；整块 `[i, seed+9)` | **未改** |
| 途径二（波动扩展回拉） | `earlyTimingPullback xs seed j && blockExtWithin 9 (xs.extract i j)` → `some 1` | 相同：`earlyTimingPullback xs seed j && blockExtWithin 9 (xs.extract i j)` → `some 1`（且在 `window9 = true` 时由引理证得不会提前触发，故优先级顺序等价） | **未改** |
| 九段界阻断 | `cap ≤ j` 且未满足九段窗口与途径二 → `none` | 相同：`cap ≤ j` → `none` | **未改** |
| 未满九段普通脱核（`j < seed + 9`） | `Center.window? xs seed j = some z` 且 `xs[j]? = some leave` 且 `¬ z.extendsWith leave` → `some 0` | 相同：逐字一致 | **未改** |
| 打分次序（`rank`） | `carryScore`：首个 `some 1` 得 `some 2`，后续 `some 1` 得 `some 1`，`some 0` 得 `some 0` | `splitNineScore`：逐字同构 | **未改** |
| 确认条件（`confirmed`） | `score == some 2 \|\| (timing == .coreBroken && atCarryCap && 无更早 some 1)` | `splitNineConfirmed`：`score == some 2 \|\| (state == .fresh && atCarryCap && 无更早 some 1)`（补 `state == .fresh` 避免非 `.fresh` 状态下误确认空候选） | **未改（仅随状态机对齐）** |

> 补充说明：在 `stepSplitNineState` 的未满九段分支（`SplitNine.lean:52`）要求 `s + extRun xs s < xs.length` 才允许步进回 `.fresh`。原因：任何合法规范块（未满九段脱核或途径二）都必然已经脱核；加此守卫后，任意非 `.invalid` 状态在前缀延拓 `xs <+: ys` 下保持不变（`evalSplitNineState_of_prefix`），防止人为构造的未脱核假 `past` 在前缀里走途径二、在延拓后变九段三分而破坏 `stable`。

---

## 3. S1（单变量性定理）：Lean 陈述原文与状态

本任务**同时证出了全部三种递进形式**（全无 `sorry`，全过 `lake build --wfail` 与公理检查）：
- **S1a（规则级逐点等价）**：在正常状态 `.fresh` 且当前位置不触发九段升级时，`splitNineRule` 的 `rank` 与 `confirmed` 逐位等于 `carryNineRule CarryNineParams.default`；
- **S1b（九段升级点精确 1→3 替换）**：在正常状态 `.fresh` 且 `firstSeedFrom xs i = some s ∧ nineAt xs s = true` 时，现行唯一胜出 `[s+9]`，原型依次唯一胜出 `[s+3]`、`[s+6]`、`[s+9]`（三块全为 `some 2` 且确认）并精准归回 `.fresh`；
- **S1c（单层规范切点行 & `TopZeroDecomp` 规范塔第 0 层双向合并恒等）**：对任意段列 `xs`、任意层深 `k`，规范切点行满足 `splitRow = expandNineSplits xs carryRow ∧ collapseNineSplits xs splitRow = carryRow`；上升到规范塔，两塔同时为空或同时非空，且非空时第 0 层切点行双向展开/合并恒等。

> **关于整塔高层的边界事实（不跨层硬凑）**：S1c 精准落在单层与规范塔第 0 层。从第 1 层起，因第 0 层三块比现行多出 2 个段，上层输入段列变长，第 1 层及更高层**可以**多出新块或提升塔深（见 S3 的 13 段深度 2 见证 `depth2Witness13`：L0 合并回 `[0, 9, 12]` 与现行完全一致，但原型在 L1 闭合出 `[0, 9]` 而现行 L1 为空）。

### 3.1 S1 定理 Lean 原文（`NEW4/ChanExplore/SplitNine.lean`）

```lean
-- S1a（SplitNine.lean:972-977）：已证 ✅
theorem s1a_splitNine_eq_carry_of_fresh_not_upgrade
    (k : Nat) (xs : List (Seg P)) (past pCarry : List Nat) (i j : Nat)
    (hfresh : evalSplitNineState xs past i = .fresh)
    (hno : isNineUpgradeAt xs i = false) :
    splitNineRule.rank k xs past i j = (carryNineRule CarryNineParams.default).rank k xs pCarry i j ∧
    splitNineRule.confirmed k xs past i j = (carryNineRule CarryNineParams.default).confirmed k xs pCarry i j

-- S1a 推论（SplitNine.lean:993-997）：已证 ✅
theorem s1a_splitNine_eq_carry_nil_past
    (k : Nat) (xs : List (Seg P)) (i j : Nat)
    (hno : isNineUpgradeAt xs i = false) :
    splitNineRule.rank k xs [] i j = (carryNineRule CarryNineParams.default).rank k xs [] i j ∧
    splitNineRule.confirmed k xs [] i j = (carryNineRule CarryNineParams.default).confirmed k xs [] i j

-- S1b（SplitNine.lean:1048-1068）：已证 ✅
theorem s1b_splitNine_at_nine_upgrade
    (k : Nat) (xs : List (Seg P)) (past pCarry : List Nat) (i s : Nat)
    (hfresh : evalSplitNineState xs past i = .fresh)
    (hs : firstSeedFrom xs i = some s)
    (hna : nineAt xs s = true) :
    let d := carryNineRule CarryNineParams.default
    (∀ j, d.rank k xs pCarry i j = (if j == s + 9 then some 2 else none) ∧
          d.confirmed k xs pCarry i j = (j == s + 9)) ∧
    winners d k xs pCarry i = [s + 9] ∧
    (∀ j, splitNineRule.rank k xs past i j = (if j == s + 3 then some 2 else none) ∧
          splitNineRule.confirmed k xs past i j = (j == s + 3)) ∧
    winners splitNineRule k xs past i = [s + 3] ∧
    evalSplitNineState xs (i :: past) (s + 3) = .mid (s + 6) (s + 9) ∧
    (∀ j, splitNineRule.rank k xs (i :: past) (s + 3) j = (if j == s + 6 then some 2 else none) ∧
          splitNineRule.confirmed k xs (i :: past) (s + 3) j = (j == s + 6)) ∧
    winners splitNineRule k xs (i :: past) (s + 3) = [s + 6] ∧
    evalSplitNineState xs ((s + 3) :: i :: past) (s + 6) = .last (s + 9) ∧
    (∀ j, splitNineRule.rank k xs ((s + 3) :: i :: past) (s + 6) j = (if j == s + 9 then some 2 else none) ∧
          splitNineRule.confirmed k xs ((s + 3) :: i :: past) (s + 6) j = (j == s + 9)) ∧
    winners splitNineRule k xs ((s + 3) :: i :: past) (s + 6) = [s + 9] ∧
    evalSplitNineState xs ((s + 6) :: (s + 3) :: i :: past) (s + 9) = .fresh

-- S1c 单层（SplitNine.lean:1524-1528）：已证 ✅
theorem s1c_local_row_collapse_eq (k : Nat) (xs : List (Seg P)) {carryRow splitRow : List Nat}
    (hc : DeterministicBlocks (carryNineRule CarryNineParams.default) k xs carryRow = true)
    (hs : DeterministicBlocks splitNineRule k xs splitRow = true) :
    splitRow = expandNineSplits xs carryRow ∧
    collapseNineSplits xs splitRow = carryRow

-- S1c 规范塔（SplitNine.lean:1585-1593）：已证 ✅
theorem s1c_topZero_tower_l0_collapse (dir : CoarseDirPolicy) (base : AltSeq P)
    (tCarry : TopZeroDecomp (carryNineRule CarryNineParams.default) dir base)
    (tSplit : TopZeroDecomp splitNineRule dir base) :
    (tCarry.val.cuts = [] ↔ tSplit.val.cuts = []) ∧
    (∀ rowC restC rowS restS,
      tCarry.val.cuts = rowC :: restC →
      tSplit.val.cuts = rowS :: restS →
      rowS = expandNineSplits base.items rowC ∧
      collapseNineSplits base.items rowS = rowC)
```

---

## 4. S2（基本性质与五项 `InterfaceLaws`）：逐项状态与 Lean 原文

| 性质 | 状态 | Lean 定理 | 说明 |
|---|---|---|---|
| 规则级唯一占优 `DeterministicRule` | **成立（已证）** | `splitNine_det`（`SplitNine.lean:1772`） | 全称，任意 `[LinearOrder P]` 与任意历史 `past` |
| 合法块至少三段 `MinThree` | **成立（已证）** | `splitNine_minThree`（`SplitNine.lean:1803`） | 全称（`.mid`/`.last` 由状态机不变式 `evalSplitNineState_valid` 保证跨度恰为 3） |
| 顶层规范塔唯一 `TopZeroUnique` | **成立（已证）** | `splitNine_topZeroUnique`（`SplitNine.lean:1838`） | 由 `PreTower.TopZero.z3` 直接推出 |
| `InterfaceLaws` 总断言 | **不成立（已证伪）** | `splitNine_not_interfaceLaws`（`SplitNine.lean:1870`） | 唯一缺口为 `seeded`；其余四项全部全称成立 |
| ├ `contracts`（合法边界 `i < j ≤ len`） | **成立（已证）** | `splitNine_contracts`（`SplitNine.lean:1843`） | 全称 |
| ├ `seeded`（合法块含成核位置） | **违反（内核反例已证伪）** | `splitNine_seeded_false_witness`（`SplitNine.lean:1860`） | 不仅存在抽象反例，而且在**真实规范塔执行**中即触发：见证 `k3dWitness = [0,2,0,2,0,3,2,3,0,1]` 规范塔 `[[0,3,6,9]]` 的第三块 `(past=[3,0], i=6, j=9)` 满足 `rank = some 2, confirmed = true`，但 `CanSeedCenter items 6 = false` |
| ├ `orderInvariant`（严格保序换价不变） | **成立（已证）** | `splitNine_orderInvariant`（`SplitNineLaws.lean:472`） | 全称，任意 `OrderEmb A B` |
| ├ `mirrorInvariant`（多空序对偶不变） | **成立（已证）** | `splitNine_mirrorInvariant`（`SplitNineLaws.lean:1025`） | 全称，任意 `[LinearOrder A]` |
| └ `stable`（已确认块延拓稳定） | **成立（已证）** | `splitNine_stable`（`SplitNine.lean:1892`） | 全称，同时覆盖 `score = some 2` 升级确认与普通九段封顶 `atCarryCap` 确认两条通道 |
| 补充 1：第九段到来时三块同时确认 | **成立（已证）** | `splitNine_confirm_simultaneous_at_nine`（`SplitNine.lean:2155`） | 全称，不需 `Zigzag` 也不需 `s+6` 成核、允许前导段 `i ≤ s`：`t < s+9` 时三块均未确认，`s+9 ≤ t ≤ len` 时三块同时确认 |
| 补充 2：`Zigzag` 上前两块必含成核 | **成立（已证）** | `splitNine_zigzag_first_two_blocks_seeded`（`SplitNine.lean:1878`） | 在 `Zigzag` 上仅第三块 `[s+6, s+9)` 可违 `seeded`；而在一般非共端 `AltSeq` 上连中间块 `[3, 6)` 也可违 `seeded`（内核见证 `splitNine_nonZigzag_mid_unseeded_witness`，`SplitNineLaws.lean:1103`） |

### 4.1 S2 关键定理 Lean 原文

```lean
-- SplitNine.lean:1772, 1803, 1838, 1843, 1860, 1870, 1878, 1892, 2155
theorem splitNine_det : DeterministicRule splitNineRule.{v}
theorem splitNine_minThree : MinThree splitNineRule.{v}
theorem splitNine_topZeroUnique (dir : CoarseDirPolicy) (base : AltSeq P) :
    TopZeroUnique splitNineRule.{v} dir base
theorem splitNine_contracts (k : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!(splitNineRule.rank k xs past i j).isSome || decide (i < j ∧ j ≤ xs.length)) = true
theorem splitNine_seeded_false_witness :
    evalTower splitNineRule k3dWitness.val = ([[0, 3, 6, 9]], [[(0, 2), (0, 3), (0, 3)]], false) ∧
    splitNineRule.rank 0 k3dWitness.val.items [3, 0] 6 9 = some 2 ∧
    splitNineRule.confirmed 0 k3dWitness.val.items [3, 0] 6 9 = true ∧
    Center.CanSeedCenter k3dWitness.val.items 6 = false ∧
    checkStageInterfaceLaws splitNineRule 0 k3dWitness.val.items k3dWitness.val.items
      ⟨id, fun _ _ => Iff.rfl⟩ [3, 0] 6 9 = false
theorem splitNine_not_interfaceLaws : ¬ InterfaceLaws splitNineRule.{0}
theorem splitNine_zigzag_first_two_blocks_seeded (z : Zigzag P) {i s : Nat}
    (hs : firstSeedFrom z.val.items i = some s) (hna : nineAt z.val.items s = true) :
    hasSeedIn z.val.items i (s + 3) = true ∧ hasSeedIn z.val.items (s + 3) (s + 6) = true
theorem splitNine_stable (k : Nat) (xs ys : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!splitNineRule.confirmed k xs past i j || !(xs.isPrefixOf ys) ||
      ((splitNineRule.rank k xs past i j).isSome && splitNineRule.preferred k xs past i j &&
        decide (splitNineRule.rank k ys past i j = splitNineRule.rank k xs past i j) &&
        splitNineRule.preferred k ys past i j && splitNineRule.confirmed k ys past i j)) = true
theorem splitNine_confirm_simultaneous_at_nine (xs : List (Seg P)) (k i s : Nat)
    (hs : firstSeedFrom xs i = some s) (hna : nineAt xs s = true) :
    (∀ t < s + 9, ∀ j,
      splitNineRule.confirmed k (xs.take t) [] i j = false ∧
      splitNineRule.confirmed k (xs.take t) [i] (s + 3) j = false ∧
      splitNineRule.confirmed k (xs.take t) [s + 3, i] (s + 6) j = false) ∧
    (∀ t, s + 9 ≤ t → t ≤ xs.length →
      splitNineRule.confirmed k (xs.take t) [] i (s + 3) = true ∧
      splitNineRule.confirmed k (xs.take t) [i] (s + 3) (s + 6) = true ∧
      splitNineRule.confirmed k (xs.take t) [s + 3, i] (s + 6) (s + 9) = true)

-- SplitNineLaws.lean:472, 1025, 1044
theorem splitNine_orderInvariant (k : Nat) (xs : List (Seg A)) (f : OrderEmb A B)
    (past : List Nat) (i j : Nat) :
    splitNineRule.rank k (xs.map (Seg.mapEmb f)) past i j = splitNineRule.rank k xs past i j ∧
    splitNineRule.confirmed k (xs.map (Seg.mapEmb f)) past i j = splitNineRule.confirmed k xs past i j
theorem splitNine_mirrorInvariant (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    splitNineRule.rank k (xs.map dualSeg) past i j = splitNineRule.rank k xs past i j ∧
    splitNineRule.confirmed k (xs.map dualSeg) past i j = splitNineRule.confirmed k xs past i j
theorem splitNine_four_interface_laws {A B : Type u} [LinearOrder A] [LinearOrder B] ...
```

---

## 5. S3（单变量穷举对比：`carryNineRule default` vs `splitNineRule`）

### 5.1 枚举域与口径说明

- **输入域**：非退化交替共端整数价位链（`Zigzag Nat` 有限域），含 `0..4`（9–13 段，5 档）与 `0..5`（9–12 段，4 档）。**注意**：`0..4` 是 `0..5` 的真子域，下表按域分列，不把两域行数直接相加冒充去重路径总数；此结果覆盖该 9 档有限价位非退化共端链，不外推为任意价位/任意长度的穷尽证明。
- **第 1 层中枢口径**：`hasSeedIn L1 0 |L1|`（即第 1 层粗化段列存在任意成核三段；实测所有 9 档中 `any` 与 `at0` 条数完全一致）。
- **合并回退校验**：对每条链分别检验 ① `collapseNineSplits base.items split.L0 == carry.L0`（L0 切点合并）与 ② 整塔每层合并后与 `carry` 切点逐层相等。
- **C++ / Lean 一致性对拍**：枚举器 `enum_splitnine.cpp` 导出全部 9 档代表性边界样本共 **120 条**（`samples_splitnine.txt`），由 `verify_splitnine.lean` 直接调用 Lean 内的 `evalTower`、`DeterministicBlocks`、`collapseNineSplits` 与 `Center.CanSeedCenter` 逐条复算，结果 **`LEAN_ORACLE_OK: verified 120 samples`**（0 误差）。

### 5.2 S3 全 9 档对照表（来源：`ENUM_S3_S4.log`）

| 价位域 | 段数 | 总链数 | 现行塔深 `d0 / d1 / d2` | 原型塔深 `d0 / d1 / d2` | 合并回退差异（L0 / 整塔） | 现行 L1 有中枢 | 原型 L1 有中枢 | 原型比现行多出 L1 中枢 | 其中末块不成核（占比） | 现行多于原型 L1 中枢 |
|---|---:|---:|---|---|---|---:|---:|---:|---:|---:|
| `0..4` | 9 | 97,240 | 2,678 / 94,562 / 0 | 2,678 / 94,562 / 0 | 0 / 0 | 0 | 74,344 | 74,344 | 1,416 (1.90%) | 0 |
| `0..4` | 10 | 279,994 | 0 / 279,994 / 0 | 0 / 279,994 / 0 | 0 / 0 | 94 | 228,522 | 228,428 | 1,976 (0.87%) | 0 |
| `0..4` | 11 | 806,208 | 0 / 806,208 / 0 | 0 / 806,208 / 0 | 0 / 0 | 130 | 654,800 | 654,670 | 7,288 (1.11%) | 0 |
| `0..4` | 12 | 2,321,386 | 0 / 2,321,386 / 0 | 0 / 2,321,386 / 0 | 0 / 0 | 1,242 | 1,915,408 | 1,914,166 | 19,344 (1.01%) | 0 |
| `0..4` | 13 | 6,684,162 | 0 / 6,684,162 / 0 | 0 / 6,684,162 / 0 | 0 / 0 | 2,314 | 5,508,102 | 5,505,788 | 56,904 (1.03%) | 0 |
| `0..5` | 9 | 717,342 | 26,110 / 691,232 / 0 | 26,110 / 691,232 / 0 | 0 / 0 | 0 | 497,822 | 497,822 | 12,008 (2.41%) | 0 |
| `0..5` | 10 | 2,520,286 | 0 / 2,520,286 / 0 | 0 / 2,520,286 / 0 | 0 / 0 | 1,584 | 1,909,454 | 1,907,870 | 22,056 (1.16%) | 0 |
| `0..5` | 11 | 8,854,588 | 0 / 8,854,588 / 0 | 0 / 8,854,588 / 0 | 0 / 0 | 3,352 | 6,672,590 | 6,669,238 | 96,840 (1.45%) | 0 |
| `0..5` | 12 | 31,109,184 | 0 / 31,109,184 / 0 | 0 / 31,109,184 / 0 | 0 / 0 | 31,934 | 23,949,260 | 23,917,326 | 320,176 (1.34%) | 0 |

### 5.3 S3 关键观察与最短例

1. **塔深分布**：9 档全部为 `d0 / d1`，且 `splitNineRule` 与 `carryDef` 的 `d0 / d1 / d2` 逐档**完全一致**（由 S1c 保证两者永不产生 `d0` 差异）；`d2` 在此 9 档全为 0。但超出此 9 档、在 **`0..5` 13 段**上存在深度 2 见证 `depth2Witness13 = [0,1,0,1,0,1,0,1,0,5,4,5,2,3]`（已由 `SplitNineLaws.lean:1068` 的 `splitNine_depth2_witness_13` 内核验证）：
   - `splitNineRule` 塔切点：`[[0, 3, 6, 9, 12], [0, 9]]`（深度 2）；
   - `carryDef` 塔切点：`[[0, 9, 12]]`（深度 1）；
   - L0 合并恒等：`collapseNineSplits ... [0, 3, 6, 9, 12] = [0, 9, 12]`，差异完全发生在第 1 层新闭合块 `[0, 9]`。
2. **合并回退差异**：9 档内 L0 与整塔合并差异均为 **0**（L0 零差异已由 S1c 升格为任意 `[LinearOrder P]` 上的全称定理；整塔仅在 L1 闭合出新块时才会有高层新增，最早出现于上述 13 段 `0..5` 见证）。
3. **额外 L1 中枢与末块不成核**：
   - 最短「原型多出 L1 中枢（三块均成核）」例（9 段）：`[0,1,0,1,0,1,0,1,0,1]`，`carry=[[0,9]]`（L1 仅 1 段无中枢），`split=[[0,3,6,9]]`（L1 得 3 段成核）。
   - 最短「原型多出 L1 中枢且末块 `[6,9)` 不成核」例（9 段）：`[0,2,0,2,0,3,2,3,0,1]`（即 `k3dWitness`），`carry=[[0,9]]`，`split=[[0,3,6,9]]`（L1 得 `[(0,2),(0,3),(0,3)]` 含公共交 `[0,2]`，但底层 `[6,9)` 三段 `[2,3],[0,3],[0,1]` 无三段公共交）。
   - 在全部 9 档中，原型每次出现末块不成核的三分块组，其对应 3 个粗化段（因 `nineAt` 保证三凸包有公共交）**100% 在 L1 构成中枢**（`all_split_lastUnseeded == extra_split_lastUnseeded`）。

---

## 6. S4（与 `regroupRule` 的差别分解）

### 6.1 S4 全 9 档差异归类表（`splitNineRule` vs `regroupRule`，来源：`ENUM_S3_S4.log`）

审计（`AUDIT.md` G1）列出的四处差别（① 整窗门、② 前导段归属、③ 九段封顶、④ 确认条件）加上 ⑤「每组须含中枢」共 5 类。由于 `Zigzag` 域内两规则的整窗门与前导段归属实际对齐、且 K2 保证九段窗口等价于 `nineAt`（故纯九段封顶 `window9 ∧ ¬nineAt` 为 0），**所有 Zigzag 域上的切点差异均以「每组须含中枢」阻断 9 段切分为共同触发因**，并因 `regroupRule` 同时**取消九段封顶**而分流为三种耦合后果：
- **`seedOpen`**（每组须含中枢阻断 9 段 + 无封顶 → `regroup` 在此处未闭合）；
- **`seedCap9Brk`**（每组须含中枢阻断 9 段 + 无九段封顶 → `regroup` 在 `≥ s+10` 处普通脱核单块闭合）；
- **`seedCap9Long`**（每组须含中枢阻断 9 段 + 无九段封顶 → `regroup` 等到 11/13 段长重切为 3+3+5/7）。

| 价位域 | 段数 | 切点相同 | 切点不同 | 塔深不同 | ① 整窗门 | ② 前导段归属 | ③ 纯九段封顶 | ④ 确认条件（切点） | ⑤ 每组须含中枢总计（`seedOpen` / `seedCap9Brk` / `seedCap9Long`） | 未归类 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---:|
| `0..4` | 9 | 95,824 | 1,416 | 1,416 | 0 | 0 | 0 | 0 | **1,416**（1,416 / 0 / 0） | 0 |
| `0..4` | 10 | 278,018 | 1,976 | 1,976 | 0 | 0 | 0 | 0 | **1,976**（1,976 / 0 / 0） | 0 |
| `0..4` | 11 | 798,920 | 7,288 | 112 | 0 | 0 | 0 | 0 | **7,288**（112 / 280 / 6,896） | 0 |
| `0..4` | 12 | 2,302,042 | 19,344 | 0 | 0 | 0 | 0 | 0 | **19,344**（256 / 336 / 18,752） | 0 |
| `0..4` | 13 | 6,627,258 | 56,904 | 0 | 0 | 0 | 0 | 0 | **56,904**（256 / 1,176 / 55,472） | 0 |
| `0..5` | 9 | 705,334 | 12,008 | 12,008 | 0 | 0 | 0 | 0 | **12,008**（12,008 / 0 / 0） | 0 |
| `0..5` | 10 | 2,498,230 | 22,056 | 22,056 | 0 | 0 | 0 | 0 | **22,056**（22,056 / 0 / 0） | 0 |
| `0..5` | 11 | 8,757,748 | 96,840 | 2,528 | 0 | 0 | 0 | 0 | **96,840**（2,528 / 5,888 / 88,424） | 0 |
| `0..5` | 12 | 30,789,008 | 320,176 | 0 | 0 | 0 | 0 | 0 | **320,176**（6,784 / 9,096 / 304,296） | 0 |

> 注：9 档中 `regroupRule` 塔深分布另附作交叉对照：`0..4` len 9–13 的 `d0` 依次为 `4,094 / 1,976 / 112 / 0 / 0`；`0..5` len 9–12 的 `d0` 依次为 `38,118 / 22,056 / 2,528 / 0`，其余均为 `d1`（`d2=0`）。`d0(regroup) - d0(split)` 恰等于上表「塔深不同」列。

### 6.2 各类差别的最短例与说明

| 类别 | 在 9 档 Zigzag 枚举中的状态 | 最短例 / 内核见证 | `splitNineRule` 结果 | `regroupRule` 结果 | 说明 |
|---|---|---|---|---|---|
| ① 整窗门 | **0 条差异** | 共同拦截见证（9 段 `k6General9`）：`[0,1,0,1,0,1,0,3,2,3]` | `[[0,7]]` | `[[0,7]]` | 两规则在 9 段都受整窗门 `(Center.window? xs s (s+9)).isSome` 拦截（`regroupRule` 的整窗门放宽仅体现在 `n > 9` 且须经「每组含中枢 + 无封顶」才进入） |
| ② 前导段归属 | **0 条差异** | 共同归属见证（10 段 `g2Lead1Pure9`）：`[2,3,0,1,0,1,0,1,0,1,0]` | `[[0,4,7,10]]` | `[[0,4,7,10]]` | 两规则均将前导段 `[i, s)` 并入首块 `[i, s+3)`（`AUDIT.md` G1 所指差异为 `regroupRule` 与 `carryDef` 内部写法/前导搜索差异的排查项，两三分原型在默认档下前导段归属一致） |
| ③ 纯九段封顶（`window9 ∧ ¬nineAt`） | **0 条**（Zigzag 上由 K2 恒为 0） | 非共端 `AltSeq` 9 段内核见证 `nonZigzagWitness`（`SplitNine.lean:2371-2373`） | `[[0,9]]`（与 `carryDef` 一致） | `[]`（`topNonZero=true`，起点 0 无块） | 脱离 `Zigzag` 后立即显现：`splitNineRule` 保留默认档普通九段封顶，`regroupRule` 取消了普通九段封顶 |
| ④ 确认条件 | 切点 **0 条**（切点不读 `confirmed`） | 同上 `nonZigzagWitness` 在 `(past=[], i=0, j=9)`（`SplitNine.lean:2374-2376`） | `confirmed = true`（与 `carryDef` 一致） | `confirmed = false` | `splitNineRule` 保留普通九段封顶确认通道，`regroupRule` 仅在 `score == some 2` 时确认 |
| ⑤a 每组须含中枢 → 未闭合（`seedOpen`） | 全 9 档均出现 | **9 段**：`[0,2,0,2,0,3,2,3,0,1]`（即 `k3dWitness`，`SplitNine.lean:2367`） | `[[0,3,6,9]]` | `[]`（`topNonZero=true`） | 末块 `[6,9)` 不成核；`splitNine` 九段三分，`regroup` 阻断且无封顶遂未闭合 |
| ⑤b 每组须含中枢 + 无九段封顶 → 超 9 脱核（`seedCap9Brk`） | len ≥ 11 出现 | **11 段**：`[0,3,2,3,0,4,3,4,0,2,0,1]`（另见内核见证 `g5K3dShiftBreak11`，`SplitNine.lean:2370`） | `[[0,3,6,9]]` | `[[0,10]]` | 末块 `[6,9)` 不成核且第 10 段未脱核、第 11 段脱核：`splitNine` 9 段三分，`regroup` 放行到 `[0,10)` 单块普通脱核 |
| ⑤c 每组须含中枢 + 无九段封顶 → 长重切（`seedCap9Long`） | len ≥ 11 出现 | **11 段**：`[0,2,0,2,0,3,2,3,0,1,0,1]`（即 `g2Regroup11`，`SplitNine.lean:2368`） | `[[0,3,6,9]]` | `[[0,3,6,11]]` | 末块 `[6,9)` 不成核但扩到 `[6,11)` 含核且整窗未脱核：`splitNine` 9 段三分，`regroup` 3+3+5 重切 |

---

## 7. 构建、公理、卫生扫描、摘要比对与镜像同步

### 7.1 构建与验证命令结果

| 检查项 | 执行命令 | 结果 | 证据文件 |
|---|---|---|---|
| 默认全量构建 | `cd NEW4 && rm -f .lake/build/lib/lean/ChanExplore/SplitNine* .lake/build/ir/ChanExplore/SplitNine* && lake build` | **通过（exit 0，3652 jobs）**，`SplitNine` 5.3s，`SplitNineLaws` 2.1s | `BUILD.log` |
| 警告即失败构建 | `cd NEW4 && rm -f .lake/build/lib/lean/ChanExplore/SplitNine* .lake/build/ir/ChanExplore/SplitNine* && lake build --wfail` | **通过（exit 0，3652 jobs，0 warnings）**，`SplitNine` 5.0s，`SplitNineLaws` 2.1s | `BUILD.wfail.log` |
| 枚举样本 Lean 内核对拍 | `cd NEW4 && lake env lean --run ../verify_splitnine.lean ../samples_splitnine.txt` | **通过**：`LEAN_ORACLE_OK: verified 120 samples` | `VERIFY_SAMPLES.log` |
| 静态卫生扫描 | `grep -nE '\b(sorry\|sorryAx\|axiom\|native_decide\|unsafe\|implemented_by\|extern\|opaque\|partial)\b' NEW4/ChanExplore/SplitNine*.lean verify_splitnine.lean AuditAxioms.lean` | **0 命中（`STATIC_SCAN_CLEAN`）** | 本次命令实测 |
| `Chan/Defs` 完整性比对 | 逐文件对比 `/Volumes/AgentStorage/fm/tmp/2296-new4/NEW4/Chan/Defs` 与本工作副本 `NEW4/Chan/Defs` SHA-256 | **27/27 文件完全一致，`DEFS.diff` 为 0 字节** | `defs-original.sha256`、`defs-work.sha256`、`DEFS.diff` |
| 磁盘占用 | `df -h /Volumes/AgentStorage`（开工前可用 108 GiB → 收尾可用 106 GiB；新增 `SplitNine*.lean` + `.olean`/`.ilean`/`.c` 合计约 10.6 MiB） | **新增占用远小于 3 GiB 上限** | 实测 |

### 7.2 `AXIOMS.log` 摘要（全部 28 条公开定理，0 例外）

`cd NEW4 && lake env lean ../AuditAxioms.lean > ../AXIOMS.log` 逐一审计 `SplitNine.lean`（23 条）与 `SplitNineLaws.lean`（5 条）全部公开定理：
- **全部 28 条公开定理仅依赖 `{propext, Classical.choice, Quot.sound}` 的子集**，无 `sorryAx`、无 `Lean.ofReduceBool`、无自定义公理、无 `partial def` 依赖。
- 细分统计：
  - `[propext]`（1 条）：`evalSplitNineState_cons`；
  - `[propext, Quot.sound]`（5 条）：`splitNine_seeded_false_witness`、`splitNine_not_interfaceLaws`、`splitNine_representative_eval_check`、`splitNine_orderInvariant`、`splitNine_nonZigzag_mid_unseeded_witness`；
  - `[propext, Classical.choice, Quot.sound]`（22 条）：`carryClass_of_window9`、`stepSplitNineState_valid`、`walkSplitNineState_valid_append`、`evalSplitNineState_valid`、`evalSplitNineState_of_prefix`、`splitNineClass_eq_carryClass_of_fresh_not_upgrade`、`s1a_splitNine_eq_carry_of_fresh_not_upgrade`、`s1a_splitNine_eq_carry_nil_past`、`s1b_splitNine_at_nine_upgrade`、`splitNine_walk_of_carry_walk`、`s1c_local_row_collapse_eq`、`s1c_topZero_tower_l0_collapse`、`splitNine_det`、`splitNine_minThree`、`splitNine_topZeroUnique`、`splitNine_contracts`、`splitNine_zigzag_first_two_blocks_seeded`、`splitNine_stable`、`splitNine_confirm_simultaneous_at_nine`、`splitNine_mirrorInvariant`、`splitNine_four_interface_laws`、`splitNine_depth2_witness_13`。

### 7.3 镜像同步与收尾时刻

- **收尾时刻（UTC）**：`2026-12-04 02:39:46 UTC`（KST `2026-12-04 11:39:46`，远早于 04:30 UTC / 13:30 KST 硬性截止）。
- **镜像同步**：唯一同步入口 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-splitnine"` 执行成功，回执存 `MIRROR.log`（本地交付本据回执补记 SHA，不为回填 SHA 另推一次）：
  - 分支：`wip/fm-pre-research-mirror`
  - 新 commit SHA：`858cfc95ce59aa855bf8afc0935df748bbedef4c`（`STAGED dirs=23 files=1928 lean=1476 bytes=18953183`）
- **未完成事项**：无（原型、S1 全部三档、S2 全部性质与反例、S3 全 9 档单变量枚举、S4 全 9 档归类分解、双构建、公理审计、Lean 样本对拍、`Chan/Defs` 摘要比对与镜像同步均已完成）。
