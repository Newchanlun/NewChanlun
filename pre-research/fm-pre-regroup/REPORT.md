# 预研报告：`fm-pre-regroup`（九段重切三块原型、两中枢三关系定理与构造/排除判据出入测量）

- **工作目录**：`/Volumes/AgentStorage/fm/tmp/fm-pre-regroup/`（APFS CoW 克隆自 `/Volumes/AgentStorage/fm/tmp/fm-pre-nine/NEW4/`）
- **新增 Lean 模块**：
  - `NEW4/ChanExplore/Regroup.lean`（原型定义、G1、G2、G4 大部、G5）
  - `NEW4/ChanExplore/RegroupLaws.lean`（G4 `orderInvariant`、`mirrorInvariant`、全五项 `InterfaceLaws`、13 段深度 2 补充见证）
  - `NEW4/ChanExplore/Trichotomy.lean`（第二部分 P1a–P1d 与两处精度见证）
- **新增枚举与对拍脚本**：`enum_regroup.cpp`（日志 `ENUM_G3_P3.log`）、`verify_samples.lean`（176 条样本对拍 `samples_regroup.txt`）、`AuditAxioms.lean`（日志 `AXIOMS.log`）
- **收尾时刻（UTC）**：`Fri Dec  4 01:21:04 UTC 2026`（距硬时限 `2026-12-04 03:40 UTC` 尚余约 2 小时 19 分钟）
- **性质声明**：本报告为预研事实报告，未改动 `Chan/Defs` 任何字节，不作任何语义裁定。

---

## 结论（三句话）

1. **「九段改切三块」可以直接落成一条真正的 `BlockRule`（`regroupRule`）**：利用接口原有的 `past` 既往块首历史重建四态状态机（`fresh | mid e2 e3 | last e3 | invalid`），无需改写 `Chan/Defs`，并且完整满足规则级唯一占优（`DeterministicRule`）、`MinThree`、`TopZeroUnique` 及全部五项 `InterfaceLaws`（含「已确认块延拓稳定」与第九段到来时三块同时确认）。
2. **重切原型在塔里显著抬升上层（L1）成核率，而所有 9–12 段全量枚举（46,706,228 条链）上的差异完全归于「纯九段拆 3+3+3」与「末组不成核 `lastFail`」两类**：`0..5` 长度 12 上 L1 成核链数从现行 `carryNineRule default` 的 `31,934` 升至 `23,933,380`；长度 ≤ 12 时两规则塔层数皆 ≤ 1，深度 2 最早出现在 13 段（见证 `depth2Witness13`）。
3. **两同级别中枢三关系（P1a–P1d）已全量形式化且与 `020:58` 符号逐项一致，但「按延续定理排除（途径二 `earlyTimingPullback`）」与「按奇数三组构造」两套升级判据并不等价**：在 `0..4`/`0..5` 长度 `9..12` 全量空间里，46.4%–66.4% 的途径二触发块无法做奇数三组构造（其中不仅有块长 `< 9` 的结构性缺段，还有 `0.58%–1.67%` 块长 `≥ 9` 却因首尾两组凸包分离而三凸包无公共交）；反向也有 `1.65%–10.76%` 满足奇数三组构造的链在现行规则下途径一与途径二皆未触发。

---

## 第一部分：九段重切三块原型（G1–G5）

### 1. 原型定义原文及落成 `BlockRule` 的机制

**能否落成 `BlockRule`：能。** `Chan/Defs/Level/Rule.lean` 中 `BlockRule.rank` 与 `BlockRule.confirmed` 本身带有参数 `past : List Nat`（当前层逆序既往块首列表，表头为上一块起点）。因此不必新增外部状态或旁路走塔函数：每次评分时由 `past.reverse ++ [i]` 从头回放四态状态机 `RegroupState`：
- 当某块首 `cur` 处于 `.fresh` 且其首次成核位置 `s = firstSeedFrom xs cur` 首次出现合法奇数三分法 `firstRegroupSplit? xs s = some (a, b, c)` 时，第一块在 `s + a` 截断并把状态推进到 `.mid (s + a + b) (s + a + b + c)`（自动把前导段 `[cur, s)` 并入第一块）；
- 下一块首 `s + a` 读到 `.mid`，只在 `s + a + b` 截断并推进到 `.last (s + a + b + c)`；
- 第三块首 `s + a + b` 读到 `.last`，只在 `s + a + b + c` 截断并回到 `.fresh`；
- 若 `cur` 在当前前缀 `xs` 中尚未脱核（`s + extRun xs s ≥ xs.length`）且未触发重切（`firstRegroupSplit? = none`），却强行传入后续块首 `next`，状态机转入 `.invalid`（在任何规范走塔轨迹上不可达，从而保证任意非 `.invalid` 状态在前缀延拓 `xs <+: ys` 下完全保持不变，直接打通全称 `stable` 与 `InterfaceLaws`）。

完整原型定义原文（`NEW4/ChanExplore/Regroup.lean:28-116`）：

```lean
def firstRegroupSplit? (xs : List (Seg P)) (s : Nat) : Option (Nat × Nat × Nat) :=
  (List.range (xs.length - s + 1)).findSome? fun n =>
    if (Center.window? xs s (s + n)).isSome then
      (validTriSplits n).find? fun (a, b, c) =>
        hasSeedIn xs s (s + a) &&
        hasSeedIn xs (s + a) (s + a + b) &&
        hasSeedIn xs (s + a + b) (s + a + b + c) &&
        triHullsOverlap xs s a b c
    else none

inductive RegroupState where
  | fresh
  | mid (e2 e3 : Nat)
  | last (e3 : Nat)
  | invalid
  deriving DecidableEq

def stepRegroupState (xs : List (Seg P)) (st : RegroupState) (cur next : Nat) : RegroupState :=
  if !(cur < next && next ≤ xs.length) then .invalid
  else match st with
  | .invalid => .invalid
  | .mid e2 e3 => if next == e2 then .last e3 else .invalid
  | .last e3 => if next == e3 then .fresh else .invalid
  | .fresh =>
    match firstSeedFrom xs cur with
    | none => .invalid
    | some s =>
      match firstRegroupSplit? xs s with
      | some (a, b, c) =>
        if next == s + a then .mid (s + a + b) (s + a + b + c) else .invalid
      | none =>
        if s + extRun xs s < xs.length then .fresh else .invalid

def walkRegroupState (xs : List (Seg P)) : RegroupState → List Nat → RegroupState
  | st, [] => st
  | st, [_] => st
  | st, cur :: next :: rest =>
    walkRegroupState xs (stepRegroupState xs st cur next) (next :: rest)

def evalRegroupState (xs : List (Seg P)) (past : List Nat) (i : Nat) : RegroupState :=
  walkRegroupState xs .fresh (past.reverse ++ [i])

def regroupClass (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Option Nat :=
  if j > xs.length || j ≤ i then none
  else match evalRegroupState xs past i with
  | .invalid => none
  | .mid e2 _ => if j == e2 then some 1 else none
  | .last e3 => if j == e3 then some 1 else none
  | .fresh =>
    match firstSeedFrom xs i with
    | none => none
    | some s =>
      if j < s + 3 then none
      else match firstRegroupSplit? xs s with
      | some (a, _, _) => if j == s + a then some 1 else none
      | none =>
        if earlyTimingPullback xs s j && blockExtWithin 9 (xs.extract i j) then some 1
        else
          match Center.window? xs s j, xs[j]? with
          | some z, some leave => if decide (¬ z.extendsWith leave) then some 0 else none
          | _, _ => none

def regroupScore (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Option Nat :=
  match regroupClass xs past i j with
  | some 1 => some (if (List.range j).any (fun t => regroupClass xs past i t == some 1) then 1 else 2)
  | some 0 => some 0
  | _ => none

def regroupConfirmed (xs : List (Seg P)) (past : List Nat) (i j : Nat) : Bool :=
  regroupScore xs past i j == some 2

def regroupRule : BlockRule.{u} where
  rank _ xs past i j := regroupScore xs past i j
  confirmed _ xs past i j := regroupConfirmed xs past i j
```

---

### 2. G1（九段重切后的上层中枢核 = 三个三段凸包的公共交）— **已证**

Lean 定理陈述原文（`NEW4/ChanExplore/Regroup.lean:151-220`）：

```lean
theorem g1_zigzag_nine_upper_core (z : Zigzag P) {s : Nat}
    (hw : (Center.window? z.val.items s (s + 9)).isSome = true)
    (h6 : Center.CanSeedCenter z.val.items (s + 6) = true)
    (dir : CoarseDirPolicy) :
    ∃ (g1 g2 g3 : Seg P) (up : Stage P) (upper : Center P),
      BlockRule.coarsen z.val.items s (s + 3) dir = some g1 ∧
      BlockRule.coarsen z.val.items (s + 3) (s + 6) dir = some g2 ∧
      BlockRule.coarsen z.val.items (s + 6) (s + 9) dir = some g3 ∧
      (Stage.bottom z.val).ascend dir [s, s + 3, s + 6, s + 9] = some ([s, s + 3, s + 6, s + 9], up) ∧
      up.items = [g1, g2, g3] ∧
      Center.window? up.items 0 3 = some upper ∧
      upper.core.lo = (Center.seedBounds g1 g2 g3).1 ∧
      upper.core.hi = (Center.seedBounds g1 g2 g3).2 ∧
      (let hlen : s + 9 ≤ z.val.items.length := (window?_some_iff_bounds _ _ _).mp hw |>.2.1
       let h1 := hullInterval (z.val.items[s]'(by omega)).range
         [(z.val.items[s + 1]'(by omega)).range, (z.val.items[s + 2]'(by omega)).range]
       let h2 := hullInterval (z.val.items[s + 3]'(by omega)).range
         [(z.val.items[s + 4]'(by omega)).range, (z.val.items[s + 5]'(by omega)).range]
       let h3 := hullInterval (z.val.items[s + 6]'(by omega)).range
         [(z.val.items[s + 7]'(by omega)).range, (z.val.items[s + 8]'(by omega)).range]
       g1.range = h1 ∧ g2.range = h2 ∧ g3.range = h3 ∧
       upper.core.lo = max (max h1.lo h2.lo) h3.lo ∧
       upper.core.hi = min (min h1.hi h2.hi) h3.hi)

theorem g1_firstRegroupSplit_nine (z : Zigzag P) {s : Nat}
    (hw : (Center.window? z.val.items s (s + 9)).isSome = true)
    (h6 : Center.CanSeedCenter z.val.items (s + 6) = true) :
    firstRegroupSplit? z.val.items s = some (3, 3, 3)
```

说明：与原文 `057:42`「`(12+23+34)+(45+56+67)+(78+89+910)`」一致——三个 3 段块经 `Stage.ascend` 粗化为 3 个上层段 `g1, g2, g3`，其 `range` 分别为三个 3 段凸包 `h1, h2, h3`，在上层成核为中枢 `upper`，且 `upper.core = [max(max h1.lo h2.lo) h3.lo, min(min h1.hi h2.hi) h3.hi]`。

---

### 3. G2（典型输入并排求值：`regroupRule` vs `carryNineRule default`）— **已证（`g2_eval_check`，`rfl` 内核核验）**

返回元组格式为 `(各层原始切点行表, 各上层段价位区间表, 顶层非零起点是否有块)`：

| 输入名称与顶点价位 | 特征 | `regroupRule` 输出 | `carryNineRule default` 输出 | 差异说明 |
|---|---|---|---|---|
| **Pure9** `[0,1,0,1,0,1,0,1,0,1]` (9段) | 纯 9 段同核且 `pos 6` 成核 | `([[0,3,6,9]], [[(0,1),(0,1),(0,1)]], false)` | `([[0,9]], [[(0,1)]], false)` | 原型切成 3 块并在 L1 形成 3 个可成核上层段；现行仅得 1 个 L1 段 |
| **g2Regroup11** `[0,2,0,2,0,3,2,3,0,1,0,1]` (11段) | `k3dWitness` 续 2 段触核，首合法三分 `(3,3,5)` | `([[0,3,6,11]], [[(0,2),(0,3),(0,3)]], false)` | `([[0,9]], [[(0,3)]], false)` | 原型按 `3+3+5` 切出 3 块（总跨 11 段）且 L1 成核；现行恒在第 9 段截 1 块 |
| **k4Counterexample** `[0,5,0,5,0,5,4,5,2,3,0,1]` (11段) | 上轮 K4 11 段反例，`firstRegroupSplit? = some (3,3,5)` | `([[0,3,6,11]], [[(0,5),(0,5),(0,5)]], false)` | `([[0,9]], [[(0,5)]], false)` | 同上，原型走 `3+3+5` 切出 3 个 `[0,5]` L1 段；现行恒在 9 截 1 块 |
| **g2Lead1Pure9** `[2,3,0,1,0,1,0,1,0,1,0]` (10段) | 1 段前导段（`pos 0` 不成核，`firstSeedFrom = some 1`）+ 9 段同核 | `([[0,4,7,10]], [[(0,3),(0,1),(0,1)]], false)` | `([[0,10]], [[(0,3)]], false)` | 原型将前导段 `[0,1)` 并入第一块得 `[0,4), [4,7), [7,10)`（L1 核 `[0,1]`）；现行单块 `[0,10)` |

---

### 4. G3（全量枚举对比：价位 `0..4` 与 `0..5`，长度 `9..12`）

由 `enum_regroup.cpp` 对全部 **46,706,228** 条无平段 `Zigzag` 链全量枚举（完整日志 `ENUM_G3_P3.log`），并按全部分桶抽取 **176 条样本**（`samples_regroup.txt`）经 `verify_samples.lean` 直接调用 `Chan/Defs` 与 `ChanExplore/Regroup.lean` 真实定义逐位对拍：**176/176 全通过**（`LEAN_ORACLE_OK`）。

#### (a) 塔层数分布与上层（L1）成核条数

| 价位 | 长度 | 总链数 | `carry` 深度 0 / 1 / ≥2 | `regroup` 深度 0 / 1 / ≥2 | `carry` L1 成核链数 | `regroup` L1 成核链数 |
|---:|---:|---:|---|---|---:|---:|
| `0..4` | 9 | 97,240 | 2,678 / 94,562 / 0 | 4,094 / 93,146 / 0 | 0 | 72,928 |
| `0..4` | 10 | 279,994 | 0 / 279,994 / 0 | 1,976 / 278,018 / 0 | 94 | 226,546 |
| `0..4` | 11 | 806,208 | 0 / 806,208 / 0 | 112 / 806,096 / 0 | 130 | 654,408 |
| `0..4` | 12 | 2,321,386 | 0 / 2,321,386 / 0 | 0 / 2,321,386 / 0 | 1,242 | 1,914,816 |
| `0..5` | 9 | 717,342 | 26,110 / 691,232 / 0 | 38,118 / 679,224 / 0 | 0 | 485,814 |
| `0..5` | 10 | 2,520,286 | 0 / 2,520,286 / 0 | 22,056 / 2,498,230 / 0 | 1,584 | 1,887,398 |
| `0..5` | 11 | 8,854,588 | 0 / 8,854,588 / 0 | 2,528 / 8,852,060 / 0 | 3,352 | 6,664,174 |
| `0..5` | 12 | 31,109,184 | 0 / 31,109,184 / 0 | 0 / 31,109,184 / 0 | 31,934 | 23,933,380 |

**为何长度 ≤ 12 上 `regroup` 的塔深度仍恒为 ≤ 1（`d2 = 0`）**：
- 在 L1 闭合一个块需要至少 4 个 L1 段（前 3 段成核 + 第 4 段脱核/破坏）。因为每个 L0 块至少 3 段，12 段内要得到 4 个 L1 段只能是 4 个 3 段块，其中必含一段 `[0,3)` 普通脱核块与一段 `[3,6,9,12]` 九段重切（或四块普通脱核）。
- 若为 `[0,3)`（普通脱核）+ `[3,6,9,12]`（九段同核），则第 1 个 L1 段 `[0,3)` 末尾为 `s2`，与 `s3` 共端；第 2/3/4 个 L1 段由 `[3,12)` 的 9 段同核切出，其公共核 `C` 含于 `s3` 且含于第 2/3/4 个 L1 段的每一段，而 `s3` 与 `s2` 共享端点的点必落入第 1 个 L1 段，导致第 4 个 L1 段恒触 L1 核，无法在 L1 脱核闭合；四块普通脱核在长度 12 上须第 12 段脱核，但序列只有 12 段无第 13 段。
- **深度 2 首次出现在 13 段**：已在 `ChanExplore/RegroupLaws.lean:1077-1087` 给出内核核验见证 `depth2Witness13 = [0,1,0,1,0,1,0,1,0,5,4,5,2,3]`（定理 `regroup_depth2_witness_13`）：
  - `regroupRule`：`([[0,3,6,9,12], [0,9]], [[(0,1),(0,1),(0,5),(2,5)], [(0,5)]], false)`（**深度 2**，L1 闭合块 `[0,9]`）；
  - `carryNineRule default`：`([[0,9,12]], [[(0,5),(2,5)]], false)`（**深度 1**，仅得 2 个 L1 段）。

#### (b) 同/异条数与差异归类

分类定义：
- `cat1`：纯 `9 → 3+3+3` 重切（无新 L1 块闭合）；
- `cat2`：`9 → 3+3+3` 且进而引起 L1 闭合新块（`9..12` 段上恒为 `0`，13 段起出现）；
- `cat3`：因 `lastFail`（9 段同核但 `pos s+6` 不成核）引起的差异，细分 `cat3a`（序列末尾前未再闭合）、`cat3b`（延拓至第 10 段后由第 11 段普通脱核截 `[s, s+10)`）、`cat3c`（延拓至 11 段走 `3+3+5` 重切）、`cat3d`（其他 `lastFail` 情形，恒为 `0`）；`cat3_downstream` 记引发后续块再分叉数（`9..12` 段恒为 `0`）；
- `cat4`：上述之外的任何其他差异（全部 46,706,228 条链上恒为 **`0`**）。

| 价位 | 长度 | 两规则完全相同 | 存在差异 | `cat1` (纯 9→3+3+3) | `cat2` | `cat3a` (`lastFail` 未闭合) | `cat3b` (`lastFail` 10段脱核) | `cat3c` (`lastFail` 3+3+5) | `cat3d` / `cat4` |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `0..4` | 9 | 22,896 | 74,344 | 72,928 | 0 | 1,416 | 0 | 0 | 0 / 0 |
| `0..4` | 10 | 51,566 | 228,428 | 226,452 | 0 | 1,976 | 0 | 0 | 0 / 0 |
| `0..4` | 11 | 151,538 | 654,670 | 647,382 | 0 | 112 | 280 | 6,896 | 0 / 0 |
| `0..4` | 12 | 407,220 | 1,914,166 | 1,894,822 | 0 | 256 | 336 | 18,752 | 0 / 0 |
| `0..5` | 9 | 219,520 | 497,822 | 485,814 | 0 | 12,008 | 0 | 0 | 0 / 0 |
| `0..5` | 10 | 612,416 | 1,907,870 | 1,885,814 | 0 | 22,056 | 0 | 0 | 0 / 0 |
| `0..5` | 11 | 2,185,350 | 6,669,238 | 6,572,398 | 0 | 2,528 | 5,888 | 88,424 | 0 / 0 |
| `0..5` | 12 | 7,191,858 | 23,917,326 | 23,597,150 | 0 | 6,784 | 9,096 | 304,296 | 0 / 0 |

#### (c) 最短 5 个差异例（及各非空子类最短代表）

全空间最短差异均出现在 **9 段**：
1. `[0,1,0,1,0,1,0,1,0,1]`：`carry = [[0,9]]`，`regroup = [[0,3,6,9]]`（`cat1`）
2. `[0,1,0,1,0,1,0,1,0,2]`：`carry = [[0,9]]`，`regroup = [[0,3,6,9]]`（`cat1`）
3. `[0,1,0,1,0,1,0,1,0,3]`：`carry = [[0,9]]`，`regroup = [[0,3,6,9]]`（`cat1`）
4. `[0,1,0,1,0,1,0,1,0,4]`：`carry = [[0,9]]`，`regroup = [[0,3,6,9]]`（`cat1`）
5. `[0,1,0,1,0,1,0,2,0,1]`：`carry = [[0,9]]`，`regroup = [[0,3,6,9]]`（`cat1`）

各 `cat3` 子类最短代表（跨 9–12 段首次出现处）：
- `cat3a`（9 段）：`[0,2,0,2,0,3,2,3,0,1]`（即 `k3dWitness`：`carry = [[0,9]]`，`regroup = []`）
- `cat3b`（11 段）：`[0,3,2,3,0,4,3,4,0,2,0,1]`（`carry = [[0,9]]`，`regroup = [[0,10]]`）
- `cat3c`（11 段）：`[0,2,0,2,0,3,2,3,0,1,0,1]`（即 `g2Regroup11`：`carry = [[0,9]]`，`regroup = [[0,3,6,11]]`）

---

### 5. G4（原型满足的性质）— **全部已证**

全部定理均在 `ChanExplore/Regroup.lean` 与 `ChanExplore/RegroupLaws.lean` 中无条件证完，精确 Lean 陈述如下：

```lean
-- 1. 规则级唯一占优（Regroup.lean:578）
theorem regroup_det : DeterministicRule regroupRule.{v}

-- 2. 三段下界（Regroup.lean:609）
theorem regroup_minThree : MinThree regroupRule.{v}

-- 3. 顶层 0 唯一规范塔（Regroup.lean:647，由 PreTower.TopZero.z3 推得）
theorem regroup_topZeroUnique (dir : CoarseDirPolicy) (base : AltSeq P) :
    TopZeroUnique regroupRule.{v} dir base

-- 4. 五项接口律（Regroup.lean:652,692,1367; RegroupLaws.lean:481,1049,1065）
theorem regroup_contracts (k : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!(regroupRule.rank k xs past i j).isSome || decide (i < j ∧ j ≤ xs.length)) = true

theorem regroup_seeded (k : Nat) (xs : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!(regroupRule.rank k xs past i j).isSome ||
      (decide (i + 3 ≤ j) && (List.range (j - i - 2)).any (fun n => Center.CanSeedCenter xs (i + n)))) = true

theorem regroup_orderInvariant (k : Nat) (xs : List (Seg A)) (f : OrderEmb A B)
    (past : List Nat) (i j : Nat) :
    regroupRule.rank k (xs.map (Seg.mapEmb f)) past i j = regroupRule.rank k xs past i j ∧
    regroupRule.confirmed k (xs.map (Seg.mapEmb f)) past i j = regroupRule.confirmed k xs past i j

theorem regroup_mirrorInvariant (k : Nat) (xs : List (Seg A)) (past : List Nat) (i j : Nat) :
    regroupRule.rank k (xs.map dualSeg) past i j = regroupRule.rank k xs past i j ∧
    regroupRule.confirmed k (xs.map dualSeg) past i j = regroupRule.confirmed k xs past i j

theorem regroup_stable (k : Nat) (xs ys : List (Seg P)) (past : List Nat) (i j : Nat) :
    (!regroupRule.confirmed k xs past i j || !(xs.isPrefixOf ys) ||
      ((regroupRule.rank k xs past i j).isSome &&
        regroupRule.preferred k xs past i j &&
        decide (regroupRule.rank k ys past i j = regroupRule.rank k xs past i j) &&
        regroupRule.preferred k ys past i j &&
        regroupRule.confirmed k ys past i j)) = true

theorem regroup_interfaceLaws : InterfaceLaws regroupRule.{u}

-- 5. 特别核验：九段同核时，前 8 段三块均未确认，第 9 段到来时三块同时确认（Regroup.lean:1494）
theorem regroup_confirm_simultaneous_at_nine (z : Zigzag P) (k : Nat)
    (hw : (Center.window? z.val.items 0 9).isSome = true)
    (h6 : Center.CanSeedCenter z.val.items 6 = true) :
    (∀ t < 9, ∀ j,
      regroupRule.confirmed k (z.val.items.take t) [] 0 j = false ∧
      regroupRule.confirmed k (z.val.items.take t) [0] 3 j = false ∧
      regroupRule.confirmed k (z.val.items.take t) [3, 0] 6 j = false) ∧
    (∀ t, 9 ≤ t → t ≤ z.val.items.length →
      regroupRule.confirmed k (z.val.items.take t) [] 0 3 = true ∧
      regroupRule.confirmed k (z.val.items.take t) [0] 3 6 = true ∧
      regroupRule.confirmed k (z.val.items.take t) [3, 0] 6 9 = true)
```

---

### 6. G5（原型在 `k3dWitness` 本体及其各类后续上的行为）— **已证**

先有全称结构定理 `g5_k3d_no_zigzag_tenth_break`（`Regroup.lean:310`，上轮 K4 自动触核引理的直接推论）：

```lean
theorem g5_k3d_no_zigzag_tenth_break (z : Zigzag Nat)
    (hpref : z.val.items.take 9 = k3dWitness.val.items)
    (hlen : 10 ≤ z.val.items.length) :
    (Center.window? z.val.items 0 10).isSome = true
```

即：**在任何 `Zigzag Nat` 延拓下，`k3dWitness` 的第 10 段不可能脱核（必然触及核 `[0,2]`）**。因此把「第 10 段脱核」与「共端下最早脱核（第 11 段）」拆开全部核验（内核定理 `g5_eval_check`，`Regroup.lean:359`）：

| 输入 | 描述 | `regroupRule` 输出 | `carryNineRule default` 输出 |
|---|---|---|---|
| `k3dWitness` `[0,2,0,2,0,3,2,3,0,1]` (9段) | 本体（9 段同核但 `pos 6` 不成核） | `([], [], true)` *(起点 0 不闭合；注：起点 3 有 `[3,6)` 普通脱核故 `topNonZero=true`)* | `([[0,9]], [[(0,3)]], false)` |
| `g5K3dPlus10` `[0,2,0,2,0,3,2,3,0,1,0]` (10段) | 续第 10 段触核（10 为偶数，无奇数三分） | `([], [], true)` | `([[0,9]], [[(0,3)]], false)` |
| `g2Regroup11` `[0,2,0,2,0,3,2,3,0,1,0,1]` (11段) | 续第 10、11 段触核 | `([[0,3,6,11]], [[(0,2),(0,3),(0,3)]], false)` *(按 `3+3+5` 切三块)* | `([[0,9]], [[(0,3)]], false)` |
| `g5K3dGapBreak10` (`AltSeq`, 10段) | 非共端跳空：第 10 段接 `[3,4]` 严格高于核 `[0,2]` 脱核 | `([[0,9]], [[(0,3)]], false)` *(普通脱核截 9)* | `([[0,9]], [[(0,3)]], false)` |
| `g5K3dShiftBreak11` `[2,4,2,4,2,5,4,5,2,3,0,1]` (11段) | 保序上移 +2 后第 10 段 `3→0` 触核 `[2,4]`、第 11 段 `0→1` 脱核 | `([[0,10]], [[(0,5)]], false)` *(普通脱核截 10)* | `([[0,9]], [[(2,5)]], false)` |

---

## 第二部分：前后两个同级别中枢的三种关系（P1a–P1d，`ChanExplore/Trichotomy.lean`）

### 1. 定义与定理陈述原文 — **全部已证**

```lean
def HullDisjoint (a b : CoreHull P) : Prop := ¬ overlaps a.hull b.hull
def CoreDisjointHullOverlap (a b : CoreHull P) : Prop := ¬ overlaps a.core b.core ∧ overlaps a.hull b.hull
def CoreOverlap (a b : CoreHull P) : Prop := overlaps a.core b.core

-- P1a：两两互斥且穷尽（通用 CoreHull 版 + Center.zone / Center.zZone 两个实例化）
theorem p1a_trichotomy (a b : CoreHull P) :
    (HullDisjoint a b ∨ CoreDisjointHullOverlap a b ∨ CoreOverlap a b) ∧
    ¬ (HullDisjoint a b ∧ CoreDisjointHullOverlap a b) ∧
    ¬ (HullDisjoint a b ∧ CoreOverlap a b) ∧
    ¬ (CoreDisjointHullOverlap a b ∧ CoreOverlap a b)
theorem p1a_center_zone_trichotomy (z₁ z₂ : Center P) : ...
theorem p1a_center_zZone_trichotomy (z₁ z₂ : Center P) : ...

-- P1b：与 020:58 不等式逐项等价
theorem p1b_case1_iff (a b : CoreHull P) :
    HullDisjoint a b ↔ b.hull.hi < a.hull.lo ∨ a.hull.hi < b.hull.lo

theorem p1b_case2_iff (a b : CoreHull P) :
    CoreDisjointHullOverlap a b ↔
      (b.core.hi < a.core.lo ∧ a.hull.lo ≤ b.hull.hi) ∨
      (a.core.hi < b.core.lo ∧ b.hull.lo ≤ a.hull.hi)

theorem p1b_case3_iff (a b : CoreHull P) :
    CoreOverlap a b ↔ a.core.lo ≤ b.core.hi ∧ b.core.lo ≤ a.core.hi

-- P1c：与 relPos 五枚举值、RelPos.Holds、expandsWith 的精确对应
theorem p1c_relPos_eq_iff_holds (a b : CoreHull P) (k : RelPos) :
    relPos a b = k ↔ k.Holds a b

theorem p1c_trichotomy_correspondence (a b : CoreHull P) :
    (HullDisjoint a b ↔ relPos a b = .separatedUp ∨ relPos a b = .separatedDown) ∧
    (CoreDisjointHullOverlap a b ↔ relPos a b = .expansionUp ∨ relPos a b = .expansionDown) ∧
    (CoreOverlap a b ↔ relPos a b = .coresOverlap)

theorem p1c_expandsWith_iff_case2 (z₁ z₂ : Center P) :
    expandsWith z₁ z₂ = true ↔ CoreDisjointHullOverlap z₁.zZone z₂.zZone

-- P1d：紧接成核且两核相交 ⇒ 后枢三成核段皆触前核，前枢无缝延伸覆盖至 j + 3
-- （在任意 List (Seg P) 上成立，Zigzag P 为直接推论）
theorem p1d_core_overlap_imp_extends_seed_segs (z₁ z₂ : Center P)
    (hov : overlaps z₁.core z₂.core) :
    z₁.extendsWith z₂.a ∧ z₁.extendsWith z₂.b ∧ z₁.extendsWith z₂.c

theorem p1d_adjacent_core_overlap_extends (xs : List (Seg P)) {i j k : Nat} {z₁ z₂ : Center P}
    (hw₁ : Center.window? xs i j = some z₁)
    (hw₂ : Center.window? xs j k = some z₂)
    (hov : overlaps z₁.core z₂.core) :
    z₁.stop = j ∧
    z₁.extendsWith z₂.a ∧ z₁.extendsWith z₂.b ∧ z₁.extendsWith z₂.c ∧
    ∃ zExt : Center P, Center.window? xs i (j + 3) = some zExt ∧ zExt.core = z₁.core

theorem p1d_zigzag_adjacent_core_overlap (z : Zigzag P) {i j k : Nat} {z₁ z₂ : Center P}
    (hw₁ : Center.window? z.val.items i j = some z₁)
    (hw₂ : Center.window? z.val.items j k = some z₂)
    (hov : overlaps z₁.core z₂.core) : ...
```

### 2. P1b/P1c 与 `020:58`、`Chan/Defs` 逐项对照表

| 情形 | `020:58` 缠师原文不等式 | `Trichotomy.lean` 定理右端 | `relPos a b` 取值 | `expandsWith` | 严格/非严格符号对比 |
|---|---|---|---|---|---|
| **(i) 波动区间不相交** | 后 `GG <` 前 `DD`（下跌延续）；后 `DD >` 前 `GG`（上涨延续） | `b.hull.hi < a.hull.lo ∨ a.hull.hi < b.hull.lo` | `.separatedDown` / `.separatedUp` | `false` | **完全一致**（双边严格 `<`/`>`） |
| **(ii) 核不相交而波动区间相交** | `(后ZG < 前ZD ∧ 后GG ≥ 前DD) ∨ (后ZD > 前ZG ∧ 后DD ≤ 前GG)` | `(b.core.hi < a.core.lo ∧ a.hull.lo ≤ b.hull.hi) ∨ (a.core.hi < b.core.lo ∧ b.hull.lo ≤ a.hull.hi)` | `.expansionDown` / `.expansionUp` | **`true`** | **完全一致**（核严格分离 `<`/`>`，外缘非严格接触 `≥`/`≤`） |
| **(iii) 核相交** | `020:58` 未列为高级别中枢；对应 `020:56` 中枢延伸 | `a.core.lo ≤ b.core.hi ∧ b.core.lo ≤ a.core.hi` | `.coresOverlap` | `false` | **完全一致**（单点相触即算重叠） |

**两处精度补充见证（均已在 `Trichotomy.lean` 证完）**：
1. **`zone` vs `zZone` 差异**（`zone_ne_zZone_witness`，4 段 `[1,3,1,3,0]`）：`Center.zone` 取全部覆盖段凸包（`[0,3]`），`Center.zZone` 仅取与首段同向的 Z 走势段凸包（`[1,3]`，对应 `020:52`）；`Chan/Defs/Level/CarryNine.lean` 的 `expandsWith` 读取的是 **`zZone`** 而非 `zone`。
2. **P1d 延伸边界**（`p1d_fourth_seg_not_extends_witness`，7 段 `[1,0,1,0,2,1,3,2]`）：紧接两枢核单点相交于 `1`（`z₁.core = [0,1]`，`z₂.core = [1,2]`）时，`z₂` 的前 3 个成核段必全部触 `z₁.core`（`window? 0 6 = some _`），但 `z₂` 自身的第 4 段（`[2,3]`）可以延伸 `z₂` 却不触 `z₁.core`（`window? 0 7 = none`）。

---

## 第三部分：构造判据与排除判据之间的出入测量

在同一枚举空间（非退化 `Zigzag`，价位 `0..4` 与 `0..5`，长度 `9..12`，总计 46,706,228 条链）下测量两种升级判据的双向差异（完整数据见 `ENUM_G3_P3.log`，样本经 `verify_samples.lean` 对拍 `Chan/Defs` 全一致）：
- **排除判据（途径二）**：`carryNineRule default` 走塔 L0 中由 `earlyTimingPullback xs s j && blockExtWithin 9 (xs.extract i j)` 触发 `carryClass = some 1` 的块 `[i, j)`（注：全部 46.7M 链上单链触发次数最多 1 次，`multi = 0`）。
- **构造判据**：某子区间 `[l, r)` 上存在奇数三元组 `(a, b, c) ∈ validTriSplits (r - l)`（`a, b, c ≥ 3` 奇数），三组各自内含中枢（`hasSeedIn`）且三组凸包有公共交（`triHullsOverlap`）。
  - 正向检「触发块 `[i, j)` 内（含子窗口 `[l, r) ⊆ [i, j)` 及恰好覆盖整个触发块 `exact` 两口径）是否满足构造判据」；
  - 反向检「整链内存在某子区间满足构造判据，但 `carryNineRule default` 走塔 L0 既无途径一九段也无途径二触发（`no_carry_walk_upg`），以及进一步要求任意起点重算也皆不触发（`no_any_start_upg`）」。

### 1. 全量计数表

| 价位 | 长度 | 总链数 | **正向**：途径二触发链数 | 块内满足构造 (`exact` 恰覆全块) | 块内**不满足**构造（占比） | 失败拆解：块长 `< 9` | 失败拆解：块长 **`≥ 9`**（占途径二） | **反向**：整链存在构造判据 | 走塔途径一/二均未触发（占比） | 任意起点皆未触发（占比） |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `0..4` | 9 | 97,240 | 10,868 | 3,838 (3,838) | 7,030 (**64.69%**) | 6,866 | **164** (1.51%) | 89,352 | 7,668 (**8.58%**) | 7,416 (8.30%) |
| `0..4` | 10 | 279,994 | 38,300 | 18,142 (10,330) | 20,158 (**52.63%**) | 19,934 | **224** (0.58%) | 279,396 | 12,806 (**4.58%**) | 9,030 (3.23%) |
| `0..4` | 11 | 806,208 | 127,274 | 67,642 (47,458) | 59,632 (**46.85%**) | 58,796 | **836** (0.66%) | 806,126 | 24,182 (**3.00%**) | 3,948 (0.49%) |
| `0..4` | 12 | 2,321,386 | 368,888 | 197,620 (130,376) | 171,268 (**46.43%**) | 169,088 | **2,180** (0.59%) | 2,321,386 | 38,332 (**1.65%**) | 2,832 (0.12%) |
| `0..5` | 9 | 717,342 | 105,168 | 35,354 (35,354) | 69,814 (**66.38%**) | 68,054 | **1,760** (1.67%) | 637,026 | 68,574 (**10.76%**) | 65,402 (10.27%) |
| `0..5` | 10 | 2,520,286 | 454,656 | 210,014 (117,848) | 244,642 (**53.81%**) | 241,254 | **3,388** (0.75%) | 2,509,776 | 150,254 (**5.99%**) | 108,628 (4.33%) |
| `0..5` | 11 | 8,854,588 | 1,847,558 | 960,254 (666,512) | 887,304 (**48.03%**) | 872,732 | **14,572** (0.79%) | 8,853,052 | 336,326 (**3.80%**) | 65,888 (0.74%) |
| `0..5` | 12 | 31,109,184 | 6,555,984 | 3,444,436 (2,242,940) | 3,111,548 (**47.46%**) | 3,064,028 | **47,520** (0.72%) | 31,109,138 | 635,842 (**2.04%**) | 60,570 (0.19%) |

### 2. 各类最短两例与几何成因

1. **正向·满足构造（9 段，触发块 `[0,9)`）**：
   - `[0,3,2,3,0,2,0,1,0,1]`、`[0,3,2,3,0,2,0,1,0,2]`
   - 说明：前枢 `[0,4)` 核 `[2,3]`、离开回试后在 `[6,9)` 成核 `[0,1]`，两枢 `zZone` 外缘相交触发途径二；同时按 `(3,3,3)` 分三组各自成核且三凸包 `[0,3],[0,3],[0,1]` 公共交 `[0,1]` 非空。
2. **正向·不满足构造且块长 `< 9`（9 段，触发块 `[0,8)` 长度 8）**：
   - `[0,1,0,1,0,3,2,3,0,1]`、`[0,1,0,1,0,3,2,3,0,2]`
   - 成因：前枢 `[0,5)`（核 `[0,1]`）在第 5 段离开（`s4=[0,3]`），回试段 `s5=[2,3]` 与 `s6=[2,3], s7=[0,3]` 立即在 `[5,8)` 成核 `[2,3]` 并使两枢 `zZone` 相交，触发块仅长 8（甚至可短至 7），结构上不足奇数三组所需的最小 9 段。
3. **正向·不满足构造且块长 `≥ 9`（9 段，触发块 `[0,9)` 长度 9）**：
   - `0..4`：`[1,0,1,0,2,0,3,2,3,2]`、`[1,0,1,0,2,0,3,2,4,2]`（`0..5` 另有 `[0,1,0,1,0,3,2,5,4,5]`）
   - 成因（以 `[1,0,1,0,2,0,3,2,3,2]` 为例）：前枢 `z₁ = window? 0 6` 核 `[0,1]`，其 Z 走势段（向下段 `s0=[0,1], s2=[0,1], s4=[0,2]`）将前枢外缘抬高到 `z₁.zZone.hull = [0,2]`；离开段 `s5=[0,3]` 后在 `[6,9)` 成后枢 `z₂` 核与外缘 `[2,3]`，两枢外缘于 `2` 接触触发 `expansionUp`（途径二）。但唯一奇数三分 `(3,3,3)` 的三组凸包分别是 `[0,1]`、`[0,3]`、`[2,3]`，**首组 `[0,1]` 与尾组 `[2,3]` 严格分离（公共交 `2 > 1` 为空）**。根本原因在于：中枢扩展只要求两枢外缘经由前枢中段延伸发生重叠，不要求前枢首三段与后枢三段有公共交，而奇数三组构造要求三组凸包三者同时有公共交。
4. **反向·满足构造但两途径皆未触发（9 段，走塔与任意起点口径同例）**：
   - `[0,1,0,1,0,1,0,3,2,3]`、`[0,1,0,1,0,1,0,3,2,4]`（`carry = [[0,7]]`，`regroup = [[0,7]]`）
   - 成因：三组 `(3,3,3)` 各自成核且三凸包 `[0,1],[0,1],[0,3]` 公共交 `[0,1]` 非空；但第 7 段（`s7=[2,3]`）即脱出 `[0,1]` 核（故无九段同核），且脱核后 `[7,9)` 仅剩 2 段不足以形成第二个中枢（故途径二未触发）。在 10 段上即使补足段数，若前枢在第 3 段就脱核（如 `[0,1,0,3,2,3,0,2,0,1,0]`），还会因 `thirdAt` 时序门 `z.start + 3 ≤ k` 挡住而不触发途径二。

---

## 构建、公理与完整性审计

1. **构建命令与结果**（在 `/Volumes/AgentStorage/fm/tmp/fm-pre-regroup/NEW4/` 下执行）：
   - `lake build`：退出码 **`0`**（3648 jobs，日志 `BUILD.log`）
   - `lake build --wfail`：退出码 **`0`**（3648 jobs，0 error / 0 warning，日志 `BUILD.wfail.log`）
2. **公理审计**（`AuditAxioms.lean` → `AXIOMS.log`）：
   - 覆盖全部 **44 条 public theorem**（`ChanExplore.Regroup` 18 条、`ChanExplore.RegroupLaws` 4 条、`ChanExplore.Trichotomy` 22 条）；
   - 全部仅依赖标准公理子集 `{propext, Classical.choice, Quot.sound}`（其中 `Trichotomy` 前 18 条仅依赖 `[propext]`）；
   - 全文件静态检索 `sorry` / `sorryAx` / `axiom` / `native_decide` / `partial def` 命中数为 **0**。
3. **枚举对拍核验**（`verify_samples.lean` 对拍 `samples_regroup.txt`）：
   - `lake env lean --run ../verify_samples.lean ../samples_regroup.txt` 输出：`LEAN_ORACLE_OK: verified 176 samples (carryDef + regroupRule towers, DeterministicBlocks, L1 seed, Path2, constructive, exact match).`
4. **`Chan/Defs` 摘要比对**：
   - `/Volumes/AgentStorage/fm/tmp/2296-new4/NEW4/Chan/Defs`（`defs-original.sha256`，27 文件）与本工作树 `NEW4/Chan/Defs`（`defs-work.sha256`，27 文件）逐字节完全一致，`DEFS.diff` 为 **0 行**。
5. **磁盘占用**：
   - APFS CoW 克隆工作树，全部新增文件合计 `< 350 KiB`（远低于 3 GiB 上限），`/Volumes/AgentStorage` 可用空间 `111 GiB`（远高于 6 GiB 下限）。
6. **镜像同步**：
   - 报告定稿后立即执行 `/Volumes/AgentStorage/fm/scripts/sync-pre-research-mirror.sh "fm-pre-regroup"` 同步至远端 `wip/fm-pre-research-mirror`，最终输出 commit SHA 记录于 `MIRROR.log` 与交付回报。

---

## 未完成事项与接续指引

- **本任务三部分（G1–G5、P1a–P1d、构造与排除判据双向测量）全部完成**，无未证 `sorry` 或搁置项。
- **后续可选推进方向**（不作语义裁定，仅列技术接续点）：
  1. **长度 ≥ 13 段的采样/局部全量比较**：本预研已给出 13 段深度 2 见证 `depth2Witness13`，后续若需定量比较 `regroupRule` 与 `carryNineRule` 在深度 ≥ 2（L1 闭合块与 L2 成核）的分化率，可在 `enum_regroup.cpp` 上扩展到长度 13–15（按前缀分桶或蒙特卡洛采样）。
  2. **途径二（中枢扩展）的重切行为**：本原型在途径二分支仍保持 `carryNineRule default` 的单块截法；若未来需要考察「途径二扩展块是否也拆成两个或三个上层段」，需先厘清本报告第三部分揭示的 46%–66% 长度 `< 9` 块与 `0.6%–1.7%` 长度 `≥ 9` 三凸包无交块如何对应上层段。
  3. **下游语义裁定输入**：本报告与上轮 `fm-pre-nine` 已将「九段单块 vs 拆三块」、「`zone` vs `zZone`」、「三组构造 vs 延续定理排除」三个正交事实全部定量与形式化，可直接作为后续决策票的事实底本。
