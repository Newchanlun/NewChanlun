# 九段延伸与级别递归预研报告（fm-pre-nine）

- **工作目录**：`/Volumes/AgentStorage/fm/tmp/fm-pre-nine/`（工作树 `NEW4/` 克隆自 `/Volumes/AgentStorage/fm/tmp/fm-pre-canonical-tower-top0/NEW4/`）
- **新增探索模块**：`NEW4/ChanExplore/Nine.lean`（K1–K5、K7）、`NEW4/ChanExplore/NineK6.lean`（K6 求值与塔核验）
- **辅助枚举与验证脚本**：`enum_k6.cpp`、`verify_samples.lean`、`AuditAxioms.lean`
- **收尾时刻（UTC）**：`Fri Dec  4 00:30:21 UTC 2026`（距硬时限 `2026-12-04 03:00 UTC` 尚余约 2 小时 30 分钟）

## 结论（三句话）

1. **能从级别递归与交替共端推出的部分**：算术上 9 是唯一使「三组奇数段且每组 ≥ 3」存在且唯一（`(3,3,3)`）的段数（K1）；在交替共端段列（`Zigzag P`）上，`nineAt` 的第二条件（三凸包有公共交）恒由九段同核自动蕴含（K2），且严格等价于三块各自 `coarsen` 后在上层成核（K5），同时九段同核时中间组（`i+3`）必成核（K3c）。
2. **推不出来与原命题被否定的部分**：九段同核不保证第三组（`i+6`）成核（K3d），且原 K4 命题（「11 段同核必有 `(3,3,3)` 或 `(3,5,3)` 使每组**前三段**成核」）被价位 `0..5` 的 11 段反例 `[0,5,0,5,0,5,4,5,2,3,0,1]` 否定，并推广到任意长度 `9+2m` 无上界（起草人 `0..4` 试算得 0 反例是因为 5 个价位放不下 6 个严格递增端点）；放宽组长奇偶得「九或十（`(3,3,3)/(3,4,3)`，且第 10 段自动触核）」，放宽为组内含核得「九或十一（`(3,3,3)/(3,3,5)`）」（K4-A/B、K7-A/B）。
3. **现行定义在塔里的选择**：`nineAt` 相对「三块各自成核且上层成核」一少一多（少查第三块成核、多要求九段同核），而 `carryNineRule` 把九段升级块（`carryClass = some 1`）只粗化成上一层的 **1 个段**（非上层中枢）；在 `069:423` 一般情形（(iii)）的 9–11 段全枚举里，`carryNineRule`、`noCapRule`、`sameLevelRule 1 noCapRule` 的塔出现第 1 层块的条数恒为 `0`，仅 `sameLevelRule 1 (carryNineRule default)` 在 10/11 段上认出不足 `0.33%`。

---

## 「底层交替共端」前提的确切形态

本预研所有涉及「交替共端」的定理，统一直接采用仓内 `Chan/Defs/Alt/Zigzag.lean` 的已有类型：

```lean
abbrev Zigzag (P : Type _) [LinearOrder P] :=
  { xs : AltSeq P // ∀ p ∈ xs.items.zip xs.items.tail, p.1.zigEnd = p.2.zigStart }
```

其中 `z : Zigzag P` 满足：
- 底层段列为 `z.val.items : List (Seg P)`；
- `z.val.alternating : z.val.items.IsChain (fun a b => a.dir ≠ b.dir)`（相邻段方向交替）；
- `z.property` 保证相邻两段共端（上接下共 `hi`，下接上共 `lo`）。

除解释 `0..4` 鸽巢现象的两条定理（`k4_five_prices_no_double_even_fail`、`k4_five_prices_window11_oddHead`）显式额外要求严格非退化 `∀ s ∈ z.val.items, s.range.lo < s.range.hi` 与价位界 `∀ s ∈ z.val.items, s.range.hi < 5` 外，**K2、K3、K4-A/B、K7-A/B 全部定理对任意 `[LinearOrder P]` 和任意 `z : Zigzag P`（允许 `lo = hi` 退化段）无条件成立**。

---

## K1–K5、K7 定理清单（Lean 原文与状态）

全部定义与定理见 `NEW4/ChanExplore/Nine.lean`。

### K1（算术）— **已证**

辅助定义：
```lean
def ValidTriSplit (n : Nat) (t : Nat × Nat × Nat) : Prop :=
  t.1 + t.2.1 + t.2.2 = n ∧ 3 ≤ t.1 ∧ 3 ≤ t.2.1 ∧ 3 ≤ t.2.2 ∧
    t.1 % 2 = 1 ∧ t.2.1 % 2 = 1 ∧ t.2.2 % 2 = 1

def validTriSplits (n : Nat) : List (Nat × Nat × Nat) := ...
-- 配套已证：mem_validTriSplits, validTriSplits_nodup
```

Lean 定理陈述原文：
```lean
theorem k1_no_split_of_lt_nine {n : Nat} (hn : n < 9) :
    ¬ ∃ t, ValidTriSplit n t

theorem k1_no_split_of_even {n : Nat} (he : n % 2 = 0) :
    ¬ ∃ t, ValidTriSplit n t

theorem k1_nine_unique (t : Nat × Nat × Nat) :
    ValidTriSplit 9 t ↔ t = (3, 3, 3)

theorem k1_validTriSplits_nine : validTriSplits 9 = [(3, 3, 3)]

theorem k1_card (m : Nat) :
    (validTriSplits (9 + 2 * m)).length = (m + 1) * (m + 2) / 2

theorem k1_unique_iff_nine_length (n : Nat) :
    (validTriSplits n).length = 1 ↔ n = 9

theorem k1_existsUnique_iff_nine (n : Nat) :
    (∃! t, ValidTriSplit n t) ↔ n = 9
```

### K2（底层冗余）— **已证**（含不共端反例见证）

Lean 定理陈述原文：
```lean
theorem k2_zigzag_window9_imp_overlaps (z : Zigzag P) (i : Nat)
    (hw : (Center.window? z.val.items i (i + 9)).isSome = true) :
    match BlockRule.coarsen z.val.items i (i + 3) .firstSegment,
          BlockRule.coarsen z.val.items (i + 3) (i + 6) .firstSegment,
          BlockRule.coarsen z.val.items (i + 6) (i + 9) .firstSegment with
    | some a, some b, some c => overlapsList a.range [b.range, c.range]
    | _, _, _ => False

theorem k2_zigzag_nineAt_eq_window9 (z : Zigzag P) (i : Nat) :
    nineAt z.val.items i = (Center.window? z.val.items i (i + 9)).isSome

theorem k2_nonZigzag_counterexample :
    (Center.window? nonZigzagWitness.items 0 9).isSome = true ∧
      nineAt nonZigzagWitness.items 0 = false
```
说明：证明使用通用引理 `zigzag_window_triHulls_overlap` 与三区间一维 Helly 引理 `overlapsList_three_of_pairwise`。反例 `nonZigzagWitness : AltSeq Nat` 保持方向严格交替但不共端：前 3 段为 `[0,2]`（核 `[0,2]`），中 3 段为 `[2,3]`，后 3 段为 `[0,1]`；三凸包 `[0,2], [2,3], [0,1]` 无公共交，证明上层（不共端）确实需要第二个条件。

### K3（相邻引理与中间组）— **已证**（(a)(b)(c)(d) 全部已证）

Lean 定理陈述原文：
```lean
theorem zigzag_seedBounds_eq (z : Zigzag P) {k : Nat} (hk : k + 3 ≤ z.val.items.length) :
    seedBounds (z.val.items[k]'(by omega)) (z.val.items[k + 1]'(by omega)) (z.val.items[k + 2]'(by omega)) =
      (max (z.val.items[k]'(by omega)).range.lo (z.val.items[k + 2]'(by omega)).range.lo,
       min (z.val.items[k]'(by omega)).range.hi (z.val.items[k + 2]'(by omega)).range.hi)

theorem k3a_zigzag_canSeedCenter_iff_overlaps (z : Zigzag P) {k : Nat}
    (hk : k + 3 ≤ z.val.items.length) :
    Center.CanSeedCenter z.val.items k = true ↔
      overlaps (z.val.items[k]'(by omega)).range (z.val.items[k + 2]'(by omega)).range

theorem k3a_zigzag_not_canSeedCenter_iff (z : Zigzag P) {k : Nat}
    (hk : k + 3 ≤ z.val.items.length) :
    Center.CanSeedCenter z.val.items k = false ↔
      ¬ overlaps (z.val.items[k]'(by omega)).range (z.val.items[k + 2]'(by omega)).range

theorem k3b_zigzag_next_canSeedCenter_of_not (z : Zigzag P) {k : Nat}
    (hk : k + 4 ≤ z.val.items.length) (hno : Center.CanSeedCenter z.val.items k = false) :
    Center.CanSeedCenter z.val.items (k + 1) = true

theorem k3c_zigzag_mid_canSeedCenter_of_window6 (z : Zigzag P) {i : Nat}
    (hw : (Center.window? z.val.items i (i + 6)).isSome = true) :
    Center.CanSeedCenter z.val.items (i + 3) = true

theorem k3c_zigzag_mid_canSeedCenter_of_window9 (z : Zigzag P) {i : Nat}
    (hw : (Center.window? z.val.items i (i + 9)).isSome = true) :
    Center.CanSeedCenter z.val.items (i + 3) = true

theorem k3d_last_group_not_seed_witness :
    (Center.window? k3dWitness.val.items 0 9).isSome = true ∧
      nineAt k3dWitness.val.items 0 = true ∧
      Center.CanSeedCenter k3dWitness.val.items 3 = true ∧
      Center.CanSeedCenter k3dWitness.val.items 6 = false
```
其中 `k3dWitness` 由顶点价位 `[0,2,0,2,0,3,2,3,0,1]` 构造，且 K3(c) 实则只需六段窗口即成立。

### K4（九或十一）— **原字面陈述被否定；正向半条 + 两条修正版 + 无界否定族 + `0..4` 鸽巢解释均已证**

1. **正向半条（已证）**：
```lean
theorem k4_nine_tri333_iff_pos6 (z : Zigzag P) {i : Nat}
    (hw : (Center.window? z.val.items i (i + 9)).isSome = true) :
    (Center.CanSeedCenter z.val.items i = true ∧
     Center.CanSeedCenter z.val.items (i + 3) = true ∧
     Center.CanSeedCenter z.val.items (i + 6) = true ∧
     triHullsOverlap z.val.items i 3 3 3 = true) ↔
    Center.CanSeedCenter z.val.items (i + 6) = true
```

2. **原陈述被否定（已证反例与无界否定族）**：
原陈述要求「11 段窗口成立 ⇒ 存在属于 `{(3,3,3), (3,5,3)}` 的三分法，使每组**前三段**成核且三凸包重合」。该陈述不成立：在价位 `0..5` 的 11 段链 `k4Counterexample = segsOfPrices [0,5,0,5,0,5,4,5,2,3,0,1]` 上，11 段全在核 `[0,5]` 内，但位置 6（`[4,5],[2,5],[2,3]`）与位置 8（`[2,3],[0,3],[0,1]`）均不成核，全部长度 `≤ 11` 的奇数三分法皆失败。更一般地，对任意 `m` 可构造阶梯下降链 `staircaseZigzag m`（长 `9+2m`、价位 `0..2m+3`），使任意长度 `≤ 9+2m` 的奇数三分法其第三组起点 `a+b` 都不成核：

```lean
theorem k4_original_refuted :
    (Center.window? k4Counterexample.val.items 0 11).isSome = true ∧
      Center.CanSeedCenter k4Counterexample.val.items 6 = false ∧
      Center.CanSeedCenter k4Counterexample.val.items 8 = false

theorem k4_counterexample_no_odd_head_split :
    ∀ n ≤ 11, ∀ a b c, ValidTriSplit n (a, b, c) →
      Center.CanSeedCenter k4Counterexample.val.items (a + b) = false

theorem k4_odd_head_unbounded (m : Nat) :
    (staircaseZigzag m).val.items.length = 9 + 2 * m ∧
    (∀ s ∈ (staircaseZigzag m).val.items, s.range.lo < s.range.hi) ∧
    (Center.window? (staircaseZigzag m).val.items 0 (9 + 2 * m)).isSome = true ∧
    (∀ n ≤ 9 + 2 * m, ∀ a b c, ValidTriSplit n (a, b, c) →
      Center.CanSeedCenter (staircaseZigzag m).val.items (a + b) = false)
```

3. **起草人 `0..4` 试算为何未见反例（鸽巢定理，已证）**：
在严格非退化交替共端链上，位置 `k` 与 `k+2` 同时不成核需要 6 个严格递增端点价位，故在价位 `0..4`（端点 `< 5`）上必然不存在双偶失败，`{(3,3,3), (3,5,3)}` 在 `0..4` 上恰好成立（而 `0..5` 枚举出 144 条 11 段反例）：
```lean
theorem k4_five_prices_no_double_even_fail (z : Zigzag Nat)
    (hnondeg : ∀ s ∈ z.val.items, s.range.lo < s.range.hi)
    (hbound : ∀ s ∈ z.val.items, s.range.hi < 5)
    {k : Nat} (hk : k + 5 ≤ z.val.items.length) :
    Center.CanSeedCenter z.val.items k = true ∨
      Center.CanSeedCenter z.val.items (k + 2) = true

theorem k4_five_prices_window11_oddHead (z : Zigzag Nat)
    (hnondeg : ∀ s ∈ z.val.items, s.range.lo < s.range.hi)
    (hbound : ∀ s ∈ z.val.items, s.range.hi < 5)
    {i : Nat} (hw : (Center.window? z.val.items i (i + 11)).isSome = true) :
    ∃ a b c, ((a, b, c) = (3, 3, 3) ∨ (a, b, c) = (3, 5, 3)) ∧
      Center.CanSeedCenter z.val.items i = true ∧
      Center.CanSeedCenter z.val.items (i + a) = true ∧
      Center.CanSeedCenter z.val.items (i + a + b) = true ∧
      triHullsOverlap z.val.items i a b c = true
```

4. **两条在任意 `Zigzag P` 上成立的修正定理（已证）**：
- **修正 A（允许偶数组、保持每组前三段成核 ⇒ 九或十，`{(3,3,3), (3,4,3)}`）**，且附带**自动触核引理**：九段同核而位置 `i+6` 不成核时，只要链长 `≥ i+10`，第 10 段**必然自动触核**（绝不会在第 10 段脱核）：
```lean
theorem k4_zigzag_window9_pos6_false_imp_window10 (z : Zigzag P) {i : Nat}
    (hw9 : (Center.window? z.val.items i (i + 9)).isSome = true)
    (h6 : Center.CanSeedCenter z.val.items (i + 6) = false)
    (hlen10 : i + 10 ≤ z.val.items.length) :
    (Center.window? z.val.items i (i + 10)).isSome = true

theorem k4A_zigzag_window10_triHead (z : Zigzag P) {i : Nat}
    (hw : (Center.window? z.val.items i (i + 10)).isSome = true) :
    ∃ a b c, ((a, b, c) = (3, 3, 3) ∨ (a, b, c) = (3, 4, 3)) ∧
      Center.CanSeedCenter z.val.items i = true ∧
      Center.CanSeedCenter z.val.items (i + a) = true ∧
      Center.CanSeedCenter z.val.items (i + a + b) = true ∧
      triHullsOverlap z.val.items i a b c = true
```
- **修正 B（保持每组奇数段、放宽为每组内含中枢 `hasSeedIn` ⇒ 九或十一，`{(3,3,3), (3,3,5)}`）**：
```lean
theorem k4B_zigzag_window11_oddTriInner (z : Zigzag P) {i : Nat}
    (hw : (Center.window? z.val.items i (i + 11)).isSome = true) :
    ∃ a b c, ((a, b, c) = (3, 3, 3) ∨ (a, b, c) = (3, 3, 5)) ∧
      ValidTriSplit (a + b + c) (a, b, c) ∧
      hasSeedIn z.val.items i (i + a) = true ∧
      hasSeedIn z.val.items (i + a) (i + a + b) = true ∧
      hasSeedIn z.val.items (i + a + b) (i + a + b + c) = true ∧
      triHullsOverlap z.val.items i a b c = true
```

### K5（级别恒等式）— **已证**（第二条件逐位等价 + 整体与三块成核的两处差异见证）

Lean 定理陈述原文：
```lean
theorem overlapsList_three_eq_canSeedCenter (a b c : Seg P) :
    decide (overlapsList a.range [b.range, c.range]) = Center.CanSeedCenter [a, b, c] 0

theorem overlapsList_three_eq_window3 (a b c : Seg P) :
    decide (overlapsList a.range [b.range, c.range]) = (Center.window? [a, b, c] 0 3).isSome

theorem k5_nineAtSecond_eq_upperCanSeed (xs : List (Seg P)) (i : Nat) (dir : CoarseDirPolicy) :
    nineAtSecond xs i = (coarseTri333 xs i dir).any (fun up => Center.CanSeedCenter up 0)

theorem k5_nineAtSecond_eq_upperWindow3 (xs : List (Seg P)) (i : Nat) (dir : CoarseDirPolicy) :
    nineAtSecond xs i = (coarseTri333 xs i dir).any (fun up => (Center.window? up 0 3).isSome)

theorem k5_nineAt_eq_window9_and_upperWindow3 (xs : List (Seg P)) (i : Nat) (dir : CoarseDirPolicy) :
    nineAt xs i =
      ((Center.window? xs i (i + 9)).isSome &&
        (coarseTri333 xs i dir).any (fun up => (Center.window? up 0 3).isSome))

theorem k5_stage_bottom_ascend_eq_nineAtSecond (base : AltSeq P) {i : Nat}
    (hlen : i + 9 ≤ base.items.length) (dir : CoarseDirPolicy) :
    ∃ up : Stage P,
      (Stage.bottom base).ascend dir [i, i + 3, i + 6, i + 9] = some ([i, i + 3, i + 6, i + 9], up) ∧
      nineAtSecond base.items i = Center.CanSeedCenter up.items 0 ∧
      nineAtSecond base.items i = (Center.window? up.items 0 3).isSome

theorem k5_general_three_blocks_not_nineAt :
    Center.CanSeedCenter k5GeneralWitness.val.items 0 = true ∧
    Center.CanSeedCenter k5GeneralWitness.val.items 3 = true ∧
    Center.CanSeedCenter k5GeneralWitness.val.items 6 = true ∧
    nineAtSecond k5GeneralWitness.val.items 0 = true ∧
    (Center.window? k5GeneralWitness.val.items 0 9).isSome = false ∧
    nineAt k5GeneralWitness.val.items 0 = false
```

说明：
- **第二条件本身**：对**任意**段列 `xs`（不要求交替或共端）和任意 `dir : CoarseDirPolicy`，`nineAt` 的第二条件与把 `[i,i+3), [i+3,i+6), [i+6,i+9)` 分别 `coarsen`（亦即 `Stage.ascend` 升层）后在上层调用 `CanSeedCenter _ 0` / `(Center.window? _ 0 3).isSome` **逐位相等**，无方向/共端/区间取法差异（因成核只读 `range` 凸包）。
- **但整条 `nineAt` 不等于「先按 3+3+3 切成三个各自成核的本级块，再在上层成核」**：(1) `nineAt` 少检查第三块自身成核（见证 `k3dWitness`：`nineAt = true` 但 `CanSeedCenter _ 6 = false`）；(2) `nineAt` 多要求九段同核（见证 `k5GeneralWitness` `[0,1,0,1,0,1,0,3,2,3]`：三块各自成核且上层成核，但 `nineAt = false`）。

### K7（无参数的升级候选）— **已证**（对应 K4 修正版的两个无参数候选 + 对照 C 的 13 段逃逸见证）

定义（均不含数字 9/10/11，仅含成核/三组常数 3）：
```lean
def upgradeLenHead? (xs : List (Seg P)) (i : Nat) : Option Nat :=
  (List.range (xs.length - i + 1)).find? fun n =>
    (Center.window? xs i (i + n)).isSome && hasTriHeadSplit xs i n

def upgradeLenOddInner? (xs : List (Seg P)) (i : Nat) : Option Nat :=
  (List.range (xs.length - i + 1)).find? fun n =>
    (Center.window? xs i (i + n)).isSome && hasOddTriInnerSplit xs i n

def upgradeLenOddHead? (xs : List (Seg P)) (i : Nat) : Option Nat :=
  (List.range (xs.length - i + 1)).find? fun n =>
    (Center.window? xs i (i + n)).isSome && hasOddTriHeadSplit xs i n
```

Lean 定理陈述原文：
```lean
theorem k7A_upgradeLenHead_values (z : Zigzag P) {i n : Nat}
    (h : upgradeLenHead? z.val.items i = some n) :
    n = 9 ∨ n = 10

theorem k7A_upgradeLenHead_eq_nine_iff (z : Zigzag P) {i : Nat}
    (hw : (Center.window? z.val.items i (i + 9)).isSome = true) :
    upgradeLenHead? z.val.items i = some 9 ↔ Center.CanSeedCenter z.val.items (i + 6) = true

theorem k7A_upgradeLenHead_of_window10 (z : Zigzag P) {i : Nat}
    (hw : (Center.window? z.val.items i (i + 10)).isSome = true) :
    upgradeLenHead? z.val.items i =
      if Center.CanSeedCenter z.val.items (i + 6) then some 9 else some 10

theorem k7A_upgradeLenHead_of_window9_len10 (z : Zigzag P) {i : Nat}
    (hw9 : (Center.window? z.val.items i (i + 9)).isSome = true)
    (hlen10 : i + 10 ≤ z.val.items.length) :
    upgradeLenHead? z.val.items i =
      if Center.CanSeedCenter z.val.items (i + 6) then some 9 else some 10

theorem k7B_upgradeLenOddInner_values (z : Zigzag P) {i n : Nat}
    (h : upgradeLenOddInner? z.val.items i = some n) :
    n = 9 ∨ n = 11

theorem k7B_upgradeLenOddInner_eq_nine_iff (z : Zigzag P) {i : Nat}
    (hw : (Center.window? z.val.items i (i + 9)).isSome = true) :
    upgradeLenOddInner? z.val.items i = some 9 ↔ Center.CanSeedCenter z.val.items (i + 6) = true

theorem k7B_upgradeLenOddInner_of_window11 (z : Zigzag P) {i : Nat}
    (hw : (Center.window? z.val.items i (i + 11)).isSome = true) :
    upgradeLenOddInner? z.val.items i =
      if Center.CanSeedCenter z.val.items (i + 6) then some 9 else some 11

theorem k7_contrast_witnesses :
    upgradeLenOddHead? k4Counterexample.val.items 0 = none ∧
    upgradeLenHead? k4Counterexample.val.items 0 = some 10 ∧
    upgradeLenOddInner? k4Counterexample.val.items 0 = some 11 ∧
    upgradeLenOddHead? k7ThirteenWitness.val.items 0 = some 13 ∧
    upgradeLenHead? k7ThirteenWitness.val.items 0 = some 10 ∧
    upgradeLenOddInner? k7ThirteenWitness.val.items 0 = some 11
```

---

## 全部见证的输入与求值输出

| 见证名 | 输入形态 | 关键内核验证输出 |
|---|---|---|
| `nonZigzagWitness` (K2) | `AltSeq Nat`（不共端）：3×`[0,2]` + 3×`[2,3]` + 3×`[0,1]`，方向交替 | `(window? _ 0 9).isSome = true`, `nineAt _ 0 = false` |
| `k3dWitness` (K3d) | 顶点 `[0,2,0,2,0,3,2,3,0,1]`（9 段 `Zigzag`） | `window? 0 9 = some`, `nineAt 0 = true`, `CanSeedCenter 3 = true`, `CanSeedCenter 6 = false` |
| `k4Counterexample` (K4) | 顶点 `[0,5,0,5,0,5,4,5,2,3,0,1]`（11 段 `Zigzag`） | `window? 0 11 = some`, `CanSeedCenter 6 = false`, `CanSeedCenter 8 = false`, `upgradeLenOddHead? = none`, `upgradeLenHead? = some 10`, `upgradeLenOddInner? = some 11` |
| `k5GeneralWitness` (K5) | 顶点 `[0,1,0,1,0,1,0,3,2,3]`（9 段 `Zigzag`） | `CanSeedCenter 0/3/6 = true`, `nineAtSecond 0 = true`, `(window? 0 9).isSome = false`, `nineAt 0 = false` |
| `k7ThirteenWitness` (K7) | 顶点 `[0,5,0,5,0,5,4,5,2,3,0,1,0,1]`（13 段 `Zigzag`） | `upgradeLenOddHead? 0 = some 13`, `upgradeLenHead? 0 = some 10`, `upgradeLenOddInner? 0 = some 11` |

---

## K6（塔的对照、求值与枚举）

### 1. 机制说明

在现行 `LevelTower` 与 `Stage.ascend` 中，`BlockRule.rank` 只产出切点并按分值竞优，**升层器对 `carryClass = some 1`（升级块）与 `some 0`（普通块）不作区分**：每个切出来的第 0 层块 `[i, j)` 都经 `BlockRule.coarsen` 合并成第 1 层的 **1 个 `Seg`**（值域取整块凸包，方向取首段）。因此，`carryNineRule` 把一个九段升级块 `[0, 9)` 在塔里表示成**上一层的 1 个段**，而非直接算作 1 个上层中枢，也不拆成 3 个上层段再去第 1 层成核（已由 `k6_pure9_carry_tower_is_single_upper_seg` 对真实 `LevelTower` 内核核验）。在同样的九段围绕同核输入上：`noCapRule` 因 9 段全触核而无脱核/破坏事件，切不出任何块（空塔 `[]`）；`sameLevelRule 0 _` 在第 0 层按固定 3 段窗口贪心切分（三组各自成核得 `[[0,3,6,9]]`，第三组不成核得 `[[0,3,6]]`），且不在第 1 层继续分解；`sameLevelRule 1 (carryNineRule default)` 第 0 层委托默认九段切出 `[0,9]`（上层仅 1 段，第 1 层不出块）；`sameLevelRule 1 noCapRule` 第 0 层即为空塔 `[]`。

### 2. 具体输入求值（`NEW4/ChanExplore/NineK6.lean`，均已内核验证 + `#eval`）

返回元组 `(原始切点行表, 各上层段区间列表, 顶层非零起点是否有块)`（注：`sameLevelRule 0 noCapRule` 与 `sameLevelRule 0 carryDef` 在 `k=0` 上按定义逐位相同）：

| 输入（顶点价位） | `carryNineRule default` | `noCapRule` | `sameLevelRule 0 _` | `sameLevelRule 1 carryDef` | `sameLevelRule 1 noCapRule` |
|---|---|---|---|---|---|
| **Pure9** `[0,1,0,1,0,1,0,1,0,1]` (9段同核全成核) | `([[0,9]], [[(0,1)]], false)` *(class=1, score=2)* | `([], [], false)` | `([[0,3,6,9]], [[(0,1),(0,1),(0,1)]], false)` | `([[0,9]], [[(0,1)]], false)` | `([], [], false)` |
| **LastFail9** `[0,2,0,2,0,3,2,3,0,1]` (9段同核末组不成核) | `([[0,9]], [[(0,3)]], false)` *(class=1)* | `([], [], true)` | `([[0,3,6]], [[(0,2),(0,3)]], false)` | `([[0,9]], [[(0,3)]], false)` | `([], [], true)` |
| **General9** `[0,1,0,1,0,1,0,3,2,3]` (9段 069:423) | `([[0,7]], [[(0,3)]], false)` | `([[0,7]], [[(0,3)]], false)` | `([[0,3,6,9]], [[(0,1),(0,1),(0,3)]], false)` | `([[0,7]], [[(0,3)]], false)` | `([[0,7]], [[(0,3)]], false)` |
| **General10** `[0,1,0,3,2,3,0,1,0,3,2]` (10段 069:423) | `([[0,3,6,9]], [[(0,3),(0,3),(0,3)]], false)` | `([], [], true)` | `([[0,3,6,9]], [[(0,3),(0,3),(0,3)]], false)` | **`([[0,3,6,9], [0,9]], [[(0,3),(0,3),(0,3)], [(0,3)]], false)`** | `([], [], true)` |

### 3. 全量枚举表（价位 `0..4` 与 `0..5`，长度 9 / 10 / 11）

由 `enum_k6.cpp` 全量枚举（日志 `ENUM_K6.log`），并抽取 84 条覆盖全部关键桶的样本通过 `verify_samples.lean` 对拍 `Chan/Defs` 与 `ChanExplore/Nine.lean` 真实定义：**84/84 逐位一致**（`LEAN_ORACLE_OK`）。

#### 主表：锚定起点 `i = 0`（考察前 9 段 `[0..9)`）

注：(iv) 统计在 (iii) 这批输入上，塔中出现第 1 层块（`cuts.length ≥ 2`）的条数。在全部 6 组枚举里，**`TopZero` 贪心塔与旧 `IsLocalCanonical`（额外要求 `why = 0`）给出的 (iv) 读数完全相同**（0 差异）。所有 6 组中 `(i)` 条件下「三凸包无公共交」与「中间组不成核」均为 **0**（印证 K2 与 K3c）；`0..5` 长度 9 全部读数与起草人试算逐位一致。

| 价位 | 长度 | 总链数 | (i) 九段同核 | (ii) 其中末组不成核 | (iii) 三组成核且凸包重合但非九段同核 | (iv) `carry` 现 L1 块 | (iv) `noCap` 现 L1 块 | (iv) `sl1(carry)` 现 L1 块 | (iv) `sl1(noCap)` 现 L1 块 | 附注：在 (iii) 上 `carry` L0 触发 `carryClass=1`（途径二） |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `0..4` | 9 | 97,240 | 74,344 | 1,416 | 16,424 | 0 | 0 | 0 | 0 | 8,756 |
| `0..4` | 10 | 279,994 | 222,358 | 1,920 | 41,870 | 0 | 0 | 94 | 0 | 31,588 |
| `0..4` | 11 | 806,208 | 634,862 | 7,176 | 124,026 | 0 | 0 | 130 | 0 | 103,692 |
| `0..5` | 9 | 717,342 | 497,822 | 12,008 | 151,212 | 0 | 0 | 0 | 0 | 82,638 |
| `0..5` | 10 | 2,520,286 | 1,835,716 | 21,008 | 484,654 | 0 | 0 | 1,584 | 0 | 367,082 |
| `0..5` | 11 | 8,854,588 | 6,381,862 | 94,312 | 1,738,784 | 0 | 0 | 3,296 | 0 | 1,463,084 |

**为何 (iv) 几乎全为 0**：
- `carryNineRule default` 与 `noCapRule`：闭合一个第 1 层块至少需要 4 个第 1 层段（脱核/破坏），每个第 0 层块至少 3 段，故总长 `≤ 11` 上结构性恒为 `0`。
- `sameLevelRule 1 noCapRule`：在共端 `Zigzag` 上，`noCapRule` 无法在 `k = z.stop` 跳空闭合，单个第 0 层块至少 4 段，3 块需至少 12 段，故总长 `≤ 11` 上结构性恒为 `0`。
- `sameLevelRule 1 (carryNineRule default)`：仅在 10/11 段上认出 `0.10%–0.33%`（如 `General10`：前两块都在第 3 段脱核且绕过 `z.start + 3 ≤ k` 途径二门控，切出 `[0,3,6,9]` 后由目标深度 1 合成第 1 层块 `[0,9]`）；而 55%–84% 的 (iii) 输入在 L0 已被途径二（`earlyTimingPullback`）标为 `carryClass = some 1` 并把前后两枢合为 1 个 L0 块，因此不会形成 3 个 L1 段。

**附注（滑移起点口径：`∃ s ∈ [0, n-9]` 满足条件）**：`0..4` 长度 10/11 的 (iii) 为 `60,736` / `208,152`，四规则 (iv) 与主表完全相同（`0 / 0 / 94 / 0` 与 `0 / 0 / 130 / 0`）；`0..5` 长度 10/11 的 (iii) 为 `705,370` / `2,918,046`，四规则 (iv) 为 `0 / 0 / 1,584 / 0` 与 `0 / 0 / 3,352 / 0`（TopZero 与 LocalCanonical 仍完全相同）。

### 4. K7 无参数候选与现行「恒在 9 截」的差异统计（在 `i = 0` 满足九段同核的输入上）

对所有满足 `window? xs 0 9` 的输入，现行 `nineAt` 恒在 9 截；各无参数候选与「恒在 9 截」**不同**的条数恰等于 `lastFail`（位置 6 不成核），细分如下：

| 价位 | 长度 | (i) 九段同核 | 差异总数 (= (ii) 末组不成核) | 候选 A (`Head`): 9 / 10 / `none` | 候选 B (`OddInner`): 9 / 11 / `none` | 对照 C (`OddHead`): 9 / 11 / `none` | 其中 11 段同核却 C=`none` |
|---:|---:|---:|---:|---|---|---|---:|
| `0..4` | 9 | 74,344 | 1,416 | 72,928 / 0 / 1,416 | 72,928 / 0 / 1,416 | 72,928 / 0 / 1,416 | 0 |
| `0..4` | 10 | 222,358 | 1,920 | 220,438 / **1,920** / **0** | 220,438 / 0 / 1,920 | 220,438 / 0 / 1,920 | 0 |
| `0..4` | 11 | 634,862 | 7,176 | 627,686 / **7,176** / **0** | 627,686 / 6,896 / 280 | 627,686 / 6,896 / 280 | **0** |
| `0..5` | 9 | 497,822 | 12,008 | 485,814 / 0 / 12,008 | 485,814 / 0 / 12,008 | 485,814 / 0 / 12,008 | 0 |
| `0..5` | 10 | 1,835,716 | 21,008 | 1,814,708 / **21,008** / **0** | 1,814,708 / 0 / 21,008 | 1,814,708 / 0 / 21,008 | 0 |
| `0..5` | 11 | 6,381,862 | 94,312 | 6,287,550 / **94,312** / **0** | 6,287,550 / 88,424 / 5,888 | 6,287,550 / 88,280 / 6,032 | **144** |

亮点核验：
- 候选 A 在长度 10 与 11 上 `none` 恒为 **0**（与新证定理 `k4_zigzag_window9_pos6_false_imp_window10`、`k7A_upgradeLenHead_of_window9_len10` 完全吻合）；
- 候选 B 在长度 11 上，`none`（`280` / `5,888`）**全部**来自第 11 段脱核（`win9_lastFail - win11_lastFail`），11 段同核时 0 失败；
- 对照 C 在 `0..4` 长度 11 上 11 段同核时 `0` 失败（鸽巢定理），在 `0..5` 长度 11 上出现 **144** 条 11 段同核却无解的真实反例（与 K4 证伪完全吻合）。

---

## 构建、公理与完整性审计

1. **构建验证**（在 `/Volumes/AgentStorage/fm/tmp/fm-pre-nine/NEW4/` 下执行）：
   - `lake build`：退出码 `0`（3642 jobs，日志 `BUILD.log`）
   - `lake build --wfail`：退出码 `0`（3642 jobs，0 error / 0 warning，日志 `BUILD.wfail.log`）
2. **公理审计**（`AuditAxioms.lean` → `AXIOMS.log`）：
   - 覆盖 `ChanExplore.Nine`（65 条）与 `ChanExplore.NineK6`（5 条）共 **70 条公开定理**；
   - 全部只依赖标准公理子集 `{propext, Classical.choice, Quot.sound}`（其中 `k1_validTriSplits_nine` 零公理）；
   - 零 `sorry`、零 `sorryAx`、零自定义 `axiom`、零 `native_decide`、`partial def` 零出现。
3. **`Chan/Defs` 摘要比对**：
   - `defs-original.sha256`（`/Volumes/AgentStorage/fm/tmp/2296-new4/NEW4/Chan/Defs`，27 个文件）与 `defs-work.sha256`（本工作树，27 个文件）逐字节完全一致，`DEFS.diff` 为 **0 行**。
4. **磁盘占用**：APFS CoW 克隆工作树，新建文件总计不足 1 MiB（远低于 3 GiB 上限），`/Volumes/AgentStorage` 可用空间 `72 GiB`。

---

## 未完成事项与接续指引

- **任务目标 K1–K7 已全部完成并核验**，无残留 `sorry` 或未证草稿文件。
- 若后续要推进更长链的 K6 对比（例如长度 12–15 段，跨过 `carryNineRule` 与 `noCapRule` 闭合第 1 层块所需的最小 12 段门槛），可直接扩展 `enum_k6.cpp` 的长度上限（配合采样或抽样对拍）观察四条规则在 `≥ 12` 段上对 `069:423` 一般情形的识别率分化。
- 若后续需要讨论语义选择（不在本预研范围内），本报告已厘清四个正交维度供后续决策票使用：① 是否保留「单核延伸」前提 vs 放开到 `069:423` 三走势类型重合；② 是否允许偶数组（`9/10` + 第 10 段自动触核）vs 要求每组奇数段且组内含核（`9/11`）；③ 升级块在 `LevelTower` 中应当表示成上一层的 1 个段还是 1 个上层中枢（或拆为 3 个上层段）。
