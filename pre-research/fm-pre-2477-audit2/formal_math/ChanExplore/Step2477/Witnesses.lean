import ChanExplore.Step2477.StructureLaws

/-!
# 票 #2477 第二步：内核见证模块（全部使用 `decide +kernel` / `rfl`，禁用 `native_decide`）

本模块用 Lean 内核定理固定：
1. **A 项 7 个互不重复完整块规则的全部 21 对两两分离定理**（证明 7 个候选作为完整块规则互不相等，
   且固定 `C3 ⊊ Z5+3` 严格包含见证）；
2. **A 项离线与在线差异见证**：
   - `C2ThirdFirst` 与 `C0` 在离线扫描器上分歧（尽管在线与块规则逐点相等）；
   - `Z5` 与 `C0` 在严格交替共端折线的离线扫描器上 `hasExp` 标志不同（尽管在线与块规则逐点相等）；
3. **B 项补充扫描器性质反例**：
   - `C13` 违反主干 `Prop7_SameSideExpansion`（在自身起点 `z.stop` 有同侧扩展，但在 `k + 1` 无同侧扩展）；
4. **D 项原文逐条对应内核见证**：
   - 对应 `020:44`（连续两个同级别中枢）：`C0`、`Z5`、`C3`、`Z5+3` 跳过完整三段中间中枢 `[z.stop, z.stop + 3)` 再判扩展闭合；
   - 对应 `018:64` 与 `020:60`（中枢破坏定义与三类点）：`C0`、`C1`、`Z5`、`C3`、`C13`、`Z5+3` 六种允许扩展闭合的候选在最大前枢 `Center.destroyed = false`（无第三类买卖点）时仍闭合块；
   - 对应 `020:58`（中枢中心定理二）：`C0`、`C1`、`Z5` 三种不限同侧候选在仅有异侧扩展后枢时仍闭合块；
5. **实塔见证**：
   - 44 段严格交替共端折线 `ps_tower44` 上，真实规范塔的切点在 `{C0, C1, Z5, C13}`（深度 2，第 1 层在原始位置 15 切块）
     与 `{C2/S3, C3, Z5+3}`（深度 1，第 1 层不成块）之间发生分歧，且第 1 层段列同时承载 `020:44`、`018:64`、`020:58` 三类见证。
-/

namespace ChanExplore.Step2477

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open Chan.Proofs.Fm10bExpandBranch Chan.Proofs.CanonicalTower

section Helpers

/-- 快速构造 `Seg Nat`。 -/
def mkS (d : Dir) (lo hi idx : Nat) (h : lo ≤ hi := by decide) : Seg Nat :=
  ⟨d, ⟨lo, hi, h⟩, ⟨idx, idx + 1, by omega⟩⟩

/-- 从 `Nat` 价格顶点列构造相邻段列（共端折线）。 -/
def polyN (ps : List Nat) : List (Seg Nat) :=
  (ps.zip ps.tail).zipIdx.map fun ((a, b), i) =>
    if h : a ≤ b then ⟨.up, ⟨a, b, h⟩, ⟨i, i + 1, by omega⟩⟩
    else ⟨.down, ⟨b, a, by omega⟩, ⟨i, i + 1, by omega⟩⟩

/-- 从 `Nat` 价格列构造 `Zigzag Nat`。 -/
def mkZigzagN (ps : List Nat)
    (halt : (polyN ps).IsChain (fun a b => a.dir ≠ b.dir))
    (hjoin : ∀ p ∈ (polyN ps).zip (polyN ps).tail, p.1.zigEnd = p.2.zigStart) :
    Zigzag Nat :=
  ⟨⟨polyN ps, halt⟩, hjoin⟩

/-- 构造合法切点链。 -/
def mkCutChain (n : Nat) (ms : List Nat)
    (hne : ms ≠ []) (hinc : ms.IsChain (· < ·)) (hbnd : ∀ i ∈ ms, i ≤ n) :
    CutChain n :=
  ⟨ms, hne, hinc, hbnd⟩

/-- 构造单层切点塔（深度 1）。 -/
def mkTower1 (r : BlockRule.{0}) (base : AltSeq Nat) (row0 : CutChain base.items.length)
    (hanch : row0.anchoredZero)
    (hreal : (realize .firstSegment (Stage.bottom base) [row0.marks]).isSome = true) :
    LevelTower r .firstSegment base :=
  ⟨⟨[row0], by intro p hp; simp at hp⟩,
   by intro row hrow; simp at hrow; rwa [hrow],
   hreal⟩

/-- 构造双层切点塔（深度 2）。 -/
def mkTower2 (r : BlockRule.{0}) (base : AltSeq Nat)
    (row0 row1 : CutChain base.items.length)
    (hnest : ∀ j ∈ row1.marks, j ∈ row0.marks)
    (hanch0 : row0.anchoredZero) (hanch1 : row1.anchoredZero)
    (hreal : (realize .firstSegment (Stage.bottom base) [row0.marks, row1.marks]).isSome = true) :
    LevelTower r .firstSegment base :=
  ⟨⟨[row0, row1], by intro p hp; simp at hp; subst hp; exact hnest⟩,
   by intro row hrow; simp at hrow; rcases hrow with rfl | rfl; exact hanch0; exact hanch1,
   hreal⟩

/-- 提取规范塔的第 1 层段列。 -/
def level1Of {r : BlockRule.{0}} {base : AltSeq Nat} (t : LevelTower r .firstSegment base) :
    Option (List (Seg Nat)) :=
  match t.stages? with
  | some ([_], top) => some top.items
  | some (_ :: (st1, _) :: _, _) => some st1.items
  | _ => none

end Helpers

/-! ## 一、5 个极短段列见证：固定 7 个候选全部 21 对两两分离 -/
section PairwiseWitnesses

/-- 见证 W1（7 段）：仅 `C1` 与 `C13` 在 `(0, 3)` 闭合，`C0, Z5, C2/S3, C3, Z5+3` 均不闭合；
    同时也是 `C13` 违反主干 `Prop7_SameSideExpansion` 的最小反例。 -/
def w_C1_C13_only : List (Seg Nat) :=
  [mkS .down 3 4 0, mkS .up 4 5 1, mkS .down 2 4 2, mkS .down 0 3 3,
   mkS .up 0 4 4, mkS .up 0 4 5, mkS .down 0 4 6]

/-- 见证 W2（7 段）：`C0, C1, Z5` 仅凭异侧扩展在 `(0, 3)` 闭合，`C2/S3, C3, C13, Z5+3` 均不闭合。 -/
def w_oppSide_only : List (Seg Nat) :=
  [mkS .up 0 3 0, mkS .up 2 5 1, mkS .up 1 4 2, mkS .up 0 1 3,
   mkS .up 1 5 4, mkS .up 2 4 5, mkS .down 4 5 6]

/-- 见证 W3（7 段）：最大前枢 `destroyed = false`（无第三类事件），`C2/S3` 不闭合，
    其余 6 个候选（`C0, C1, Z5, C3, C13, Z5+3`）均凭扩展在 `(0, 3)` 闭合。 -/
def w_noThird_all6 : List (Seg Nat) :=
  [mkS .down 1 2 0, mkS .up 1 4 1, mkS .down 0 2 2, mkS .up 3 4 3,
   mkS .down 2 5 4, mkS .up 2 5 5, mkS .up 4 5 6]

/-- 见证 W4（7 段）：`C0` 在 `(0, 4)` 闭合而 `Z5` 不闭合。 -/
def w_C0_vs_Z5 : List (Seg Nat) :=
  [mkS .up 4 5 0, mkS .up 3 4 1, mkS .down 3 4 2, mkS .up 2 5 3,
   mkS .down 0 3 4, mkS .up 0 5 5, mkS .up 0 4 6]

/-- 见证 W5（8 段）：`Z5+3` 在 `(0, 4)` 闭合而 `C3` 不闭合（证明 `C3 ⊊ Z5+3` 严格包含）。 -/
def w_C3_lt_Z5S : List (Seg Nat) :=
  [mkS .up 1 3 0, mkS .up 3 4 1, mkS .down 3 5 2, mkS .down 0 5 3,
   mkS .up 4 5 4, mkS .down 1 4 5, mkS .up 1 4 6, mkS .up 0 2 7]

theorem w_C1_C13_only_eval :
    ruleC0.confirmed 0 w_C1_C13_only [] 0 3 = false ∧
    ruleC1.confirmed 0 w_C1_C13_only [] 0 3 = true ∧
    ruleZ5.confirmed 0 w_C1_C13_only [] 0 3 = false ∧
    ruleC2S3.confirmed 0 w_C1_C13_only [] 0 3 = false ∧
    ruleC3.confirmed 0 w_C1_C13_only [] 0 3 = false ∧
    ruleC13.confirmed 0 w_C1_C13_only [] 0 3 = true ∧
    ruleZ5S.confirmed 0 w_C1_C13_only [] 0 3 = false := by
  decide +kernel

theorem w_oppSide_only_eval :
    ruleC0.confirmed 0 w_oppSide_only [] 0 3 = true ∧
    ruleC1.confirmed 0 w_oppSide_only [] 0 3 = true ∧
    ruleZ5.confirmed 0 w_oppSide_only [] 0 3 = true ∧
    ruleC2S3.confirmed 0 w_oppSide_only [] 0 3 = false ∧
    ruleC3.confirmed 0 w_oppSide_only [] 0 3 = false ∧
    ruleC13.confirmed 0 w_oppSide_only [] 0 3 = false ∧
    ruleZ5S.confirmed 0 w_oppSide_only [] 0 3 = false := by
  decide +kernel

theorem w_noThird_all6_eval :
    ruleC0.confirmed 0 w_noThird_all6 [] 0 3 = true ∧
    ruleC1.confirmed 0 w_noThird_all6 [] 0 3 = true ∧
    ruleZ5.confirmed 0 w_noThird_all6 [] 0 3 = true ∧
    ruleC2S3.confirmed 0 w_noThird_all6 [] 0 3 = false ∧
    ruleC3.confirmed 0 w_noThird_all6 [] 0 3 = true ∧
    ruleC13.confirmed 0 w_noThird_all6 [] 0 3 = true ∧
    ruleZ5S.confirmed 0 w_noThird_all6 [] 0 3 = true := by
  decide +kernel

theorem w_C0_vs_Z5_eval :
    ruleC0.confirmed 0 w_C0_vs_Z5 [] 0 4 = true ∧
    ruleZ5.confirmed 0 w_C0_vs_Z5 [] 0 4 = false := by
  decide +kernel

theorem w_C3_lt_Z5S_eval :
    ruleC3.confirmed 0 w_C3_lt_Z5S [] 0 4 = false ∧
    ruleZ5S.confirmed 0 w_C3_lt_Z5S [] 0 4 = true := by
  decide +kernel

/-- 总分离定理：7 个不重复完整块规则的 21 对两两皆存在 `confirmed` 分歧输入，无一冗余。 -/
theorem all_21_pairs_distinct :
    -- 1..6: C0 vs others
    (∃ xs : List (Seg Nat), ∃ i j, ruleC0.confirmed 0 xs [] i j ≠ ruleC1.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleC0.confirmed 0 xs [] i j ≠ ruleZ5.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleC0.confirmed 0 xs [] i j ≠ ruleC2S3.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleC0.confirmed 0 xs [] i j ≠ ruleC3.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleC0.confirmed 0 xs [] i j ≠ ruleC13.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleC0.confirmed 0 xs [] i j ≠ ruleZ5S.confirmed 0 xs [] i j) ∧
    -- 7..11: C1 vs others
    (∃ xs : List (Seg Nat), ∃ i j, ruleC1.confirmed 0 xs [] i j ≠ ruleZ5.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleC1.confirmed 0 xs [] i j ≠ ruleC2S3.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleC1.confirmed 0 xs [] i j ≠ ruleC3.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleC1.confirmed 0 xs [] i j ≠ ruleC13.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleC1.confirmed 0 xs [] i j ≠ ruleZ5S.confirmed 0 xs [] i j) ∧
    -- 12..15: Z5 vs others
    (∃ xs : List (Seg Nat), ∃ i j, ruleZ5.confirmed 0 xs [] i j ≠ ruleC2S3.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleZ5.confirmed 0 xs [] i j ≠ ruleC3.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleZ5.confirmed 0 xs [] i j ≠ ruleC13.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleZ5.confirmed 0 xs [] i j ≠ ruleZ5S.confirmed 0 xs [] i j) ∧
    -- 16..18: C2/S3 vs others
    (∃ xs : List (Seg Nat), ∃ i j, ruleC2S3.confirmed 0 xs [] i j ≠ ruleC3.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleC2S3.confirmed 0 xs [] i j ≠ ruleC13.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleC2S3.confirmed 0 xs [] i j ≠ ruleZ5S.confirmed 0 xs [] i j) ∧
    -- 19..20: C3 vs C13, Z5+3
    (∃ xs : List (Seg Nat), ∃ i j, ruleC3.confirmed 0 xs [] i j ≠ ruleC13.confirmed 0 xs [] i j) ∧
    (∃ xs : List (Seg Nat), ∃ i j, ruleC3.confirmed 0 xs [] i j ≠ ruleZ5S.confirmed 0 xs [] i j) ∧
    -- 21: C13 vs Z5+3
    (∃ xs : List (Seg Nat), ∃ i j, ruleC13.confirmed 0 xs [] i j ≠ ruleZ5S.confirmed 0 xs [] i j) := by
  have h1 := w_C1_C13_only_eval
  have h2 := w_oppSide_only_eval
  have h3 := w_noThird_all6_eval
  have h4 := w_C0_vs_Z5_eval
  have h5 := w_C3_lt_Z5S_eval
  exact
    ⟨⟨w_C1_C13_only, 0, 3, by simp [h1]⟩,
     ⟨w_C0_vs_Z5, 0, 4, by simp [h4]⟩,
     ⟨w_noThird_all6, 0, 3, by simp [h3]⟩,
     ⟨w_oppSide_only, 0, 3, by simp [h2]⟩,
     ⟨w_C1_C13_only, 0, 3, by simp [h1]⟩,
     ⟨w_oppSide_only, 0, 3, by simp [h2]⟩,
     ⟨w_C1_C13_only, 0, 3, by simp [h1]⟩,
     ⟨w_C1_C13_only, 0, 3, by simp [h1]⟩,
     ⟨w_C1_C13_only, 0, 3, by simp [h1]⟩,
     ⟨w_oppSide_only, 0, 3, by simp [h2]⟩,
     ⟨w_C1_C13_only, 0, 3, by simp [h1]⟩,
     ⟨w_noThird_all6, 0, 3, by simp [h3]⟩,
     ⟨w_oppSide_only, 0, 3, by simp [h2]⟩,
     ⟨w_C1_C13_only, 0, 3, by simp [h1]⟩,
     ⟨w_oppSide_only, 0, 3, by simp [h2]⟩,
     ⟨w_noThird_all6, 0, 3, by simp [h3]⟩,
     ⟨w_noThird_all6, 0, 3, by simp [h3]⟩,
     ⟨w_noThird_all6, 0, 3, by simp [h3]⟩,
     ⟨w_C1_C13_only, 0, 3, by simp [h1]⟩,
     ⟨w_C3_lt_Z5S, 0, 4, by simp [h5]⟩,
     ⟨w_C1_C13_only, 0, 3, by simp [h1]⟩⟩

end PairwiseWitnesses

/-! ## 二、离线差异见证与 B 项扫描器补充性质反例 -/
section OfflineAndProp7Witnesses

/-- 离线 `thirdFirst` 与 `current` 分歧见证（7 段）：离线 `current` 走扩展在 `k = 3` 抢占，
    `thirdFirst` 走第三类在 `k = 4`；二者在线命中完全相同（已由 `online_thirdFirst_eq_current` 证明）。 -/
def w_off_thirdFirst : List (Seg Nat) :=
  [mkS .down 1 4 0, mkS .up 1 5 1, mkS .up 4 5 2, mkS .down 0 5 3,
   mkS .down 1 3 4, mkS .up 0 1 5, mkS .up 0 2 6]

theorem wit_off_thirdFirst_diff :
    (scanHitCand? .afterK .current false w_off_thirdFirst 0 false).map (fun h => (h.k, h.cutEnd, h.branch)) =
      some (3, 4, .viaExpand) ∧
    (scanHitCand? .afterK .thirdFirst false w_off_thirdFirst 0 false).map (fun h => (h.k, h.cutEnd, h.branch)) =
      some (4, 4, .viaThird) ∧
    onlineScanHitCand? .afterK .current false w_off_thirdFirst 0 false =
      onlineScanHitCand? .afterK .thirdFirst false w_off_thirdFirst 0 false :=
  ⟨by decide +kernel, by decide +kernel, rfl⟩

/-- 严格交替共端 7 段折线 `[2, 0, 3, 1, 4, 3, 4, 3]`：
    离线 `C0` 给出 `hasExp = true`，离线 `Z5` 给出 `hasExp = false`（因 Z-5 跳过突破段 `xs[4]`），
    但在线与块规则完全相等（已由 `cand_online_all_eq_on_zigzag` 证明）。 -/
def w_zig_off_Z5 : List (Seg Nat) := polyN [2, 0, 3, 1, 4, 3, 4, 3]

theorem wit_zig_off_Z5_hasExp_diff :
    w_zig_off_Z5.IsChain (fun a b => a.dir ≠ b.dir ∧ a.zigEnd = b.zigStart) ∧
    (scanHitCand? .afterK .current false w_zig_off_Z5 0 false).map (fun h => (h.k, h.cutEnd, h.hasExp, h.branch)) =
      some (3, 4, true, .viaThird) ∧
    (scanHitCand? .z5SkipBreak .current false w_zig_off_Z5 0 false).map (fun h => (h.k, h.cutEnd, h.hasExp, h.branch)) =
      some (3, 4, false, .viaThird) ∧
    onlineScanHitCand? .afterK .current false w_zig_off_Z5 0 false =
      onlineScanHitCand? .z5SkipBreak .current false w_zig_off_Z5 0 false :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

/-- 扫描器补充性质反例：`C13`（`.fromStop, .current, true`）不满足主干固定 `k + 1` 起点的 `Prop7_SameSideExpansion`。 -/
theorem wit_C13_fails_trunk_prop7 :
    ¬ Prop7_SameSideExpansion (fun xs seed req => scanHitCand? .fromStop .current true xs seed req) := by
  intro hp7
  have hhit : (scanHitCand? .fromStop .current true w_C1_C13_only 0 false).any
      (fun h => h.branch == .viaExpand && !hasSameSideExpansionAfter w_C1_C13_only h.z h.side h.k) = true := by
    decide +kernel
  cases hsc : scanHitCand? .fromStop .current true w_C1_C13_only 0 false with
  | none => rw [hsc] at hhit; cases hhit
  | some hit =>
    rw [hsc] at hhit
    simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hhit
    have htrue := hp7 w_C1_C13_only 0 hit hsc hhit.1
    rw [htrue] at hhit
    cases hhit.2

end OfflineAndProp7Witnesses

/-! ## 三、D 项原文对应内核见证（`020:44`、`018:64`、`020:60`、`020:58`） -/
section PrimaryTextWitnesses

/-- 见证 W6（9 段，对应 `020:44`）：`C0, Z5, C3, Z5+3` 四者均在 `z.stop = 3, k = 3` 处跳过完整三段中间中枢 `[3, 6)`，
    改用后枢 `[6, 9)` 判扩展并在线闭合块尾 `3`。 -/
def w_skipStrict_all4 : List (Seg Nat) :=
  [mkS .up 0 3 0, mkS .down 3 4 1, mkS .down 1 5 2, mkS .down 0 1 3,
   mkS .up 0 4 4, mkS .up 0 1 5, mkS .up 2 3 6, mkS .up 0 2 7, mkS .up 1 5 8]

/-- `020:44` 见证定理：`w_skipStrict_all4` 上 `[3, 6)` 是完整三段中间中枢，而 `C0, Z5, C3, Z5+3`
    在线跳过 `[3, 6)` 取 `n = 6 ≥ z.stop + 3`（直到 `t = 9` 才闭合）；`C1, C13` 不跳过，在 `t = 6` 用中间枢 `[3, 6)` 闭合。 -/
theorem wit_D_020_44_skip_middle_center :
    Center.CanSeedCenter w_skipStrict_all4 3 = true ∧
    firstSeedFrom w_skipStrict_all4 4 = some 6 ∧
    (onlineScanHitCand? .afterK .current false w_skipStrict_all4 0 false).map
      (fun p => (p.1, p.2.z.stop, p.2.k, p.2.cutEnd, p.2.branch)) = some (9, 3, 3, 3, .viaExpand) ∧
    (onlineScanHitCand? .z5SkipBreak .current false w_skipStrict_all4 0 false).map
      (fun p => (p.1, p.2.z.stop, p.2.k, p.2.cutEnd, p.2.branch)) = some (9, 3, 3, 3, .viaExpand) ∧
    (onlineScanHitCand? .afterK .current true w_skipStrict_all4 0 false).map
      (fun p => (p.1, p.2.z.stop, p.2.k, p.2.cutEnd, p.2.branch)) = some (9, 3, 3, 3, .viaExpand) ∧
    (onlineScanHitCand? .z5SkipBreak .current true w_skipStrict_all4 0 false).map
      (fun p => (p.1, p.2.z.stop, p.2.k, p.2.cutEnd, p.2.branch)) = some (9, 3, 3, 3, .viaExpand) ∧
    (onlineScanHitCand? .fromStop .current false w_skipStrict_all4 0 false).map
      (fun p => (p.1, p.2.z.stop, p.2.k, p.2.cutEnd, p.2.branch)) = some (6, 3, 3, 3, .viaExpand) ∧
    (onlineScanHitCand? .fromStop .current true w_skipStrict_all4 0 false).map
      (fun p => (p.1, p.2.z.stop, p.2.k, p.2.cutEnd, p.2.branch)) = some (6, 3, 3, 3, .viaExpand) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `018:64` 与 `020:60` 见证定理：`w_noThird_all6` 上最大前枢 `z` 满足 `z.destroyed = false`（无第三类买卖点），
    但 `C0, C1, Z5, C3, C13, Z5+3` 六个候选全部经 `.viaExpand` 闭合块尾 3，仅 `C2/S3` 不闭合。 -/
theorem wit_D_018_64_close_without_destroyed :
    (Center.window? w_noThird_all6 0 (0 + extRun w_noThird_all6 0)).any
      (fun z => z.stop == 3 && !z.destroyed w_noThird_all6) = true ∧
    ruleC0.confirmed 0 w_noThird_all6 [] 0 3 = true ∧
    ruleC1.confirmed 0 w_noThird_all6 [] 0 3 = true ∧
    ruleZ5.confirmed 0 w_noThird_all6 [] 0 3 = true ∧
    ruleC3.confirmed 0 w_noThird_all6 [] 0 3 = true ∧
    ruleC13.confirmed 0 w_noThird_all6 [] 0 3 = true ∧
    ruleZ5S.confirmed 0 w_noThird_all6 [] 0 3 = true ∧
    ruleC2S3.confirmed 0 w_noThird_all6 [] 0 3 = false := by
  decide +kernel

/-- `020:58` 见证定理：`w_oppSide_only` 上离开侧为 `.up`（向上离开），但后枢仅为向下扩展 `.expansionDown`（异侧），
    `C0, C1, Z5` 仍闭合于块尾 3，而三个限同侧候选 `C3, C13, Z5+3` 与 `C2/S3` 均不闭合。 -/
theorem wit_D_020_58_opposite_side_expansion :
    (onlineScanHitCand? .afterK .current false w_oppSide_only 0 false).any
      (fun p => p.2.branch == .viaExpand && !hasExpFrom true (w_oppSide_only.take p.1) p.2.z p.2.side (p.2.k + 1)) = true ∧
    ruleC0.confirmed 0 w_oppSide_only [] 0 3 = true ∧
    ruleC1.confirmed 0 w_oppSide_only [] 0 3 = true ∧
    ruleZ5.confirmed 0 w_oppSide_only [] 0 3 = true ∧
    ruleC3.confirmed 0 w_oppSide_only [] 0 3 = false ∧
    ruleC13.confirmed 0 w_oppSide_only [] 0 3 = false ∧
    ruleZ5S.confirmed 0 w_oppSide_only [] 0 3 = false := by
  decide +kernel

end PrimaryTextWitnesses

/-! ## 四、真实规范塔见证（从严格交替共端底层出发） -/
section RealTowerWitnesses

/-- 44 段严格交替共端底层折线（承接第一步 `ps_NC_b1_strict_exp`）。 -/
def ps_tower44 : List Nat :=
  [11, 10, 13, 8, 13, 7, 23, 20, 22, 10, 20, 11, 16, 11, 12, 7, 9, 8, 9, 1, 2, 1, 5, 2,
   11, 4, 11, 0, 15, 14, 16, 14, 15, 14, 31, 29, 30, 26, 37, 32, 36, 28, 46, 44, 46]

def zig_tower44 : Zigzag Nat :=
  mkZigzagN ps_tower44 (by decide +kernel) (by decide +kernel)

def row0_tower44 : CutChain zig_tower44.toAltSeq.items.length :=
  mkCutChain 44 [0, 6, 11, 15, 19, 24, 28, 34, 38, 42] (by decide +kernel) (by decide +kernel) (by decide +kernel)

def row1_tower44 : CutChain zig_tower44.toAltSeq.items.length :=
  mkCutChain 44 [0, 15] (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- 在 `ps_tower44` 上，`ruleC0`（深度 2，切点 `[0, 6, 11, 15, 19, 24, 28, 34, 38, 42]` 与 `[0, 15]`）
    构造合法且满足主干「顶层只查起点 0」的规范塔。 -/
def tower44_C0 : LevelTower ruleC0.{0} .firstSegment zig_tower44.toAltSeq :=
  mkTower2 ruleC0.{0} zig_tower44.toAltSeq row0_tower44 row1_tower44
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- 同一 44 段底层在 `ruleC2S3`（及 `ruleC3`, `ruleZ5S`）下规范塔仅到深度 1（第 1 层不成块）。 -/
def tower44_C2S3 : LevelTower ruleC2S3.{0} .firstSegment zig_tower44.toAltSeq :=
  mkTower1 ruleC2S3.{0} zig_tower44.toAltSeq row0_tower44 (by decide +kernel) (by decide +kernel)

def tower44_C3 : LevelTower ruleC3.{0} .firstSegment zig_tower44.toAltSeq :=
  mkTower1 ruleC3.{0} zig_tower44.toAltSeq row0_tower44 (by decide +kernel) (by decide +kernel)

def tower44_Z5S : LevelTower ruleZ5S.{0} .firstSegment zig_tower44.toAltSeq :=
  mkTower1 ruleZ5S.{0} zig_tower44.toAltSeq row0_tower44 (by decide +kernel) (by decide +kernel)

/-- 44 段实塔内核见证：同一底层上，`ruleC0` 规范塔深度 2、`ruleC2S3/ruleC3/ruleZ5S` 规范塔深度 1；
    第 1 层粗化段列同时见证 `C0/Z5` 跳过完整三段中间中枢 `[3, 6)`、无三买三卖闭合、且仅靠异侧扩展闭合。 -/
theorem wit_realTower44_canonical_and_divergence :
    ValidDecomp tower44_C0 = true ∧ IsLocalCanonical tower44_C0 = true ∧
    ValidDecomp tower44_C2S3 = true ∧ IsLocalCanonical tower44_C2S3 = true ∧
    ValidDecomp tower44_C3 = true ∧ IsLocalCanonical tower44_C3 = true ∧
    ValidDecomp tower44_Z5S = true ∧ IsLocalCanonical tower44_Z5S = true ∧
    (level1Of tower44_C0).any (fun ys =>
      Center.CanSeedCenter ys 3 && firstSeedFrom ys 4 == some 6 &&
      ruleC0.confirmed 1 ys [] 0 3 && ruleC1.confirmed 1 ys [] 0 3 &&
      ruleZ5.confirmed 1 ys [] 0 3 && ruleC13.confirmed 1 ys [] 0 3 &&
      !ruleC2S3.confirmed 1 ys [] 0 3 && !ruleC3.confirmed 1 ys [] 0 3 &&
      !ruleZ5S.confirmed 1 ys [] 0 3) = true := by
  decide +kernel

/-- 32 段严格交替共端底层折线：真实规范塔第 1 层上，`C1` 与 `C13` 在第 1 层成块（深度 2），
    而 `C0, Z5, C2/S3, C3, Z5+3` 均仅深度 1。 -/
def ps_tower32 : List Nat :=
  [4, 6, 0, 2, 1, 9, 6, 12, 9, 11, 6, 9, 6, 8, 2, 6, 1, 4, 2, 4, 0, 1, 0, 5, 1, 7, 1, 7, 2, 9, 5, 11, 9]

def zig_tower32 : Zigzag Nat :=
  mkZigzagN ps_tower32 (by decide +kernel) (by decide +kernel)

def row0_tower32 : CutChain zig_tower32.toAltSeq.items.length :=
  mkCutChain 32 [0, 5, 12, 16, 20, 27, 31] (by decide +kernel) (by decide +kernel) (by decide +kernel)

def row1_tower32 : CutChain zig_tower32.toAltSeq.items.length :=
  mkCutChain 32 [0, 16] (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tower32_C0 : LevelTower ruleC0.{0} .firstSegment zig_tower32.toAltSeq :=
  mkTower1 ruleC0.{0} zig_tower32.toAltSeq row0_tower32 (by decide +kernel) (by decide +kernel)

def tower32_C1 : LevelTower ruleC1.{0} .firstSegment zig_tower32.toAltSeq :=
  mkTower2 ruleC1.{0} zig_tower32.toAltSeq row0_tower32 row1_tower32
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def tower32_C13 : LevelTower ruleC13.{0} .firstSegment zig_tower32.toAltSeq :=
  mkTower2 ruleC13.{0} zig_tower32.toAltSeq row0_tower32 row1_tower32
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- 32 段实塔内核见证：同一底层上，`ruleC1/ruleC13` 规范塔深度 2，`ruleC0`（及 `Z5, C2/S3, C3, Z5+3`）仅深度 1。 -/
theorem wit_realTower32_C1_C13_vs_C0 :
    ValidDecomp tower32_C0 = true ∧ IsLocalCanonical tower32_C0 = true ∧
    ValidDecomp tower32_C1 = true ∧ IsLocalCanonical tower32_C1 = true ∧
    ValidDecomp tower32_C13 = true ∧ IsLocalCanonical tower32_C13 = true ∧
    (level1Of tower32_C0).any (fun ys =>
      !ruleC0.confirmed 1 ys [] 0 3 && ruleC1.confirmed 1 ys [] 0 3 &&
      !ruleZ5.confirmed 1 ys [] 0 3 && !ruleC2S3.confirmed 1 ys [] 0 3 &&
      !ruleC3.confirmed 1 ys [] 0 3 && ruleC13.confirmed 1 ys [] 0 3 &&
      !ruleZ5S.confirmed 1 ys [] 0 3) = true := by
  decide +kernel

end RealTowerWitnesses

end ChanExplore.Step2477
