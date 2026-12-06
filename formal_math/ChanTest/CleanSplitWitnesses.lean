module

public import Chan.Proofs.CleanSplitUpper

/-!
# 洁净九段三分规则的内核见证与规则接口反例（#2515）

本模块以内核可判定求值与完整对象构造，在主干 `Chan.Defs.Level.cleanSplitRule` 与现行默认档
`Chan.Defs.Level.carryNineRule Chan.Defs.Level.CarryNineParams.default` 上核验六组具体见证：
1. `ChanTest.CleanSplitWitnesses.witness_shortest_l0_diff9`：9 段共端交替底层分歧见证
   （现行 `[[0, 9]]`，洁净 `[[0, 3, 6, 9]]`），与
   `Chan.Proofs.CleanSplit.cleanSplit_eq_carry_of_len_le_8` 共同说明在共端交替底层上两规则第 0 层
   分歧的最短段数为 9；
2. `ChanTest.CleanSplitWitnesses.witness_shortest_l1_diff13`：13 段共端交替底层分歧见证
   （现行深度 1 无第 1 层，洁净深度 2 且第 1 层为 `[0, 9]`），与
   `Chan.Proofs.CleanSplit.zigzag_len_le_12_no_l1_cuts` 共同说明在共端交替底层上两规则第 1 层
   分歧的最短段数为 13；
3. `ChanTest.CleanSplitWitnesses.witness_nonclean_last_fail9`：9 段共端交替底层上末组不成核的
   九段升级见证，两条规则的规范塔均记成一块 `[[0, 9]]`；
4. `ChanTest.CleanSplitWitnesses.witness_upper_window9_not_nineAt`：9 段非共端一般段列上九段同核
   且三组各自成核但三凸包不交（`nineAt = false`、`cleanNineAt = false`）的反例，说明
   `Chan.Proofs.CleanSplit.zigzag_window9_imp_nineAt` 依赖共端前提，不推广至非共端上层；
5. `ChanTest.CleanSplitWitnesses.witness_interface_gate7` 与
   `ChanTest.CleanSplitWitnesses.witness_interface_nonfresh`：规则接口层面的 7 段未脱核反例及
   两条非 `.fresh` 历史反例，说明 `Chan.Proofs.CleanSplit.cleanSplit_eq_carry_of_not_cleanNine` 的
   `evalCleanSplitState = .fresh` 前件不可省略，两规则在任意历史 `past` 上不无条件相等；
6. `ChanTest.CleanSplitWitnesses.witness_over_nine_restart`：12 段、15 段、18 段连续 0 与 1 震荡
   见证，核验满 9 段三分后回到 `.fresh` 重新起算（12 段与 15 段不续切，18 段再次三分）。
-/

@[expose] public section

namespace ChanTest.CleanSplitWitnesses

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path
open Chan.Proofs.CanonicalTower Chan.Proofs.InterfaceLaws Chan.Proofs.CleanSplit

section TestHelpers

/-- 测试用一般段列构造器：由 `(isUp, lo, hi)` 列表经 `Chan.Defs.Alt.Seg.ofBounds` 构造段列，
按方向代填首尾端价，用于构造非共端一般段列反例。 -/
def segsOfSpecs (specs : List (Bool × Nat × Nat)) : List (Seg Nat) :=
  specs.zipIdx.map fun ((isUp, lo, hi), i) =>
    let r : Bar Nat := ⟨min lo hi, max lo hi, (min_le_left _ _).trans (le_max_left _ _)⟩
    if isUp then
      Seg.ofBounds .up r ⟨i, i + 1, by omega⟩ r.lo r.hi ⟨le_rfl, r.ordered⟩ ⟨r.ordered, le_rfl⟩
    else
      Seg.ofBounds .down r ⟨i, i + 1, by omega⟩ r.hi r.lo ⟨r.ordered, le_rfl⟩ ⟨le_rfl, r.ordered⟩

/-- 测试用折线构造器：复用主干 `Chan.Proofs.CanonicalTower.prices`（经 `Seg.ofBounds` 构造段列），
附带内核核验的交替性与共端性证书，构造真正的 `Chan.Defs.Alt.Zigzag Nat`。 -/
def mkZigzag (ps : List Nat)
    (halt : decide ((prices ps).IsChain (fun a b => a.dir ≠ b.dir)) = true)
    (hjoin : ((prices ps).zip (prices ps).tail).all
      (fun p => decide (p.1.zigEnd = p.2.zigStart)) = true) : Zigzag Nat :=
  ⟨⟨prices ps, of_decide_eq_true halt⟩, fun p hp =>
    of_decide_eq_true (List.all_eq_true.mp hjoin p hp)⟩

/-- 测试用几何塔构造器：将内核核验通过的切点表包装为 `Chan.Defs.Level.LevelTower`，
供 `mkLocalCanonicalOfCuts` 与 `unique_cuts_of_localCanonical_witness` 构造真实规范塔见证。 -/
def mkTowerOfCuts (r : BlockRule.{0}) (dir : CoarseDirPolicy) (base : AltSeq Nat)
    (rows : List (List Nat))
    (hrows : rows.all (fun row => decide (2 ≤ row.length) &&
      decide (row.IsChain (· < ·)) &&
      row.all (fun x => decide (x ≤ base.items.length)) &&
      decide (row.head? = some 0)) = true)
    (hnest : (rows.zip rows.tail).all (fun p => p.2.all (fun j => p.1.contains j)) = true)
    (hreal : (realize dir (Stage.bottom base) rows).isSome = true) :
    LevelTower r dir base := by
  have hmem_row : ∀ row ∈ rows,
      2 ≤ row.length ∧ row.IsChain (· < ·) ∧ (∀ x ∈ row, x ≤ base.items.length) ∧ row.head? = some 0 := by
    intro row hmem
    have h := List.all_eq_true.mp hrows row hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  let chains : List (CutChain base.items.length) :=
    rows.attach.map fun ⟨row, hmem⟩ =>
      let h := hmem_row row hmem
      ⟨row, List.ne_nil_of_length_pos (by omega), h.2.1, h.2.2.1⟩
  have hmarks : chains.map CutChain.marks = rows := by
    simp [chains]
  have hnested : ∀ p ∈ chains.zip chains.tail, ∀ j ∈ p.2.marks, j ∈ p.1.marks := by
    intro p hp j hj
    have hmap : (chains.zip chains.tail).map (fun q => (q.1.marks, q.2.marks)) =
        rows.zip rows.tail := by
      have hz : ∀ (l : List (CutChain base.items.length)),
          (l.zip l.tail).map (fun q => (q.1.marks, q.2.marks)) =
            (l.map CutChain.marks).zip (l.map CutChain.marks).tail := by
        intro l
        cases l with
        | nil => rfl
        | cons a tl =>
          simp only [List.tail_cons, List.map_cons]
          induction tl generalizing a with
          | nil => rfl
          | cons b rest ih =>
            simp only [List.zip_cons_cons, List.map_cons, ih b]
      rw [hz chains, hmarks]
    have hmem_pair : (p.1.marks, p.2.marks) ∈ rows.zip rows.tail := by
      rw [← hmap]
      exact List.mem_map.mpr ⟨p, hp, rfl⟩
    have hsub := List.all_eq_true.mp hnest (p.1.marks, p.2.marks) hmem_pair
    have hct := List.all_eq_true.mp hsub j hj
    exact List.contains_iff_mem.mp hct
  have hanch : ∀ c ∈ chains, c.anchoredZero := by
    intro c hc
    obtain ⟨⟨row, hmem⟩, _, rfl⟩ := List.mem_map.mp hc
    exact (hmem_row row hmem).2.2.2
  exact ⟨⟨chains, hnested⟩, hanch, by simpa only [hmarks] using hreal⟩

/-- 测试用规范塔构造器：为 `mkTowerOfCuts` 附带 `ValidDecomp` 与 `IsLocalCanonical` 的内核证明，
构造真正的 `Chan.Defs.Level.LocalCanonicalDecomp`。 -/
def mkLocalCanonicalOfCuts (r : BlockRule.{0}) (dir : CoarseDirPolicy) (base : AltSeq Nat)
    (rows : List (List Nat))
    (hrows : rows.all (fun row => decide (2 ≤ row.length) &&
      decide (row.IsChain (· < ·)) &&
      row.all (fun x => decide (x ≤ base.items.length)) &&
      decide (row.head? = some 0)) = true)
    (hnest : (rows.zip rows.tail).all (fun p => p.2.all (fun j => p.1.contains j)) = true)
    (hreal : (realize dir (Stage.bottom base) rows).isSome = true)
    (hval : ValidDecomp (mkTowerOfCuts r dir base rows hrows hnest hreal) = true)
    (hcan : IsLocalCanonical (mkTowerOfCuts r dir base rows hrows hnest hreal) = true) :
    LocalCanonicalDecomp r dir base :=
  ⟨mkTowerOfCuts r dir base rows hrows hnest hreal, hval, hcan⟩

/-- 由 `mkLocalCanonicalOfCuts` 构造的规范塔其原始切点表恰为传入的 `rows`。 -/
theorem mkLocalCanonicalOfCuts_cuts (r : BlockRule.{0}) (dir : CoarseDirPolicy) (base : AltSeq Nat)
    (rows : List (List Nat)) (hrows hnest hreal hval hcan) :
    (mkLocalCanonicalOfCuts r dir base rows hrows hnest hreal hval hcan).val.cuts = rows := by
  simp [mkLocalCanonicalOfCuts, mkTowerOfCuts, LevelTower.cuts]

/-- 复用主干 `Chan.Proofs.CanonicalTower.sameCuts_of_localCanonicalDecomp`：由单次内核构造的规范塔，
直接导出存在性以及该底层与规则下任意 `LocalCanonicalDecomp` 具有相同切点表 `rows`。 -/
theorem exists_and_unique_cuts_of_witness (r : BlockRule.{0}) (dir : CoarseDirPolicy) (base : AltSeq Nat)
    (rows : List (List Nat))
    (hrows : rows.all (fun row => decide (2 ≤ row.length) &&
      decide (row.IsChain (· < ·)) &&
      row.all (fun x => decide (x ≤ base.items.length)) &&
      decide (row.head? = some 0)) = true)
    (hnest : (rows.zip rows.tail).all (fun p => p.2.all (fun j => p.1.contains j)) = true)
    (hreal : (realize dir (Stage.bottom base) rows).isSome = true)
    (hval : ValidDecomp (mkTowerOfCuts r dir base rows hrows hnest hreal) = true)
    (hcan : IsLocalCanonical (mkTowerOfCuts r dir base rows hrows hnest hreal) = true) :
    (∃ t : LocalCanonicalDecomp r dir base, t.val.cuts = rows) ∧
    (∀ t : LocalCanonicalDecomp r dir base, t.val.cuts = rows) := by
  let w := mkLocalCanonicalOfCuts r dir base rows hrows hnest hreal hval hcan
  have hw : w.val.cuts = rows := mkLocalCanonicalOfCuts_cuts r dir base rows hrows hnest hreal hval hcan
  exact ⟨⟨w, hw⟩, fun t => (sameCuts_of_localCanonicalDecomp t w).trans hw⟩

end TestHelpers

/-! ## 1. 第 0 层最短分歧 9 段见证 -/

section WitnessL0Diff9

/-- 9 段 0 与 1 严格交替折线顶点序列。 -/
def wShortestL0Diff9Prices : List Nat := [0, 1, 0, 1, 0, 1, 0, 1, 0, 1]

/-- 9 段 0 与 1 严格交替共端底层 `Zigzag Nat`。 -/
def wShortestL0Diff9 : Zigzag Nat := mkZigzag wShortestL0Diff9Prices rfl rfl

/-- 第 0 层最短分歧 9 段见证：在 9 段严格交替共端底层 `wShortestL0Diff9` 上，
`cleanNineAt` 在起点 0 为真，`cleanSplitRule` 在 `(0, 3)` 处给出 `rank = some 2` 与
`confirmed = true`，现行默认档的规范塔存在且任意规范塔切点表均为 `[[0, 9]]`，
`cleanSplitRule` 的规范塔存在且任意规范塔切点表均为 `[[0, 3, 6, 9]]`。
结合 `Chan.Proofs.CleanSplit.cleanSplit_eq_carry_of_len_le_8`，在共端交替的底层上，
两规则在第 0 层发生分歧的最短段数为 9。 -/
theorem witness_shortest_l0_diff9 :
    wShortestL0Diff9.val.items.length = 9 ∧
    cleanNineAt wShortestL0Diff9.val.items 0 = true ∧
    cleanSplitRule.rank 0 wShortestL0Diff9.val.items [] 0 3 = some 2 ∧
    cleanSplitRule.confirmed 0 wShortestL0Diff9.val.items [] 0 3 = true ∧
    (∃ tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment wShortestL0Diff9.val,
      tCarry.val.cuts = [[0, 9]]) ∧
    (∀ tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment wShortestL0Diff9.val,
      tCarry.val.cuts = [[0, 9]]) ∧
    (∃ tClean : LocalCanonicalDecomp cleanSplitRule .firstSegment wShortestL0Diff9.val,
      tClean.val.cuts = [[0, 3, 6, 9]]) ∧
    (∀ tClean : LocalCanonicalDecomp cleanSplitRule .firstSegment wShortestL0Diff9.val,
      tClean.val.cuts = [[0, 3, 6, 9]]) := by
  have hCarry := exists_and_unique_cuts_of_witness (carryNineRule CarryNineParams.default)
    .firstSegment wShortestL0Diff9.val [[0, 9]] rfl rfl rfl rfl rfl
  have hClean := exists_and_unique_cuts_of_witness cleanSplitRule
    .firstSegment wShortestL0Diff9.val [[0, 3, 6, 9]] rfl rfl rfl rfl rfl
  exact ⟨rfl, rfl, rfl, rfl, hCarry.1, hCarry.2, hClean.1, hClean.2⟩

end WitnessL0Diff9

/-! ## 2. 第 1 层最短分歧 13 段见证 -/

section WitnessL1Diff13

/-- 13 段严格交替折线顶点序列（价域 0 至 5）。 -/
def wShortestL1Diff13Prices : List Nat := [0, 1, 0, 1, 0, 1, 0, 1, 0, 5, 4, 5, 2, 3]

/-- 13 段严格交替共端底层 `Zigzag Nat`。 -/
def wShortestL1Diff13 : Zigzag Nat := mkZigzag wShortestL1Diff13Prices rfl rfl

/-- 第 1 层最短分歧 13 段见证：在 13 段共端交替底层 `wShortestL1Diff13` 上，
现行默认档规范塔存在且任意规范塔切点表均为 `[[0, 9, 12]]`（无第 1 层切点行，`cuts[1]? = none`），
`cleanSplitRule` 规范塔存在且任意规范塔切点表均为 `[[0, 3, 6, 9, 12], [0, 9]]`
（第 1 层非空，`cuts[1]? = some [0, 9]`）。
结合 `Chan.Proofs.CleanSplit.zigzag_len_le_12_no_l1_cuts`，在共端交替的底层上，
两规则在第 1 层发生分歧的最短段数为 13。 -/
theorem witness_shortest_l1_diff13 :
    wShortestL1Diff13.val.items.length = 13 ∧
    (∃ tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment wShortestL1Diff13.val,
      tCarry.val.cuts = [[0, 9, 12]] ∧ tCarry.val.cuts[1]? = none) ∧
    (∀ tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment wShortestL1Diff13.val,
      tCarry.val.cuts = [[0, 9, 12]] ∧ tCarry.val.cuts[1]? = none) ∧
    (∃ tClean : LocalCanonicalDecomp cleanSplitRule .firstSegment wShortestL1Diff13.val,
      tClean.val.cuts = [[0, 3, 6, 9, 12], [0, 9]] ∧ tClean.val.cuts[1]? = some [0, 9]) ∧
    (∀ tClean : LocalCanonicalDecomp cleanSplitRule .firstSegment wShortestL1Diff13.val,
      tClean.val.cuts = [[0, 3, 6, 9, 12], [0, 9]] ∧ tClean.val.cuts[1]? = some [0, 9]) := by
  have hCarry := exists_and_unique_cuts_of_witness (carryNineRule CarryNineParams.default)
    .firstSegment wShortestL1Diff13.val [[0, 9, 12]] rfl rfl rfl rfl rfl
  have hClean := exists_and_unique_cuts_of_witness cleanSplitRule
    .firstSegment wShortestL1Diff13.val [[0, 3, 6, 9, 12], [0, 9]] rfl rfl rfl rfl rfl
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hCarry.1; exact ⟨t, ht, by simp [ht]⟩
  · intro t; have ht := hCarry.2 t; exact ⟨ht, by simp [ht]⟩
  · obtain ⟨t, ht⟩ := hClean.1; exact ⟨t, ht, by simp [ht]⟩
  · intro t; have ht := hClean.2 t; exact ⟨ht, by simp [ht]⟩

end WitnessL1Diff13

/-! ## 3. 末组不成核的 9 段见证 -/

section WitnessNonCleanLastFail9

/-- 9 段严格交替折线顶点序列：首组与中组成核、末组 `[6, 9)` 不成核。 -/
def wNonCleanLastFail9Prices : List Nat := [0, 2, 0, 2, 0, 3, 2, 3, 0, 1]

/-- 末组不成核的 9 段共端交替底层 `Zigzag Nat`。 -/
def wNonCleanLastFail9 : Zigzag Nat := mkZigzag wNonCleanLastFail9Prices rfl rfl

/-- 末组不成核的 9 段见证：在 `wNonCleanLastFail9` 上 `nineAt` 与前两组 `CanSeedCenter` 均为 `true`，
末组 `CanSeedCenter ... 6 = false` 导致 `cleanNineAt ... 0 = false`，
因此两条规则的规范塔均存在且任意规范塔切点表均为一块 `[[0, 9]]`。 -/
theorem witness_nonclean_last_fail9 :
    wNonCleanLastFail9.val.items.length = 9 ∧
    nineAt wNonCleanLastFail9.val.items 0 = true ∧
    Center.CanSeedCenter wNonCleanLastFail9.val.items 0 = true ∧
    Center.CanSeedCenter wNonCleanLastFail9.val.items 3 = true ∧
    Center.CanSeedCenter wNonCleanLastFail9.val.items 6 = false ∧
    cleanNineAt wNonCleanLastFail9.val.items 0 = false ∧
    (∃ tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment wNonCleanLastFail9.val,
      tCarry.val.cuts = [[0, 9]]) ∧
    (∀ tCarry : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment wNonCleanLastFail9.val,
      tCarry.val.cuts = [[0, 9]]) ∧
    (∃ tClean : LocalCanonicalDecomp cleanSplitRule .firstSegment wNonCleanLastFail9.val,
      tClean.val.cuts = [[0, 9]]) ∧
    (∀ tClean : LocalCanonicalDecomp cleanSplitRule .firstSegment wNonCleanLastFail9.val,
      tClean.val.cuts = [[0, 9]]) := by
  have hCarry := exists_and_unique_cuts_of_witness (carryNineRule CarryNineParams.default)
    .firstSegment wNonCleanLastFail9.val [[0, 9]] rfl rfl rfl rfl rfl
  have hClean := exists_and_unique_cuts_of_witness cleanSplitRule
    .firstSegment wNonCleanLastFail9.val [[0, 9]] rfl rfl rfl rfl rfl
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hCarry.1, hCarry.2, hClean.1, hClean.2⟩

end WitnessNonCleanLastFail9

/-! ## 4. 非共端上层三组都成核但三凸包不交的 9 段反例 -/

section WitnessUpperWindow9NotNineAt

/-- 非共端 9 段一般段列：首组三次 `[0, 10]`、中组三次 `[0, 1]`、末组三次 `[9, 10]`。 -/
def wUpperWindow9NotNineAt : List (Seg Nat) :=
  segsOfSpecs [
    (true, 0, 10), (false, 0, 10), (true, 0, 10),
    (false, 0, 1), (true, 0, 1), (false, 0, 1),
    (true, 9, 10), (false, 9, 10), (true, 9, 10)
  ]

/-- 非共端上层反例：在 `wUpperWindow9NotNineAt` 上九段同核窗口成立且位置 0、3、6 的三组各自成核，
但三组凸包无公共交（`nineAt = false`、`cleanNineAt = false`），`cleanSplitRule` 在 `(0, 9)` 处
给 `rank = some 0` 与 `confirmed = true`，且两规则在第 1 层的局部规范切点行均为 `[0, 9]`
（由主干 `Chan.Defs.Level.DeterministicBlocks` 与 `Chan.Proofs.CanonicalTower.unique_local_row` 确定）。
本见证说明 `Chan.Proofs.CleanSplit.zigzag_window9_imp_nineAt` 依赖 `Zigzag` 共端前提，
不推广至一般的非共端段列；此处检查一般段列上的局部判定，不断言它由某条底层升层而来。 -/
theorem witness_upper_window9_not_nineAt :
    wUpperWindow9NotNineAt.length = 9 ∧
    (Center.window? wUpperWindow9NotNineAt 0 9).isSome = true ∧
    Center.CanSeedCenter wUpperWindow9NotNineAt 0 = true ∧
    Center.CanSeedCenter wUpperWindow9NotNineAt 3 = true ∧
    Center.CanSeedCenter wUpperWindow9NotNineAt 6 = true ∧
    nineAt wUpperWindow9NotNineAt 0 = false ∧
    cleanNineAt wUpperWindow9NotNineAt 0 = false ∧
    cleanSplitRule.rank 1 wUpperWindow9NotNineAt [] 0 9 = some 0 ∧
    cleanSplitRule.confirmed 1 wUpperWindow9NotNineAt [] 0 9 = true ∧
    DeterministicBlocks (carryNineRule CarryNineParams.default) 1 wUpperWindow9NotNineAt [0, 9] = true ∧
    DeterministicBlocks cleanSplitRule 1 wUpperWindow9NotNineAt [0, 9] = true ∧
    (∀ lc, DeterministicBlocks (carryNineRule CarryNineParams.default) 1 wUpperWindow9NotNineAt lc = true →
      lc = [0, 9]) ∧
    (∀ lc, DeterministicBlocks cleanSplitRule 1 wUpperWindow9NotNineAt lc = true →
      lc = [0, 9]) := by
  have hDetCarry : DeterministicBlocks (carryNineRule CarryNineParams.default) 1 wUpperWindow9NotNineAt [0, 9] = true := rfl
  have hDetClean : DeterministicBlocks cleanSplitRule 1 wUpperWindow9NotNineAt [0, 9] = true := rfl
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hDetCarry, hDetClean, ?_, ?_⟩
  · intro lc hlc; exact unique_local_row _ 1 wUpperWindow9NotNineAt hlc hDetCarry
  · intro lc hlc; exact unique_local_row _ 1 wUpperWindow9NotNineAt hlc hDetClean

end WitnessUpperWindow9NotNineAt

/-! ## 5. 规则接口层面的 7 段反例与非 `.fresh` 历史反例 -/

section WitnessInterfaceCounterexamples

/-- 非共端 7 段一般段列：前六段为三次 `[0, 10]` 接三次 `[0, 1]`，第七段为 `[9, 10]`。
首核 0 的连续延伸长 `extRun` 等于全长 7，未在当前段列脱核。 -/
def wInterfaceGate7 : List (Seg Nat) :=
  segsOfSpecs [
    (true, 0, 10), (false, 0, 10), (true, 0, 10),
    (false, 0, 1), (true, 0, 1), (false, 0, 1),
    (true, 9, 10)
  ]

/-- 规则接口层面的 7 段未脱核反例：在 `wInterfaceGate7` 上取非规范历史 `past = [0]`、起点 `i = 3`、
候选尾 `j = 6`，首核 0 的 `extRun` 等于 7（未脱核），`stepCleanSplitState` 的未脱核禁步进门将状态
置为 `.invalid`，虽满足 `isCleanNineUpgradeAt wInterfaceGate7 3 = false`，但 `cleanSplitRule.rank`
返回 `none`，而现行默认档返回 `some 0`。 -/
theorem witness_interface_gate7 :
    wInterfaceGate7.length = 7 ∧
    extRun wInterfaceGate7 0 = 7 ∧
    evalCleanSplitState wInterfaceGate7 [0] 3 = .invalid ∧
    isCleanNineUpgradeAt wInterfaceGate7 3 = false ∧
    cleanSplitRule.rank 0 wInterfaceGate7 [0] 3 6 = none ∧
    (carryNineRule CarryNineParams.default).rank 0 wInterfaceGate7 [0] 3 6 = some 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- 非 `.fresh` 历史上的两条补充接口反例：
1. 在 `wNonCleanLastFail9` 上取重复起点历史 `past = [0]`、`i = 0`、`j = 9`，状态落入 `.invalid`
   且 `isCleanNineUpgradeAt = false`，`cleanSplitRule.confirmed` 为 `false`，现行默认档为 `true`；
2. 在 `wShortestL0Diff9` 上取规范三分中块历史 `past = [0]`、`i = 3`、`j = 6`，虽满足
   `isCleanNineUpgradeAt = false`，但状态为 `.mid 6 9`，`cleanSplitRule.rank` 给 `some 2`，
   现行默认档给 `none`。
与 `witness_interface_gate7` 一起说明 `Chan.Proofs.CleanSplit.cleanSplit_eq_carry_of_not_cleanNine` 中
`evalCleanSplitState = .fresh` 的前件不可省略。 -/
theorem witness_interface_nonfresh :
    let yNonClean := wNonCleanLastFail9.val.items
    let yClean9 := wShortestL0Diff9.val.items
    evalCleanSplitState yNonClean [0] 0 = .invalid ∧
    isCleanNineUpgradeAt yNonClean 0 = false ∧
    cleanSplitRule.confirmed 0 yNonClean [0] 0 9 = false ∧
    (carryNineRule CarryNineParams.default).confirmed 0 yNonClean [0] 0 9 = true ∧
    isCleanNineUpgradeAt yClean9 3 = false ∧
    evalCleanSplitState yClean9 [0] 3 = .mid 6 9 ∧
    cleanSplitRule.rank 0 yClean9 [0] 3 6 = some 2 ∧
    (carryNineRule CarryNineParams.default).rank 0 yClean9 [0] 3 6 = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end WitnessInterfaceCounterexamples

/-! ## 6. 九段之后重启见证（12 段、15 段、18 段） -/

section WitnessOverNineRestart

/-- 12 段 0 与 1 严格交替折线顶点序列。 -/
def wOverNine12Prices : List Nat := [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]

/-- 15 段 0 与 1 严格交替折线顶点序列。 -/
def wOverNine15Prices : List Nat := [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]

/-- 18 段 0 与 1 严格交替折线顶点序列。 -/
def wOverNine18Prices : List Nat := [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0]

/-- 12 段 0 与 1 严格交替共端底层 `Zigzag Nat`。 -/
def wOverNine12 : Zigzag Nat := mkZigzag wOverNine12Prices rfl rfl

/-- 15 段 0 与 1 严格交替共端底层 `Zigzag Nat`。 -/
def wOverNine15 : Zigzag Nat := mkZigzag wOverNine15Prices rfl rfl

/-- 18 段 0 与 1 严格交替共端底层 `Zigzag Nat`。 -/
def wOverNine18 : Zigzag Nat := mkZigzag wOverNine18Prices rfl rfl

/-- 九段之后重启见证：在连续 0 与 1 严格交替共端折线上，满 9 段完成三分后状态回到 `.fresh`
并从位置 9 重新起算：12 段与 15 段规范塔切点表均为 `[[0, 3, 6, 9]]`（不在 12、15 处续切），
到 18 段再次满 9 段时切点表为 `[[0, 3, 6, 9, 12, 15, 18]]`
（各输入均同时验证规范塔存在且任意规范塔切点表等于所列结果）。 -/
theorem witness_over_nine_restart :
    wOverNine12.val.items.length = 12 ∧
    (∃ t12 : LocalCanonicalDecomp cleanSplitRule .firstSegment wOverNine12.val,
      t12.val.cuts = [[0, 3, 6, 9]]) ∧
    (∀ t12 : LocalCanonicalDecomp cleanSplitRule .firstSegment wOverNine12.val,
      t12.val.cuts = [[0, 3, 6, 9]]) ∧
    wOverNine15.val.items.length = 15 ∧
    (∃ t15 : LocalCanonicalDecomp cleanSplitRule .firstSegment wOverNine15.val,
      t15.val.cuts = [[0, 3, 6, 9]]) ∧
    (∀ t15 : LocalCanonicalDecomp cleanSplitRule .firstSegment wOverNine15.val,
      t15.val.cuts = [[0, 3, 6, 9]]) ∧
    wOverNine18.val.items.length = 18 ∧
    (∃ t18 : LocalCanonicalDecomp cleanSplitRule .firstSegment wOverNine18.val,
      t18.val.cuts = [[0, 3, 6, 9, 12, 15, 18]]) ∧
    (∀ t18 : LocalCanonicalDecomp cleanSplitRule .firstSegment wOverNine18.val,
      t18.val.cuts = [[0, 3, 6, 9, 12, 15, 18]]) := by
  have h12 := exists_and_unique_cuts_of_witness cleanSplitRule
    .firstSegment wOverNine12.val [[0, 3, 6, 9]] rfl rfl rfl rfl rfl
  have h15 := exists_and_unique_cuts_of_witness cleanSplitRule
    .firstSegment wOverNine15.val [[0, 3, 6, 9]] rfl rfl rfl rfl rfl
  have h18 := exists_and_unique_cuts_of_witness cleanSplitRule
    .firstSegment wOverNine18.val [[0, 3, 6, 9, 12, 15, 18]] rfl rfl rfl rfl rfl
  exact ⟨rfl, h12.1, h12.2, rfl, h15.1, h15.2, rfl, h18.1, h18.2⟩

end WitnessOverNineRestart

end ChanTest.CleanSplitWitnesses
