module

public import Chan.Proofs.SameLevelSearchLead
public import Chan.Defs.Level.NoCap
public import ChanTest.CleanSplitWitnesses

/-!
# 带前导搜索的同级别分解规则的内核见证与前提反例

本模块复用 `ChanTest.CleanSplitWitnesses.mkZigzag`、`ChanTest.CleanSplitWitnesses.segsOfSpecs`、
`ChanTest.CleanSplitWitnesses.exists_and_unique_cuts_of_witness` 与
`Chan.Proofs.CanonicalTower.prices`，以内核可判定求值与完整规范塔构造验证四组见证：
1. 票例 `1, 0, 3, 2, 3`（`4` 段共端交替折线）：位置 `0` 不成核、位置 `1` 成核；目标深度 `0` 下
   `Chan.Defs.Level.sameLevelSearchLeadRule` 的规范塔唯一切点表为 `[[0, 4]]`，
   `Chan.Defs.Level.sameLevelRule` 的规范塔唯一切点表为 `[]`；与
   `Chan.Proofs.SameLevelSearchLead.sameLevel_eq_searchLead_zero_of_len_le_3` 合看，
   目标深度 `0` 下两规则发生分歧的最短段数为 `4`。
2. 空塔见证与另一非空见证：`3` 段无核共端折线 `[1, 0, 3, 2]` 上规范塔唯一切点表为 `[]`；
   `6` 段共端折线 `[0, 2, 0, 2, 0, 2, 0]` 上 `sameLevelSearchLeadRule` 与 `sameLevelRule`
   在目标深度 `0` 下的规范塔唯一切点表均为 `[[0, 3, 6]]`。
3. `Zigzag` 两项前提的反例：不共端的 `5` 段严格交替段列首核下标为 `2`（前导长 `2`），
   去掉交替的 `4` 段共端单调上行段列在位置 `0` 与 `1` 均不成核且全列无核，说明
   `Chan.Proofs.SameLevelSearchLead.zigzag_seed_or_next_seed` 与
   `Chan.Proofs.SameLevelSearchLead.zigzag_firstSeedFrom_le_succ` 的共端与交替前提均不可省略。
4. 吸收奇数长前导且该块非末块时的上层起笔方向见证：`7` 段共端折线 `[1, 0, 3, 2, 3, 2, 3, 2]`
   上目标深度 `0` 的 `sameLevelSearchLeadRule` 唯一切点表为 `[[0, 4, 7]]`，升层后相邻两段起笔同为
   `.down`；此为吸收奇数长前导的偶数长非末块结构差别。
-/

@[expose] public section

namespace ChanTest.SameLevelSearchLeadWitnesses

open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Path
open Chan.Proofs.CanonicalTower Chan.Proofs.SameLevelSearchLead ChanTest.CleanSplitWitnesses

section TicketLead4

/-- 票例 `1, 0, 3, 2, 3` 对应的 `4` 段共端交替折线 `Chan.Defs.Alt.Zigzag Nat`。 -/
def wLead4 : Zigzag Nat :=
  mkZigzag [1, 0, 3, 2, 3] rfl rfl

/-- 票例 `1, 0, 3, 2, 3` 分歧见证：核验其为 `4` 段共端交替折线、逐段方向与区间、位置 `0` 不成核、
位置 `1` 成核（首核下标为 `1`），且目标深度 `0` 下 `Chan.Defs.Level.sameLevelSearchLeadRule`
的规范塔存在且任意规范塔切点表均为 `[[0, 4]]`，而 `Chan.Defs.Level.sameLevelRule`
的规范塔存在且任意规范塔切点表均为 `[]`。 -/
theorem witness_lead4_divergence :
    wLead4.val.items.length = 4 ∧
    (wLead4.val.items.map fun s => (s.dir, s.range.lo, s.range.hi)) =
      [(.down, 0, 1), (.up, 0, 3), (.down, 2, 3), (.up, 2, 3)] ∧
    CanSeedCenter wLead4.val.items 0 = false ∧
    Center.window? wLead4.val.items 0 3 = none ∧
    CanSeedCenter wLead4.val.items 1 = true ∧
    firstSeedFrom wLead4.val.items 0 = some 1 ∧
    ((∃ tB : LocalCanonicalDecomp (sameLevelSearchLeadRule 0 noCapRule) .firstSegment wLead4.val,
        tB.val.cuts = [[0, 4]]) ∧
      (∀ tB : LocalCanonicalDecomp (sameLevelSearchLeadRule 0 noCapRule) .firstSegment wLead4.val,
        tB.val.cuts = [[0, 4]])) ∧
    ((∃ tA : LocalCanonicalDecomp (sameLevelRule 0 noCapRule) .firstSegment wLead4.val,
        tA.val.cuts = []) ∧
      (∀ tA : LocalCanonicalDecomp (sameLevelRule 0 noCapRule) .firstSegment wLead4.val,
        tA.val.cuts = [])) := by
  have hB := exists_and_unique_cuts_of_witness
    (sameLevelSearchLeadRule 0 noCapRule) .firstSegment wLead4.val [[0, 4]]
    rfl rfl rfl rfl rfl
  have hA := exists_and_unique_cuts_of_witness
    (sameLevelRule 0 noCapRule) .firstSegment wLead4.val []
    rfl rfl rfl rfl (by decide)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hB, hA⟩

end TicketLead4

section EmptyAndNonempty

/-- `3` 段共端交替折线 `1, 0, 3, 2`：三段区间 `[0, 1]`、`[0, 3]`、`[2, 3]` 无公共交，全列无核。 -/
def wEmptyNoSeed3 : Zigzag Nat :=
  mkZigzag [1, 0, 3, 2] rfl rfl

/-- 空塔见证：在找不到核的 `3` 段共端交替折线 `wEmptyNoSeed3` 上，`firstSeedFrom = none`，
目标深度 `0` 下 `Chan.Defs.Level.sameLevelSearchLeadRule` 与 `Chan.Defs.Level.sameLevelRule`
的规范塔均存在且任意规范塔切点表均为 `[]`。 -/
theorem witness_empty_no_seed3 :
    wEmptyNoSeed3.val.items.length = 3 ∧
    CanSeedCenter wEmptyNoSeed3.val.items 0 = false ∧
    firstSeedFrom wEmptyNoSeed3.val.items 0 = none ∧
    ((∃ tB : LocalCanonicalDecomp (sameLevelSearchLeadRule 0 noCapRule) .firstSegment wEmptyNoSeed3.val,
        tB.val.cuts = []) ∧
      (∀ tB : LocalCanonicalDecomp (sameLevelSearchLeadRule 0 noCapRule) .firstSegment wEmptyNoSeed3.val,
        tB.val.cuts = [])) ∧
    ((∃ tA : LocalCanonicalDecomp (sameLevelRule 0 noCapRule) .firstSegment wEmptyNoSeed3.val,
        tA.val.cuts = []) ∧
      (∀ tA : LocalCanonicalDecomp (sameLevelRule 0 noCapRule) .firstSegment wEmptyNoSeed3.val,
        tA.val.cuts = [])) := by
  have hB := exists_and_unique_cuts_of_witness
    (sameLevelSearchLeadRule 0 noCapRule) .firstSegment wEmptyNoSeed3.val []
    rfl rfl rfl rfl (by decide)
  have hA := exists_and_unique_cuts_of_witness
    (sameLevelRule 0 noCapRule) .firstSegment wEmptyNoSeed3.val []
    rfl rfl rfl rfl (by decide)
  exact ⟨rfl, rfl, rfl, hB, hA⟩

/-- `6` 段共端交替折线 `0, 2, 0, 2, 0, 2, 0`：每三段皆成核，用于非空多块与一致域见证。 -/
def wNonempty6 : Zigzag Nat :=
  mkZigzag [0, 2, 0, 2, 0, 2, 0] rfl rfl

/-- 非空多块见证：在 `6` 段共端交替折线 `wNonempty6` 上，`firstSeedFrom` 在 `0` 处即得 `some 0`，
`sameLevelStop` 为 `6` 且从 `6` 起无核，目标深度 `0` 下 `sameLevelSearchLeadRule` 与
`sameLevelRule` 的规范塔均存在且任意规范塔切点表均为 `[[0, 3, 6]]`。 -/
theorem witness_nonempty_two_blocks6 :
    wNonempty6.val.items.length = 6 ∧
    firstSeedFrom wNonempty6.val.items 0 = some 0 ∧
    sameLevelStop wNonempty6.val.items = 6 ∧
    firstSeedFrom wNonempty6.val.items (sameLevelStop wNonempty6.val.items) = none ∧
    ((∃ tB : LocalCanonicalDecomp (sameLevelSearchLeadRule 0 noCapRule) .firstSegment wNonempty6.val,
        tB.val.cuts = [[0, 3, 6]]) ∧
      (∀ tB : LocalCanonicalDecomp (sameLevelSearchLeadRule 0 noCapRule) .firstSegment wNonempty6.val,
        tB.val.cuts = [[0, 3, 6]])) ∧
    ((∃ tA : LocalCanonicalDecomp (sameLevelRule 0 noCapRule) .firstSegment wNonempty6.val,
        tA.val.cuts = [[0, 3, 6]]) ∧
      (∀ tA : LocalCanonicalDecomp (sameLevelRule 0 noCapRule) .firstSegment wNonempty6.val,
        tA.val.cuts = [[0, 3, 6]])) := by
  have hB := exists_and_unique_cuts_of_witness
    (sameLevelSearchLeadRule 0 noCapRule) .firstSegment wNonempty6.val [[0, 3, 6]]
    rfl rfl rfl rfl rfl
  have hA := exists_and_unique_cuts_of_witness
    (sameLevelRule 0 noCapRule) .firstSegment wNonempty6.val [[0, 3, 6]]
    rfl rfl rfl rfl rfl
  obtain ⟨tA, htA⟩ := hA.1
  have hstop : sameLevelStop wNonempty6.val.items = 6 := by
    rcases sameLevel_zero_canonical_row_and_stop noCapRule tA with ⟨hnil, _⟩ | ⟨j, js, hcuts, _, hlast⟩
    · rw [htA] at hnil; simp at hnil
    · rw [htA] at hcuts
      simp only [List.cons.injEq, and_true] at hcuts
      obtain ⟨_, rfl, rfl⟩ := hcuts
      exact (Option.some.inj hlast).symm
  have hnone : firstSeedFrom wNonempty6.val.items (sameLevelStop wNonempty6.val.items) = none := by
    rw [hstop]; rfl
  exact ⟨rfl, rfl, hstop, hnone, hB, hA⟩

end EmptyAndNonempty

section ZigzagPremiseCounterexamples

/-- 去掉共端前提的反例底层：不共端的 `5` 段严格交替段列（区间 `[0, 1]`、`[2, 3]`、`[4, 6]`、
`[4, 6]`、`[4, 6]`），首核下标为 `2`。 -/
def wAltGap5 : AltSeq Nat :=
  ⟨segsOfSpecs [(false, 0, 1), (true, 2, 3), (false, 4, 6), (true, 4, 6), (false, 4, 6)], by decide⟩

/-- 去掉交替前提的反例段列：`4` 段共端单调上行折线 `0, 1, 2, 3, 4`，位置 `0` 与位置 `1` 均不成核。 -/
def wMonoJoined4 : List (Seg Nat) :=
  prices [0, 1, 2, 3, 4]

/-- 共端与交替前提必要性反例见证：
1. 一般交替段列 `wAltGap5` 严格交替但不共端，位置 `0` 与 `1` 均不成核、首核下标为 `2`（前导长 `2`），
   且目标深度 `0` 下 `sameLevelSearchLeadRule` 唯一切 `[[0, 5]]`、`sameLevelRule` 唯一切 `[]`；
2. 单调共端段列 `wMonoJoined4` 满足相邻共端但不满足方向交替，位置 `0` 与 `1` 均不成核且全列无核。 -/
theorem witness_zigzag_premise_counterexamples :
    wAltGap5.items.length = 5 ∧
    (¬ ∀ p ∈ wAltGap5.items.zip wAltGap5.items.tail, p.1.zigEnd = p.2.zigStart) ∧
    CanSeedCenter wAltGap5.items 0 = false ∧
    CanSeedCenter wAltGap5.items 1 = false ∧
    CanSeedCenter wAltGap5.items 2 = true ∧
    firstSeedFrom wAltGap5.items 0 = some 2 ∧
    ((∃ tB : LocalCanonicalDecomp (sameLevelSearchLeadRule 0 noCapRule) .firstSegment wAltGap5,
        tB.val.cuts = [[0, 5]]) ∧
      (∀ tB : LocalCanonicalDecomp (sameLevelSearchLeadRule 0 noCapRule) .firstSegment wAltGap5,
        tB.val.cuts = [[0, 5]])) ∧
    ((∃ tA : LocalCanonicalDecomp (sameLevelRule 0 noCapRule) .firstSegment wAltGap5,
        tA.val.cuts = []) ∧
      (∀ tA : LocalCanonicalDecomp (sameLevelRule 0 noCapRule) .firstSegment wAltGap5,
        tA.val.cuts = [])) ∧
    wMonoJoined4.length = 4 ∧
    (∀ p ∈ wMonoJoined4.zip wMonoJoined4.tail, p.1.zigEnd = p.2.zigStart) ∧
    (¬ wMonoJoined4.IsChain (fun a b => a.dir ≠ b.dir)) ∧
    CanSeedCenter wMonoJoined4 0 = false ∧
    CanSeedCenter wMonoJoined4 1 = false ∧
    firstSeedFrom wMonoJoined4 0 = none := by
  have hB := exists_and_unique_cuts_of_witness
    (sameLevelSearchLeadRule 0 noCapRule) .firstSegment wAltGap5 [[0, 5]]
    rfl rfl rfl rfl rfl
  have hA := exists_and_unique_cuts_of_witness
    (sameLevelRule 0 noCapRule) .firstSegment wAltGap5 []
    rfl rfl rfl rfl (by decide)
  exact ⟨rfl, by decide, rfl, rfl, rfl, rfl, hB, hA, rfl, by decide, by decide, rfl, rfl, rfl⟩

end ZigzagPremiseCounterexamples

section UpperSameStartDir

/-- `7` 段共端交替折线 `1, 0, 3, 2, 3, 2, 3, 2`：首块 `[0, 4)` 吸收奇数长（`1` 段）前导且非末块，
后接块 `[4, 7)`。 -/
def wBreakAlt7 : Zigzag Nat :=
  mkZigzag [1, 0, 3, 2, 3, 2, 3, 2] rfl rfl

/-- 吸收奇数长前导且该块非末块时的上层同向见证：在 `7` 段共端交替折线 `wBreakAlt7` 上，
目标深度 `0` 下 `Chan.Defs.Level.sameLevelSearchLeadRule` 的规范塔存在且任意规范塔切点表均为
`[[0, 4, 7]]`；经 `Chan.Defs.Level.Stage.ascend` 按 `.firstSegment` 策略升层后，
上一层两段的起笔方向均为 `.down`（相邻两段起笔同向）。 -/
theorem witness_odd_lead_nonfinal_upper_same_dir7 :
    wBreakAlt7.val.items.length = 7 ∧
    CanSeedCenter wBreakAlt7.val.items 0 = false ∧
    firstSeedFrom wBreakAlt7.val.items 0 = some 1 ∧
    ((∃ tB : LocalCanonicalDecomp (sameLevelSearchLeadRule 0 noCapRule) .firstSegment wBreakAlt7.val,
        tB.val.cuts = [[0, 4, 7]]) ∧
      (∀ tB : LocalCanonicalDecomp (sameLevelSearchLeadRule 0 noCapRule) .firstSegment wBreakAlt7.val,
        tB.val.cuts = [[0, 4, 7]])) ∧
    (∃ lc up,
      (Stage.bottom wBreakAlt7.val).ascend .firstSegment [0, 4, 7] = some (lc, up) ∧
      up.items.map Seg.dir = [.down, .down] ∧
      ¬ up.items.IsChain (fun a b => a.dir ≠ b.dir)) := by
  have hB := exists_and_unique_cuts_of_witness
    (sameLevelSearchLeadRule 0 noCapRule) .firstSegment wBreakAlt7.val [[0, 4, 7]]
    rfl rfl rfl rfl rfl
  refine ⟨rfl, rfl, rfl, hB, ?_⟩
  cases hasc : (Stage.bottom wBreakAlt7.val).ascend .firstSegment [0, 4, 7] with
  | none =>
    have hsome : ((Stage.bottom wBreakAlt7.val).ascend .firstSegment [0, 4, 7]).isSome = true := by
      decide
    rw [hasc] at hsome
    simp at hsome
  | some p =>
    refine ⟨p.1, p.2, rfl, ?_, ?_⟩
    · have hdirs : (((Stage.bottom wBreakAlt7.val).ascend .firstSegment [0, 4, 7]).map
          fun q => q.2.items.map Seg.dir) = some [.down, .down] := by decide
      rw [hasc] at hdirs
      exact Option.some.inj hdirs
    · have hdirs : (((Stage.bottom wBreakAlt7.val).ascend .firstSegment [0, 4, 7]).map
          fun q => q.2.items.map Seg.dir) = some [.down, .down] := by decide
      rw [hasc] at hdirs
      have hmap : p.2.items.map Seg.dir = [.down, .down] := Option.some.inj hdirs
      cases hitems : p.2.items with
      | nil => simp [hitems] at hmap
      | cons a rest =>
        cases rest with
        | nil => simp [hitems] at hmap
        | cons b rest2 =>
          cases rest2 with
          | nil =>
            rw [hitems] at hmap
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
            intro hchain
            have hab : a.dir ≠ b.dir := (List.isChain_cons_cons.mp hchain).1
            exact hab (hmap.1.trans hmap.2.symm)
          | cons _ _ => simp [hitems] at hmap

end UpperSameStartDir

end ChanTest.SameLevelSearchLeadWitnesses
