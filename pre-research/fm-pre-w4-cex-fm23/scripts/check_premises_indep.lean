import Chan.Proofs.LevelTowerBasics
import Chan.Proofs.SameLevelSearchLead

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CanonicalTower.History Chan.Proofs.LevelTowerBasics
open Chan.Proofs.SameLevelSearchLead

namespace IndepPremisesCheck

-- 复写辅助定义（避免 import 外部草稿）
def AllExtendInitialCore' {P : Type _} [LinearOrder P] (xs : List (Seg P)) : Prop :=
  ∃ z : Center P, Center.window? xs 0 3 = some z ∧ ∀ s ∈ xs, z.extendsWith s

-- 1. sameLevel_carryBounded 前提可满足（silentRule 与非平凡 sameLevelSearchLeadRule）
theorem prem_2_silent : 3 ≤ 3 ∧ CarryBoundedProp (silentRule.{0}) 3 := by
  refine ⟨le_rfl, ?_⟩
  intro A _ k xs past i
  simp [CarryBounded, BlockRule.ends, silentRule]

theorem prem_2_nontrivial : 3 ≤ 3 ∧ CarryBoundedProp (sameLevelSearchLeadRule 0 noCapRule) 3 :=
  ⟨le_rfl, sameLevelSearchLead_zero_carryBounded3 noCapRule⟩

-- 2. AllExtendInitialCore 前提可满足（构造非等幅喇叭口扩张交替段列，非 oscAltSeq）
def flareSeg (i lo hi : Nat) (h : lo ≤ hi) : Seg Nat :=
  let d : Dir := if i % 2 == 0 then .up else .down
  Seg.ofBounds d ⟨lo, hi, h⟩ ⟨i, i + 1, Nat.le_succ i⟩ lo hi ⟨le_rfl, h⟩ ⟨h, le_rfl⟩

def flare5Base : AltSeq Nat :=
  ⟨[flareSeg 0 10 20 (by decide),
    flareSeg 1 10 20 (by decide),
    flareSeg 2 10 20 (by decide),
    flareSeg 3 5 25 (by decide),
    flareSeg 4 0 30 (by decide)], by decide⟩

theorem prem_6_7_flare : AllExtendInitialCore' flare5Base.items := by
  have hz : (Center.window? flare5Base.items 0 3).isSome = true := by decide
  obtain ⟨z, hzeq⟩ := Option.isSome_iff_exists.mp hz
  refine ⟨z, hzeq, ?_⟩
  have hall : flare5Base.items.all (fun s => decide (z.extendsWith s)) = true := by
    have hdec : (match Center.window? flare5Base.items 0 3 with
      | some w => flare5Base.items.all (fun s => decide (w.extendsWith s))
      | none => false) = true := by decide
    simpa [hzeq] using hdec
  intro s hs
  exact of_decide_eq_true (List.all_eq_true.mp hall s hs)

-- 3. 陈述 9/10/11 前提可满足（含 5 段 break5 上 tN.val.cuts ≠ []）
def break5Alt : AltSeq Nat := ⟨prices [20, 10, 20, 10, 35, 25], by decide +kernel⟩
def break5Zig : Zigzag Nat := ⟨break5Alt, by decide +kernel⟩

theorem prem_9_10_11 :
    (bS.items.length ≤ 4 ∧
      Nonempty (LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment bS) ∧
      Nonempty (LocalCanonicalDecomp noCapRule .firstSegment bS) ∧
      Nonempty (LocalCanonicalDecomp (sameLevelRule 0 noCapRule) .firstSegment bS)) ∧
    (break5Zig.val.items.length ≤ 5 ∧
      Nonempty (LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment break5Zig.val) ∧
      Nonempty (LocalCanonicalDecomp noCapRule .firstSegment break5Zig.val) ∧
      Nonempty (LocalCanonicalDecomp (sameLevelRule 0 noCapRule) .firstSegment break5Zig.val)) ∧
    (break5Alt.items.length ≤ 6 ∧
      ∃ (tC : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment break5Alt)
        (tN : LocalCanonicalDecomp noCapRule .firstSegment break5Alt),
        tN.val.cuts ≠ []) := by
  refine ⟨⟨by decide, ⟨(localCanonical_carry_default_unique (dir := .firstSegment) (base := bS)).choose⟩,
            ⟨(localCanonical_nocap_unique (dir := .firstSegment) (b := bS)).choose⟩,
            ⟨(localCanonical_sameLevel_zero_unique (dir := .firstSegment) (base := bS) noCapRule).choose⟩⟩,
          ⟨by decide, ⟨(localCanonical_carry_default_unique (dir := .firstSegment) (base := break5Zig.val)).choose⟩,
            ⟨(localCanonical_nocap_unique (dir := .firstSegment) (b := break5Zig.val)).choose⟩,
            ⟨(localCanonical_sameLevel_zero_unique (dir := .firstSegment) (base := break5Zig.val) noCapRule).choose⟩⟩,
          ⟨by decide, ?_⟩⟩
  let tC := (localCanonical_carry_default_unique (dir := .firstSegment) (base := break5Alt)).choose
  let row : CutChain break5Alt.items.length := ⟨[0, 4], by decide, by decide, by decide⟩
  let tNraw : LevelTower noCapRule .firstSegment break5Alt :=
    mkOneRowTower noCapRule .firstSegment break5Alt row (by decide) (by decide)
  let tN : LocalCanonicalDecomp noCapRule .firstSegment break5Alt :=
    ⟨tNraw, by decide +kernel, by decide +kernel⟩
  exact ⟨tC, tN, by decide⟩

-- 4. 陈述 12/13/14/15 前提可满足
theorem prem_12_13_14_15 :
    Center.window? bS.items 0 3 = none ∧
    (1 < bS.items.length ∧ (Center.window? bS.items 1 4).isSome = true) ∧
    bS.items.length ≤ 4 := by
  decide +kernel

-- 5. 陈述 19 严格弱于陈述 20 的非平凡前提实例：
-- d = 2, k = 1 (d - k = 1), sub = sameLevelRule 2 noCapRule, subRestart = noCapRule
-- 对 j < 1 (即 j = 0)，subRestart.rank 0 = noCapRule.rank 0 = sub.rank 1；
-- 但对 j = 1，subRestart.rank 1 = noCapRule.rank 1 ≠ (sameLevelRule 2 noCapRule).rank 2！
theorem prem_19_strictly_weaker_than_20 :
    (1 ≤ 2) ∧
    (∀ {A : Type} [LinearOrder A] (j : Nat) (xs : List (Seg A)) (past : List Nat) (i stop : Nat),
      j < 2 - 1 → noCapRule.rank j xs past i stop = (sameLevelRule 2 noCapRule).rank (1 + j) xs past i stop) ∧
    ¬ DepthShiftRank (sameLevelRule 2 noCapRule) noCapRule 1 := by
  refine ⟨by omega, ?_, ?_⟩
  · intro A _ j xs past i stop hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp [sameLevelRule, noCapRule]
  · intro h
    have h1 := h 1 (prices [0, 1, 0, 1]) [] 0 3
    have hne : noCapRule.rank 1 (prices [0, 1, 0, 1]) [] 0 3 ≠
        (sameLevelRule 2 noCapRule).rank (1 + 1) (prices [0, 1, 0, 1]) [] 0 3 := by decide
    exact hne h1

-- 6. 陈述 20/21/25 前提可满足
theorem prem_20_21_25 :
    (1 ≤ 2 ∧ DepthShiftAgreement (silentRule.{0}) (silentRule.{0}) 1) ∧
    (0 < 1) := by
  refine ⟨⟨by omega, ?_⟩, by omega⟩
  intro A _ j xs past i stop
  exact ⟨rfl, rfl⟩

#print axioms prem_2_silent
#print axioms prem_2_nontrivial
#print axioms prem_6_7_flare
#print axioms prem_9_10_11
#print axioms prem_12_13_14_15
#print axioms prem_19_strictly_weaker_than_20
#print axioms prem_20_21_25

end IndepPremisesCheck
