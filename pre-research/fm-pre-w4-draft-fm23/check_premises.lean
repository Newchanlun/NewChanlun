import Chan.Proofs.LevelTowerBasics
import Chan.Proofs.SameLevelSearchLead
import Chan.Proofs.CleanSplitLaws

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CanonicalTower.History
open Chan.Proofs.LevelTowerBasics Chan.Proofs.SameLevelSearchLead Chan.Proofs.CleanSplit

namespace CheckPremises

-- 复用与 Fm23Stmts.lean 完全一致的辅助定义进行前提可满足性检验
def AllExtendInitialCore {P : Type _} [LinearOrder P] (xs : List (Seg P)) : Prop :=
  ∃ z : Center P, Center.window? xs 0 3 = some z ∧ ∀ s ∈ xs, z.extendsWith s

def oscSeg (i : Nat) : Seg Nat :=
  let d : Dir := if i % 2 == 0 then .up else .down
  Seg.ofBounds d ⟨0, 1, by decide⟩ ⟨i, i + 1, Nat.le_succ i⟩
    (if i % 2 == 0 then 0 else 1) (if i % 2 == 0 then 1 else 0)
    (by split <;> decide) (by split <;> decide)

def oscSegsFrom : Nat → Nat → List (Seg Nat)
  | _, 0 => []
  | start, n + 1 => oscSeg start :: oscSegsFrom (start + 1) n

def oscAltSeq (n : Nat) : AltSeq Nat :=
  ⟨oscSegsFrom 0 n, by
    have hdir : ∀ i : Nat, (oscSeg i).dir ≠ (oscSeg (i + 1)).dir := by
      intro i; unfold oscSeg Seg.ofBounds; dsimp only
      by_cases h : i % 2 = 0
      · have h1 : (i + 1) % 2 = 1 := by omega
        simp [h, h1]
      · have h0 : i % 2 = 1 := by omega
        have h1 : (i + 1) % 2 = 0 := by omega
        simp [h0, h1]
    have hchain : ∀ start m : Nat, (oscSegsFrom start m).IsChain (fun a b => a.dir ≠ b.dir) := by
      intro start m; induction m generalizing start with
      | zero => exact List.isChain_nil
      | succ k ih =>
        cases k with
        | zero => exact List.isChain_singleton _
        | succ r => exact List.isChain_cons_cons.mpr ⟨hdir start, ih (start + 1)⟩
    exact hchain 0 n⟩

def oscZigzag (n : Nat) : Zigzag Nat :=
  ⟨oscAltSeq n, by
    have hjoin : ∀ i : Nat, (oscSeg i).zigEnd = (oscSeg (i + 1)).zigStart := by
      intro i; unfold oscSeg Seg.ofBounds Seg.zigEnd Seg.zigStart; dsimp only
      by_cases h : i % 2 = 0
      · have h1 : (i + 1) % 2 = 1 := by omega
        simp [h, h1]
      · have h0 : i % 2 = 1 := by omega
        have h1 : (i + 1) % 2 = 0 := by omega
        simp [h0, h1]
    have hseg : ∀ start m : Nat,
        ∀ p ∈ (oscSegsFrom start m).zip (oscSegsFrom start m).tail, p.1.zigEnd = p.2.zigStart := by
      intro start m; induction m generalizing start with
      | zero => intro p hp; simp [oscSegsFrom] at hp
      | succ k ih =>
        cases k with
        | zero => intro p hp; simp [oscSegsFrom] at hp
        | succ r =>
          intro p hp
          simp only [oscSegsFrom, List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
          rcases hp with rfl | htail
          · exact hjoin start
          · exact ih (start + 1) p htail
    exact hseg 0 n⟩

-- Premise 2: sameLevel_carryBounded (3 ≤ bound ∧ CarryBoundedProp sub bound)
example : ∃ (d bound : Nat) (sub : BlockRule.{0}), 3 ≤ bound ∧ CarryBoundedProp sub bound :=
  ⟨1, 3, sameLevelSearchLeadRule 0 noCapRule, Nat.le_refl 3,
    sameLevelSearchLead_zero_carryBounded3 noCapRule⟩

example : ∃ (d bound : Nat) (sub : BlockRule.{0}), 3 ≤ bound ∧ CarryBoundedProp sub bound :=
  ⟨1, 9, cleanSplitRule.{0}, by decide, cleanSplit_carryBounded9⟩

-- Premise 6 & 7: AllExtendInitialCore (oscAltSeq 4).items
example : AllExtendInitialCore (oscAltSeq 4).items := by
  refine ⟨(Center.window? (oscAltSeq 4).items 0 3).get (by decide), ?_, ?_⟩
  · decide
  · decide

-- Premise 9: base.items.length ≤ 4 ∧ 存在 tC, tN, tS
example : ∃ (base : AltSeq Nat), base.items.length ≤ 4 ∧
    Nonempty (LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment base) ∧
    Nonempty (LocalCanonicalDecomp noCapRule .firstSegment base) ∧
    Nonempty (LocalCanonicalDecomp (sameLevelRule 0 noCapRule) .firstSegment base) := by
  refine ⟨oscAltSeq 4, by decide, ?_, ?_, ?_⟩
  · exact ⟨(localCanonical_carry_default_unique (dir := .firstSegment) (base := oscAltSeq 4)).choose⟩
  · exact ⟨(localCanonical_nocap_unique (dir := .firstSegment) (b := oscAltSeq 4)).choose⟩
  · exact ⟨(localCanonical_sameLevel_zero_unique noCapRule (dir := .firstSegment) (base := oscAltSeq 4)).choose⟩

-- Premise 10: Zigzag len ≤ 5 ∧ 存在 tC, tN, tS
example : ∃ (z : Zigzag Nat), z.val.items.length ≤ 5 ∧
    Nonempty (LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment z.val) ∧
    Nonempty (LocalCanonicalDecomp noCapRule .firstSegment z.val) ∧
    Nonempty (LocalCanonicalDecomp (sameLevelRule 0 noCapRule) .firstSegment z.val) := by
  refine ⟨oscZigzag 5, by decide, ?_, ?_, ?_⟩
  · exact ⟨(localCanonical_carry_default_unique (dir := .firstSegment) (base := (oscZigzag 5).val)).choose⟩
  · exact ⟨(localCanonical_nocap_unique (dir := .firstSegment) (b := (oscZigzag 5).val)).choose⟩
  · exact ⟨(localCanonical_sameLevel_zero_unique noCapRule (dir := .firstSegment) (base := (oscZigzag 5).val)).choose⟩

-- Premise 11: base.items.length ≤ 6 ∧ 存在 tC, tN 且 tN.val.cuts ≠ []（使用主干 bPos）
example : ∃ (base : AltSeq Nat)
    (_ : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) .firstSegment base)
    (tN : LocalCanonicalDecomp noCapRule .firstSegment base),
    base.items.length ≤ 6 ∧ tN.val.cuts ≠ [] := by
  refine ⟨bPos,
    (localCanonical_carry_default_unique (dir := .firstSegment) (base := bPos)).choose,
    ⟨tPosN, pos_checks_nocap.2.1, pos_checks_nocap.2.2.2.1⟩,
    by decide, ?_⟩
  have h := pos_checks_nocap.2.2.2.2 ⟨tPosN, pos_checks_nocap.2.1, pos_checks_nocap.2.2.2.1⟩
  rw [h]
  decide

-- Premise 12 & 13: 首三段不成核且后续位置 1 成核（使用主干 bS）
example : Center.window? bS.items 0 3 = none ∧
    1 < bS.items.length ∧ (Center.window? bS.items 1 (1 + 3)).isSome = true := by
  decide +kernel

-- Premise 14 & 15: len ≤ 4
example : (oscAltSeq 4).items.length ≤ 4 := by decide

-- Premise 18: 0 < k
example : 0 < 1 := by decide

-- Premise 19, 20, 21, 23, 24: k ≤ d ∧ DepthShiftRank / DepthShiftAgreement
example : 1 ≤ 2 ∧
    (∀ {A : Type} [LinearOrder A] (j : Nat) (xs : List (Seg A)) (past : List Nat) (i stop : Nat),
      j < 2 - 1 → noCapRule.rank j xs past i stop = noCapRule.rank (1 + j) xs past i stop) ∧
    DepthShiftRank noCapRule noCapRule 1 ∧
    DepthShiftAgreement noCapRule noCapRule 1 :=
  ⟨by decide, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩

-- Premise 25: d < k
example : 0 < 1 := by decide

end CheckPremises
