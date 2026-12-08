module

public import Chan.Proofs.LevelTowerBasics

/-!
# FM-23（#2668）M8 同级别与不设上限对照实例：基础性质

本模块收同级别规则与不设上限规则的延伸界、永久震荡、三实例分块下界、负面结果与塔的移位相关定理。
各条的前提与结论见各自的陈述。
-/

namespace Chan.Proofs.SameLevelNoCapBasics

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CanonicalTower.History Chan.Proofs.LevelTowerBasics

universe u

@[expose] public section

/-! ## 一、辅助定义（永久震荡条件与输入族） -/

/-- 同核持续延伸条件：有限段列首三段成核，且序列中每一段均与该首核重叠。 -/
def AllExtendInitialCore {P : Type u} [LinearOrder P] (xs : List (Seg P)) : Prop :=
  ∃ z : Center P, Center.window? xs 0 3 = some z ∧ ∀ s ∈ xs, z.extendsWith s

/-- 第 `i` 段固定区间 `[0, 1]` 的交替段：偶数下标向上、奇数下标向下。 -/
def oscSeg (i : Nat) : Seg Nat :=
  let d : Dir := if i % 2 == 0 then .up else .down
  Seg.ofBounds d ⟨0, 1, by decide⟩ ⟨i, i + 1, Nat.le_succ i⟩
    (if i % 2 == 0 then 0 else 1) (if i % 2 == 0 then 1 else 0)
    (by split <;> decide) (by split <;> decide)

/-- 从索引 `start` 起连续生成 `n` 段 `[0, 1]` 交替段列。 -/
def oscSegsFrom : Nat → Nat → List (Seg Nat)
  | _, 0 => []
  | start, n + 1 => oscSeg start :: oscSegsFrom (start + 1) n

/-- 长度为 `n` 的 `[0, 1]` 严格共端永久震荡交替段列。 -/
def oscAltSeq (n : Nat) : AltSeq Nat :=
  ⟨oscSegsFrom 0 n, by
    have hdir : ∀ i : Nat, (oscSeg i).dir ≠ (oscSeg (i + 1)).dir := by
      intro i
      unfold oscSeg Seg.ofBounds
      dsimp only
      by_cases h : i % 2 = 0
      · have h1 : (i + 1) % 2 = 1 := by omega
        simp [h, h1]
      · have h0 : i % 2 = 1 := by omega
        have h1 : (i + 1) % 2 = 0 := by omega
        simp [h0, h1]
    have hchain : ∀ start m : Nat, (oscSegsFrom start m).IsChain (fun a b => a.dir ≠ b.dir) := by
      intro start m
      induction m generalizing start with
      | zero => exact List.isChain_nil
      | succ k ih =>
        cases k with
        | zero => exact List.isChain_singleton _
        | succ r => exact List.isChain_cons_cons.mpr ⟨hdir start, ih (start + 1)⟩
    exact hchain 0 n⟩

/-- 长度为 `n` 的 `[0, 1]` 严格共端永久震荡折线（`Zigzag Nat`）。 -/
def oscZigzag (n : Nat) : Zigzag Nat :=
  ⟨oscAltSeq n, by
    have hjoin : ∀ i : Nat, (oscSeg i).zigEnd = (oscSeg (i + 1)).zigStart := by
      intro i
      unfold oscSeg Seg.ofBounds Seg.zigEnd Seg.zigStart
      dsimp only
      by_cases h : i % 2 = 0
      · have h1 : (i + 1) % 2 = 1 := by omega
        simp [h, h1]
      · have h0 : i % 2 = 1 := by omega
        have h1 : (i + 1) % 2 = 0 := by omega
        simp [h0, h1]
    have hseg : ∀ start m : Nat,
        ∀ p ∈ (oscSegsFrom start m).zip (oscSegsFrom start m).tail, p.1.zigEnd = p.2.zigStart := by
      intro start m
      induction m generalizing start with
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

end

/-! ## 私有辅助引理 -/

private theorem length_takeWhile_le {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.takeWhile p).length ≤ l.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    simp only [List.takeWhile]
    split
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (length_takeWhile_le p xs)
    · exact Nat.zero_le _

private theorem extRun_le_length {P : Type u} [LinearOrder P] (xs : List (Seg P)) (start : Nat) :
    extRun xs start ≤ xs.length := by
  unfold extRun
  cases hdrop : xs.drop start with
  | nil => exact Nat.zero_le _
  | cons a rest1 =>
    cases rest1 with
    | nil => exact Nat.zero_le _
    | cons b rest2 =>
      cases rest2 with
      | nil => exact Nat.zero_le _
      | cons c tail =>
        dsimp only
        split
        · rename_i h
          have htw := length_takeWhile_le
            (fun s : Seg P => decide (overlaps ⟨(seedBounds a b c).1, (seedBounds a b c).2, h⟩ s.range)) tail
          have hlen : (xs.drop start).length = 3 + tail.length := by
            rw [hdrop]; simp; omega
          have hdrop_le : (xs.drop start).length ≤ xs.length := by
            simp
          omega
        · exact Nat.zero_le _

public section

/-! ## 二、第 1 项与第 3 项：延伸界（`CarryBoundedProp` 与 `BlockLengthBounded`） -/

/-- 目标深度 0 的同级别规则对任意委托子规则满足单核延伸界 3。 -/
theorem sameLevel_zero_carryBounded3 (sub : BlockRule.{u}) :
    CarryBoundedProp (sameLevelRule 0 sub) 3 := by
  intro P _ k xs past i
  unfold CarryBounded
  apply List.all_eq_true.mpr
  intro ⟨j, sc⟩ hm
  have ⟨_, _, hr⟩ := mem_ends (sameLevelRule 0 sub) k xs hm
  simp only [sameLevelRule, Nat.not_lt_zero, ↓reduceIte] at hr
  split at hr
  · rename_i hcond
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    have hjeq : j = i + 3 := hcond.1.2
    subst hjeq
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨Nat.le_refl _, ?_⟩
    unfold blockExtWithin
    apply List.all_eq_true.mpr
    intro start _
    simp only [decide_eq_true_eq]
    have hle := extRun_le_length (xs.extract i (i + 3)) start
    have hex : (xs.extract i (i + 3)).length ≤ 3 := by
      simp only [List.extract, List.length_take, List.length_drop]
      omega
    omega
  · simp at hr

/-- 若上界 `bound ≥ 3` 且委托子规则 `sub` 满足单核延伸界 `bound`，
则任意目标深度 `d` 的同级别规则 `sameLevelRule d sub` 亦满足单核延伸界 `bound`。 -/
theorem sameLevel_carryBounded (d bound : Nat) (sub : BlockRule.{u})
    (h3 : 3 ≤ bound) (hsub : CarryBoundedProp sub bound) :
    CarryBoundedProp (sameLevelRule d sub) bound := by
  intro P _ k xs past i
  by_cases hk : k < d
  · have hends : (sameLevelRule d sub).ends k xs past i = sub.ends k xs past i := by
      unfold BlockRule.ends
      congr 1
      funext j
      simp [sameLevelRule, hk]
    unfold CarryBounded
    rw [hends]
    exact hsub k xs past i
  · unfold CarryBounded
    apply List.all_eq_true.mpr
    intro ⟨j, sc⟩ hm
    have ⟨_, _, hr⟩ := mem_ends (sameLevelRule d sub) k xs hm
    simp only [sameLevelRule, hk, ↓reduceIte] at hr
    split at hr
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hjeq : j = i + 3 := hcond.1.2
      subst hjeq
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨Nat.le_refl _, ?_⟩
      unfold blockExtWithin
      apply List.all_eq_true.mpr
      intro start _
      simp only [decide_eq_true_eq]
      have hle := extRun_le_length (xs.extract i (i + 3)) start
      have hex : (xs.extract i (i + 3)).length ≤ 3 := by
        simp only [List.extract, List.length_take, List.length_drop]
        omega
      omega
    · simp at hr

end

end Chan.Proofs.SameLevelNoCapBasics
