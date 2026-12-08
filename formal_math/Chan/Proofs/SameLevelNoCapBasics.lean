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

private def unitSegNat : Seg Nat :=
  Seg.ofBounds .up ⟨0, 1, by decide⟩ ⟨0, 1, by decide⟩ 0 1 (by decide) (by decide)

private def gapUpSegNat : Seg Nat :=
  Seg.ofBounds .up ⟨2, 3, by decide⟩ ⟨0, 1, by decide⟩ 2 3 (by decide) (by decide)

private def gapBackSegNat : Seg Nat :=
  Seg.ofBounds .down ⟨2, 3, by decide⟩ ⟨0, 1, by decide⟩ 3 2 (by decide) (by decide)

private def gapBreakSeq (m : Nat) : List (Seg Nat) :=
  List.replicate m unitSegNat ++ [gapUpSegNat, gapBackSegNat]

private theorem takeWhile_replicate_true {α : Type*} (p : α → Bool) (x : α) (hx : p x = true) :
    ∀ n : Nat, (List.replicate n x).takeWhile p = List.replicate n x
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, List.takeWhile_cons, hx, ↓reduceIte]
    rw [takeWhile_replicate_true p x hx n]

private theorem takeWhile_append_of_all_false_head {α : Type*} (p : α → Bool) (x y : α)
    (hx : p x = true) (hy : p y = false) (ys : List α) :
    ∀ n : Nat, (List.replicate n x ++ y :: ys).takeWhile p = List.replicate n x
  | 0 => by simp [hy]
  | n + 1 => by
    simp only [List.replicate_succ, List.cons_append, List.takeWhile_cons, hx, ↓reduceIte]
    rw [takeWhile_append_of_all_false_head p x y hx hy ys n]

private theorem extRun_replicate_unit (m : Nat) (hm : 3 ≤ m) :
    extRun (List.replicate m unitSegNat) 0 = m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have hrep : List.replicate (k + 3) unitSegNat =
      unitSegNat :: unitSegNat :: unitSegNat :: List.replicate k unitSegNat := by
    simp [List.replicate_succ]
  unfold extRun
  rw [List.drop_zero, hrep]
  dsimp only
  have hsb : (seedBounds unitSegNat unitSegNat unitSegNat).1 ≤
      (seedBounds unitSegNat unitSegNat unitSegNat).2 := by decide
  rw [dite_eq_left_of_eq_true (eq_true hsb)]
  have hov : decide (overlaps ⟨(seedBounds unitSegNat unitSegNat unitSegNat).1,
      (seedBounds unitSegNat unitSegNat unitSegNat).2, hsb⟩ unitSegNat.range) = true := by
    simp [overlaps, seedBounds, unitSegNat, Seg.ofBounds]
  rw [takeWhile_replicate_true (fun s : Seg Nat =>
      decide (overlaps ⟨(seedBounds unitSegNat unitSegNat unitSegNat).1,
        (seedBounds unitSegNat unitSegNat unitSegNat).2, hsb⟩ s.range)) unitSegNat hov k,
    List.length_replicate]
  omega

private theorem extRun_gapBreakSeq_take (m t : Nat) (hm : 3 ≤ m) (ht : 3 ≤ t) :
    extRun ((gapBreakSeq m).take t) 0 = min t m := by
  by_cases hle : t ≤ m
  · have htake : (gapBreakSeq m).take t = List.replicate t unitSegNat := by
      unfold gapBreakSeq
      rw [List.take_append_of_le_length (by simp [hle]), List.take_replicate, Nat.min_eq_left hle]
    rw [htake, extRun_replicate_unit t ht, Nat.min_eq_left hle]
  · have hgt : m < t := by omega
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    have htake : (gapBreakSeq (k + 3)).take t =
        List.replicate (k + 3) unitSegNat ++ ([gapUpSegNat, gapBackSegNat].take (t - (k + 3))) := by
      unfold gapBreakSeq
      rw [List.take_append, List.take_replicate, Nat.min_eq_right (by omega), List.length_replicate]
    obtain ⟨r, hr⟩ : ∃ r, t - (k + 3) = r + 1 := ⟨t - (k + 3) - 1, by omega⟩
    rw [htake, hr]
    simp only [List.take_succ_cons]
    have hrep : List.replicate (k + 3) unitSegNat ++ gapUpSegNat :: List.take r [gapBackSegNat] =
        unitSegNat :: unitSegNat :: unitSegNat ::
          (List.replicate k unitSegNat ++ gapUpSegNat :: List.take r [gapBackSegNat]) := by
      simp [List.replicate_succ]
    unfold extRun
    rw [List.drop_zero, hrep]
    dsimp only
    have hsb : (seedBounds unitSegNat unitSegNat unitSegNat).1 ≤
        (seedBounds unitSegNat unitSegNat unitSegNat).2 := by decide
    rw [dite_eq_left_of_eq_true (eq_true hsb)]
    have hov : decide (overlaps ⟨(seedBounds unitSegNat unitSegNat unitSegNat).1,
        (seedBounds unitSegNat unitSegNat unitSegNat).2, hsb⟩ unitSegNat.range) = true := by
      simp [overlaps, seedBounds, unitSegNat, Seg.ofBounds]
    have hno : decide (overlaps ⟨(seedBounds unitSegNat unitSegNat unitSegNat).1,
        (seedBounds unitSegNat unitSegNat unitSegNat).2, hsb⟩ gapUpSegNat.range) = false := by
      simp [overlaps, seedBounds, unitSegNat, gapUpSegNat, Seg.ofBounds]
    rw [takeWhile_append_of_all_false_head (fun s : Seg Nat =>
        decide (overlaps ⟨(seedBounds unitSegNat unitSegNat unitSegNat).1,
          (seedBounds unitSegNat unitSegNat unitSegNat).2, hsb⟩ s.range))
      unitSegNat gapUpSegNat hov hno _ k, List.length_replicate]
    omega

private theorem window?_replicate_unit (n : Nat) (hn : 3 ≤ n) :
    ∃ z : Center Nat,
      Center.window? (List.replicate n unitSegNat) 0 n = some z ∧
      z.start = 0 ∧ z.stop = n ∧ z.core = ⟨0, 1, by decide⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hex : (List.replicate (k + 3) unitSegNat).extract 0 (k + 3) =
      unitSegNat :: unitSegNat :: unitSegNat :: List.replicate k unitSegNat := by
    simp [List.extract, List.replicate_succ]
  have hsb : (seedBounds unitSegNat unitSegNat unitSegNat).1 ≤
      (seedBounds unitSegNat unitSegNat unitSegNat).2 := by decide
  have hext : ∀ s ∈ List.replicate k unitSegNat,
      overlaps ⟨(seedBounds unitSegNat unitSegNat unitSegNat).1,
        (seedBounds unitSegNat unitSegNat unitSegNat).2, hsb⟩ s.range := by
    intro s hs
    have rfls := List.eq_of_mem_replicate hs
    subst rfls
    simp [overlaps, seedBounds, unitSegNat, Seg.ofBounds]
  refine ⟨⟨0, unitSegNat, unitSegNat, unitSegNat, List.replicate k unitSegNat, hsb, hext⟩,
    ?_, rfl, ?_, ?_⟩
  · unfold Center.window?
    simp only [List.length_replicate, Nat.lt_irrefl, ↓reduceIte, hex,
      dite_eq_left_of_eq_true (eq_true hsb), dite_eq_left_of_eq_true (eq_true hext)]
  · simp only [Center.stop, Center.cover, List.length_cons, List.length_replicate]; omega
  · simp [Center.core, seedBounds, unitSegNat, Seg.ofBounds]

private theorem firstSeedFrom_gapBreakSeq (m : Nat) (hm : 3 ≤ m) :
    firstSeedFrom (gapBreakSeq m) 0 = some 0 := by
  have hlen : (gapBreakSeq m).length = m + 2 := by simp [gapBreakSeq]
  have hwin : (Center.window? (gapBreakSeq m) 0 3).isSome = true := by
    have hpre : List.replicate 3 unitSegNat <+: gapBreakSeq m := by
      unfold gapBreakSeq
      obtain ⟨k, rfl⟩ : ∃ k, m = 3 + k := ⟨m - 3, by omega⟩
      rw [List.replicate_add, List.append_assoc]
      exact List.prefix_append _ _
    rw [Chan.Proofs.InterfaceLaws.window?_prefix hpre (by simp)]
    obtain ⟨z, hz, _⟩ := window?_replicate_unit 3 (Nat.le_refl 3)
    rw [hz]
    rfl
  unfold firstSeedFrom
  rw [hlen, Nat.sub_zero]
  have hrange : (List.range (m + 2)).map (0 + ·) = 0 :: (List.range (m + 1)).map (fun x => x + 1) := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp [Function.comp_def]
  rw [hrange, List.find?_cons, hwin]

private theorem firstBreakOrExpand?_gapBreakSeq_take_le (m t : Nat) (hm : 3 ≤ m) (ht : t ≤ m + 1) :
    firstBreakOrExpand? ((gapBreakSeq m).take t) 0 false = none := by
  by_cases ht3 : t < 3
  · unfold firstBreakOrExpand?
    have hlen : ((gapBreakSeq m).take t).length < 3 := by
      simp [gapBreakSeq]; omega
    have hnone : Center.window? ((gapBreakSeq m).take t) 0 (0 + extRun ((gapBreakSeq m).take t) 0) = none := by
      unfold Center.window?
      split
      · rfl
      · cases hex : ((gapBreakSeq m).take t).extract 0 (0 + extRun ((gapBreakSeq m).take t) 0) with
        | nil => rfl
        | cons a r1 =>
          cases r1 with
          | nil => rfl
          | cons b r2 =>
            cases r2 with
            | nil => rfl
            | cons c r3 =>
              have hlen_ex : (((gapBreakSeq m).take t).extract 0 (0 + extRun ((gapBreakSeq m).take t) 0)).length ≤
                  ((gapBreakSeq m).take t).length := by
                simp only [List.extract, List.length_take, List.length_drop]; omega
              rw [hex] at hlen_ex
              simp at hlen_ex
              omega
    rw [hnone]
    rfl
  · have ht3' : 3 ≤ t := by omega
    by_cases htm : t ≤ m
    · have hextr : extRun ((gapBreakSeq m).take t) 0 = t := by
        rw [extRun_gapBreakSeq_take m t hm ht3', Nat.min_eq_left htm]
      have htake : (gapBreakSeq m).take t = List.replicate t unitSegNat := by
        unfold gapBreakSeq
        rw [List.take_append_of_le_length (by simp [htm]), List.take_replicate, Nat.min_eq_left htm]
      unfold firstBreakOrExpand?
      rw [hextr, Nat.zero_add, htake]
      obtain ⟨z, hz, _, hstop, _⟩ := window?_replicate_unit t ht3'
      rw [hz]
      dsimp only [bind, Option.bind]
      rw [hstop, List.getElem?_eq_none (by simp)]
    · have hteq : t = m + 1 := by omega
      subst hteq
      have hextr : extRun ((gapBreakSeq m).take (m + 1)) 0 = m := by
        rw [extRun_gapBreakSeq_take m (m + 1) hm ht3', Nat.min_eq_right (by omega)]
      have htake : (gapBreakSeq m).take (m + 1) = List.replicate m unitSegNat ++ [gapUpSegNat] := by
        unfold gapBreakSeq
        rw [List.take_append, List.take_replicate, Nat.min_eq_right (by omega), List.length_replicate]
        have h1 : m + 1 - m = 1 := by omega
        rw [h1]
        rfl
      unfold firstBreakOrExpand?
      rw [hextr, Nat.zero_add, htake]
      have hpre : List.replicate m unitSegNat <+: List.replicate m unitSegNat ++ [gapUpSegNat] :=
        List.prefix_append _ _
      rw [Chan.Proofs.InterfaceLaws.window?_prefix hpre (by simp)]
      obtain ⟨z, hz, _, hstop, hcore⟩ := window?_replicate_unit m hm
      rw [hz]
      dsimp only [bind, Option.bind]
      have hgetm : (List.replicate m unitSegNat ++ [gapUpSegNat])[m]? = some gapUpSegNat := by
        rw [List.getElem?_append_right (by simp)]
        simp
      rw [hstop, hgetm]
      dsimp only
      have hnoext : ¬ z.extendsWith gapUpSegNat := by
        unfold Center.extendsWith
        rw [hcore]
        decide
      simp only [decide_eq_false hnoext, Bool.false_eq_true, ↓reduceIte]
      have hlen_l : (List.replicate m unitSegNat ++ [gapUpSegNat]).length = m + 1 := by simp
      rw [hlen_l]
      have hsub : m + 1 - (m - 1) = 2 := by omega
      rw [hsub]
      have hm1 : m - 1 + 1 = m := by omega
      have hrange2 : (List.range 2).map (m - 1 + ·) = [m - 1, m] := by
        simp [List.range_succ, hm1]
      rw [hrange2, List.findSome?_cons, List.findSome?_cons, List.findSome?_nil]
      have hget_m1 : (List.replicate m unitSegNat ++ [gapUpSegNat])[m - 1]? = some unitSegNat := by
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
        simp [show m - 1 < m by omega]
      have hget_mp1 : (List.replicate m unitSegNat ++ [gapUpSegNat])[m + 1]? = none := by
        rw [List.getElem?_eq_none (by simp)]
      rw [hget_m1, hm1, hgetm, hget_mp1]
      dsimp only
      have hflip : gapUpSegNat.dir.flip = .down := by decide
      have hncross : decide (unitSegNat.range.lo < z.core.lo) = false := by
        simp [hcore, unitSegNat, Seg.ofBounds]
      have hsh_m1 : z.thirdShapeAt .down (List.replicate m unitSegNat ++ [gapUpSegNat]) (m - 1) = false := by
        unfold Center.thirdShapeAt
        rw [hget_m1, hm1, hgetm]
        have hnsell : ¬ z.thirdSellEvent unitSegNat gapUpSegNat := by
          unfold Center.thirdSellEvent
          simp [hcore, unitSegNat, Seg.ofBounds]
        simp [hnsell]
      have hsh_m : z.thirdShapeAt .down (List.replicate m unitSegNat ++ [gapUpSegNat]) m = false := by
        unfold Center.thirdShapeAt
        rw [hgetm, hget_mp1]
        simp
      have hnth : z.thirdAt .down (List.replicate m unitSegNat ++ [gapUpSegNat]) (m - 1) = false := by
        unfold Center.thirdAt Center.firstShapeIndex?
        rw [hstop]
        simp [hsh_m1, hsh_m]
      simp [hflip, hncross, hnth]

private theorem firstBreakOrExpand?_gapBreakSeq_full (m : Nat) (hm : 3 ≤ m) :
    ∃ b : Bool, firstBreakOrExpand? (gapBreakSeq m) 0 false = some (m, b) := by
  have hextr : extRun (gapBreakSeq m) 0 = m := by
    have htake : (gapBreakSeq m).take (m + 2) = gapBreakSeq m :=
      List.take_of_length_le (by simp [gapBreakSeq])
    have h := extRun_gapBreakSeq_take m (m + 2) hm (by omega)
    rw [htake] at h
    omega
  unfold firstBreakOrExpand?
  rw [hextr, Nat.zero_add]
  have hpre : List.replicate m unitSegNat <+: gapBreakSeq m := List.prefix_append _ _
  rw [Chan.Proofs.InterfaceLaws.window?_prefix hpre (by simp)]
  obtain ⟨z, hz, hstart, hstop, hcore⟩ := window?_replicate_unit m hm
  rw [hz]
  dsimp only [bind, Option.bind]
  have hgetm : (gapBreakSeq m)[m]? = some gapUpSegNat := by
    unfold gapBreakSeq
    rw [List.getElem?_append_right (by simp)]
    simp
  have hget_m1 : (gapBreakSeq m)[m - 1]? = some unitSegNat := by
    unfold gapBreakSeq
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
    simp [show m - 1 < m by omega]
  have hget_mp1 : (gapBreakSeq m)[m + 1]? = some gapBackSegNat := by
    unfold gapBreakSeq
    rw [List.getElem?_append_right (by simp)]
    have h1 : m + 1 - m = 1 := by omega
    simp [h1]
  rw [hstop, hgetm]
  dsimp only
  have hnoext : ¬ z.extendsWith gapUpSegNat := by
    unfold Center.extendsWith
    rw [hcore]
    decide
  simp only [decide_eq_false hnoext, Bool.false_eq_true, ↓reduceIte]
  have hlen_l : (gapBreakSeq m).length = m + 2 := by simp [gapBreakSeq]
  rw [hlen_l]
  have hsub : m + 2 - (m - 1) = 3 := by omega
  rw [hsub]
  have hm1 : m - 1 + 1 = m := by omega
  have hrange3 : (List.range 3).map (m - 1 + ·) = [m - 1, m, m + 1] := by
    simp [List.range_succ]; omega
  rw [hrange3, List.findSome?_cons, List.findSome?_cons]
  rw [hget_m1, hm1, hgetm, hget_mp1]
  dsimp only
  have hflip1 : gapUpSegNat.dir.flip = .down := by decide
  have hncross1 : decide (unitSegNat.range.lo < z.core.lo) = false := by
    simp [hcore, unitSegNat, Seg.ofBounds]
  have hsh1_m1 : z.thirdShapeAt .down (gapBreakSeq m) (m - 1) = false := by
    unfold Center.thirdShapeAt
    rw [hget_m1, hm1, hgetm]
    have hnsell : ¬ z.thirdSellEvent unitSegNat gapUpSegNat := by
      unfold Center.thirdSellEvent
      simp [hcore, unitSegNat, Seg.ofBounds]
    simp [hnsell]
  have hsh1_m : z.thirdShapeAt .down (gapBreakSeq m) m = false := by
    unfold Center.thirdShapeAt
    rw [hgetm, hget_mp1]
    have hnsell : ¬ z.thirdSellEvent gapUpSegNat gapBackSegNat := by
      unfold Center.thirdSellEvent
      simp [hcore, gapUpSegNat, Seg.ofBounds]
    simp [hnsell]
  have hnth1 : z.thirdAt .down (gapBreakSeq m) (m - 1) = false := by
    unfold Center.thirdAt Center.firstShapeIndex?
    rw [hstop]
    simp [hsh1_m1, hsh1_m]
  have hflip2 : gapBackSegNat.dir.flip = .up := by decide
  have hlu2 : z.leavesUp gapUpSegNat := by
    unfold Center.leavesUp strictAbove
    simp [hcore, gapUpSegNat, Seg.ofBounds]
  have hgap2 : decide (z.leavesUp gapUpSegNat) = true := decide_eq_true hlu2
  have hex_z : (gapBreakSeq m).extract z.start z.stop = z.cover := by
    rw [hstart, hstop, Chan.Proofs.InterfaceLaws.extract_prefix hpre (by simp)]
    have hwin_cov : ∀ {xs : List (Seg Nat)} {i j : Nat} {c : Center Nat},
        Center.window? xs i j = some c → xs.extract i j = c.cover := by
      intro xs i j c hwc
      unfold Center.window? at hwc
      split at hwc
      · simp at hwc
      · cases hex0 : xs.extract i j with
        | nil => simp [hex0] at hwc
        | cons a r1 =>
          cases r1 with
          | nil => simp [hex0] at hwc
          | cons b r2 =>
            cases r2 with
            | nil => simp [hex0] at hwc
            | cons d tail =>
              simp only [hex0] at hwc
              split at hwc
              · split at hwc
                · simp at hwc; subst hwc; rfl
                · simp at hwc
              · simp at hwc
    exact hwin_cov hz
  have hshape_m1 : z.thirdShapeAt .up (gapBreakSeq m) (m - 1) = false := by
    unfold Center.thirdShapeAt
    rw [hget_m1, hm1, hgetm]
    have hnbuy : ¬ z.thirdBuyEvent unitSegNat gapUpSegNat := by
      unfold Center.thirdBuyEvent
      simp [hcore, unitSegNat, Seg.ofBounds]
    simp [hnbuy]
  have hshape_m : z.thirdShapeAt .up (gapBreakSeq m) m = true := by
    unfold Center.thirdShapeAt
    rw [hex_z, hgetm, hget_mp1, hstop]
    have hbuy : z.thirdBuyEvent gapUpSegNat gapBackSegNat := by
      unfold Center.thirdBuyEvent Center.leavesUp strictAbove
      simp [hcore, gapUpSegNat, gapBackSegNat, Seg.ofBounds]
    simp [hbuy, hlu2]
  have hth2 : z.thirdAt .up (gapBreakSeq m) m = true := by
    unfold Center.thirdAt Center.firstShapeIndex?
    rw [hstart, hstop]
    simp [hm, hshape_m1, hshape_m]
  simp [hflip1, hncross1, hnth1, hflip2, hgap2, hth2]

private theorem mem_ends_nocap_gapBreakSeq (m : Nat) (hm : 3 ≤ m) :
    (m, 0) ∈ noCapRule.ends 0 (gapBreakSeq m) [] 0 := by
  have honline : ∃ b : Bool, firstOnlineBreakOrExpand? (gapBreakSeq m) 0 false = some (m, b) := by
    unfold firstOnlineBreakOrExpand?
    have hlen : (gapBreakSeq m).length = m + 2 := by simp [gapBreakSeq]
    rw [hlen, List.range_succ, List.findSome?_append, List.findSome?_singleton]
    have hprev : (List.range (m + 2)).findSome?
        (fun t => firstBreakOrExpand? ((gapBreakSeq m).take t) 0 false) = none := by
      rw [List.findSome?_eq_none_iff]
      intro t ht
      have hlt := List.mem_range.mp ht
      exact firstBreakOrExpand?_gapBreakSeq_take_le m t hm (by omega)
    rw [hprev]
    have htake : (gapBreakSeq m).take (m + 2) = gapBreakSeq m :=
      List.take_of_length_le (by simp [gapBreakSeq])
    rw [htake]
    obtain ⟨b, hb⟩ := firstBreakOrExpand?_gapBreakSeq_full m hm
    exact ⟨b, by simp [hb]⟩
  have hcomp : completesUncapped (gapBreakSeq m) 0 m = true := by
    unfold completesUncapped
    rw [firstSeedFrom_gapBreakSeq m hm]
    obtain ⟨b, hb⟩ := honline
    simp [hb]
  have hrank : noCapRule.rank 0 (gapBreakSeq m) [] 0 m = some 0 := by
    simp [noCapRule, hcomp]
  exact ranked_mem noCapRule (by omega) (by simp [gapBreakSeq]) hrank

private theorem carryBounded_nocap_gapBreakSeq_false (bound : Nat) :
    CarryBounded noCapRule bound 0 (gapBreakSeq (bound + 3)) [] 0 = false := by
  let m := bound + 3
  have hm : 3 ≤ m := by omega
  have hmem := mem_ends_nocap_gapBreakSeq m hm
  by_contra hne
  have htrue : CarryBounded noCapRule bound 0 (gapBreakSeq m) [] 0 = true := by
    cases hc : CarryBounded noCapRule bound 0 (gapBreakSeq m) [] 0 with
    | true => rfl
    | false => exact absurd hc hne
  unfold CarryBounded at htrue
  have hall := List.all_eq_true.mp htrue (m, 0) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  have hblk := hall.2
  unfold blockExtWithin at hblk
  have hex : (gapBreakSeq m).extract 0 m = List.replicate m unitSegNat := by
    unfold gapBreakSeq
    simp [List.extract]
  rw [hex, List.length_replicate] at hblk
  have h0 := List.all_eq_true.mp hblk 0 (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at h0
  rw [extRun_replicate_unit m hm] at h0
  omega

private theorem window?_info {P : Type u} [LinearOrder P] {xs : List (Seg P)} {i j : Nat} {z : Center P}
    (h : Center.window? xs i j = some z) :
    j ≤ xs.length ∧ z.start = i ∧ z.stop = j ∧ xs.extract i j = z.cover := by
  unfold Center.window? at h
  split at h
  · simp at h
  · rename_i hnotgt
    have hjle : j ≤ xs.length := by omega
    cases hex : xs.extract i j with
    | nil => simp [hex] at h
    | cons a r1 =>
      cases r1 with
      | nil => simp [hex] at h
      | cons b r2 =>
        cases r2 with
        | nil => simp [hex] at h
        | cons c tail =>
          simp only [hex] at h
          split at h
          · split at h
            · simp only [Option.some.injEq] at h
              subst h
              have hlen_ex : (xs.extract i j).length = j - i := by
                simp only [List.extract, List.length_take, List.length_drop]
                omega
              have hcov_len : (a :: b :: c :: tail).length = j - i := by
                rw [← hex, hlen_ex]
              have hij : i + 3 ≤ j := by
                simp only [List.length_cons] at hcov_len
                omega
              refine ⟨hjle, rfl, ?_, rfl⟩
              simp only [Center.stop, Center.cover]
              rw [hcov_len]
              omega
            · simp at h
          · simp at h

private theorem takeWhile_eq_self_of_all {α : Type*} (p : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = true) → l.takeWhile p = l
  | [], _ => rfl
  | x :: xs, hall => by
    have hx : p x = true := hall x List.mem_cons_self
    simp only [List.takeWhile_cons, hx, ↓reduceIte]
    rw [takeWhile_eq_self_of_all p xs (fun y hy => hall y (List.mem_cons_of_mem x hy))]

private theorem firstOnlineBreakOrExpand?_none_of_all_extend {P : Type} [LinearOrder P]
    {xs : List (Seg P)} {seed : Nat} {z : Center P}
    (hz : Center.window? xs seed (seed + 3) = some z)
    (hext : ∀ s ∈ xs.drop seed, z.extendsWith s) (req : Bool) :
    firstOnlineBreakOrExpand? xs seed req = none := by
  unfold firstOnlineBreakOrExpand?
  rw [List.findSome?_eq_none_iff]
  intro t ht
  have ht_le : t ≤ xs.length := by
    have := List.mem_range.mp ht
    omega
  let ys := xs.take t
  have hys_len : ys.length = t := by simp [ys, ht_le]
  by_cases hlt : t < seed + 3
  · unfold firstBreakOrExpand?
    have hwn : Center.window? ys seed (seed + extRun ys seed) = none := by
      cases hw : Center.window? ys seed (seed + extRun ys seed) with
      | none => rfl
      | some z' =>
        have ⟨_, _, _, hcov⟩ := window?_info hw
        have hlen_cov : (ys.extract seed (seed + extRun ys seed)).length ≥ 3 := by
          rw [hcov]; simp [Center.cover]
        have hlen_ex : (ys.extract seed (seed + extRun ys seed)).length ≤ ys.length - seed := by
          simp only [List.extract, List.length_take, List.length_drop, Nat.min_le_right]
        omega
    rw [hwn]
    rfl
  · have hge : seed + 3 ≤ t := by omega
    have hpre : ys <+: xs := List.take_prefix t xs
    have hwin3 : Center.window? ys seed (seed + 3) = some z := by
      have h := Chan.Proofs.InterfaceLaws.window?_prefix hpre (i := seed) (j := seed + 3)
        (by rw [hys_len]; exact hge)
      rw [h] at hz
      exact hz
    have ⟨_, _, _, hcov3⟩ := window?_info hwin3
    have hdrop_eq : ys.drop seed = z.a :: z.b :: z.c :: (ys.drop (seed + 3)) := by
      have htake3 : (ys.drop seed).take 3 = ys.extract seed (seed + 3) := by
        simp [List.extract]
      have hmore : z.more = [] := by
        have hlen3 : (ys.extract seed (seed + 3)).length = 3 := by
          simp only [List.extract, List.length_take, List.length_drop, hys_len]; omega
        rw [hcov3] at hlen3
        simp only [Center.cover, List.length_cons] at hlen3
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hcov3' : ys.extract seed (seed + 3) = [z.a, z.b, z.c] := by
        rw [hcov3]; simp [Center.cover, hmore]
      have hsplit := (List.take_append_drop 3 (ys.drop seed)).symm
      rw [htake3, hcov3', List.drop_drop] at hsplit
      simpa using hsplit
    have hext_ys : ∀ s ∈ ys.drop (seed + 3), z.extendsWith s := by
      intro s hs
      have hs1 : s ∈ ys.drop seed := by
        rw [hdrop_eq]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs))
      have hsub : ys.drop seed <+: xs.drop seed := by
        obtain ⟨rest, hrest⟩ := hpre
        rw [← hrest]
        by_cases hsle : seed ≤ ys.length
        · rw [List.drop_append_of_le_length hsle]
          exact List.prefix_append _ _
        · omega
      exact hext s (List.IsPrefix.subset hsub hs1)
    have hextr : extRun ys seed = ys.length - seed := by
      unfold extRun
      rw [hdrop_eq]
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true z.seed)]
      have htw : (ys.drop (seed + 3)).takeWhile
          (fun s => decide (overlaps ⟨(seedBounds z.a z.b z.c).1, (seedBounds z.a z.b z.c).2, z.seed⟩ s.range)) =
          ys.drop (seed + 3) := by
        apply takeWhile_eq_self_of_all
        intro s hs
        exact decide_eq_true (hext_ys s hs)
      rw [htw, List.length_drop]
      omega
    unfold firstBreakOrExpand?
    rw [hextr]
    have hsum : seed + (ys.length - seed) = ys.length := by omega
    rw [hsum]
    cases hw : Center.window? ys seed ys.length with
    | none => rfl
    | some z' =>
      have ⟨_, _, hstop, _⟩ := window?_info hw
      dsimp only [bind, Option.bind]
      rw [hstop, List.getElem?_eq_none (Nat.le_refl _)]

private theorem idxOf_range_eq (n : Nat) : ∀ x : Nat, x < n → (List.range n).idxOf x = x := by
  induction n with
  | zero => intro x hx; omega
  | succ k ih =>
    intro x hx
    rw [List.range_succ, List.idxOf_append]
    by_cases hxk : x < k
    · have hmem : x ∈ List.range k := List.mem_range.mpr hxk
      simp [hmem, ih x hxk]
    · have hxeq : x = k := by omega
      subst hxeq
      have hnmem : x ∉ List.range x := by simp
      simp [hnmem]

private theorem validDecomp_cuts_nil_of_ends_nil {P : Type u} [LinearOrder P]
    {r : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
    (h : r.ends 0 base.items [] 0 = [])
    (t : LevelTower r dir base) (hv : ValidDecomp t = true) :
    t.cuts = [] := by
  unfold LevelTower.cuts
  cases hrows : t.partition.rows with
  | nil => rfl
  | cons row rs =>
    exfalso
    have hreal := t.realized
    rw [hrows] at hreal
    simp only [List.map_cons, realize] at hreal
    cases hasc : (Stage.bottom base).ascend dir row.marks with
    | none => simp [hasc] at hreal
    | some pair =>
      rcases pair with ⟨cuts0, upper⟩
      rw [hasc] at hreal
      dsimp only [bind, Option.bind] at hreal
      cases hrem : realize dir upper (rs.map CutChain.marks) with
      | none => simp [hrem] at hreal
      | some rem =>
        rcases rem with ⟨levels, top⟩
        have hstages : t.stages? = some (((Stage.bottom base, cuts0) :: levels), top) := by
          unfold LevelTower.stages? LevelTower.cuts
          rw [hrows]
          simp [realize, hasc, hrem]
        unfold ValidDecomp at hv
        rw [hstages] at hv
        simp only [List.zipIdx_cons, Nat.zero_add, List.all_cons, Bool.and_eq_true] at hv
        have hv0 := hv.1
        unfold Stage.ascend at hasc
        split at hasc
        · simp at hasc
        · rename_i hcond
          simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
          have hlen2 : 2 ≤ row.marks.length := by omega
          have hcuts0 : cuts0 = row.marks.map (fun j => (Stage.bottom base).raw.idxOf j) := by
            dsimp only [bind, Option.bind] at hasc
            cases hmap : ((row.marks.map (fun j => (Stage.bottom base).raw.idxOf j)).zip
                ((row.marks.map (fun j => (Stage.bottom base).raw.idxOf j)).tail)).mapM
                (fun p => BlockRule.coarsen (Stage.bottom base).items p.1 p.2 dir) with
            | none => simp [hmap] at hasc
            | some blocks =>
              rw [hmap] at hasc
              simp only [Option.some.injEq, Prod.mk.injEq] at hasc
              exact hasc.1.symm
          cases hm : row.marks with
          | nil => simp [hm] at hlen2
          | cons a rest1 =>
            cases rest1 with
            | nil => simp [hm] at hlen2
            | cons b rest2 =>
              have hanch : row.anchoredZero := t.anchored row (by rw [hrows]; exact List.mem_cons_self)
              unfold CutChain.anchoredZero at hanch
              rw [hm] at hanch
              simp only [List.head?_cons, Option.some.injEq] at hanch
              subst hanch
              have hinc := row.increasing
              rw [hm] at hinc
              have h0ltb : 0 < b := (List.isChain_cons_cons.mp hinc).1
              have hb_le : b ≤ base.items.length :=
                row.bounded b (by rw [hm]; exact List.mem_cons_of_mem 0 List.mem_cons_self)
              have hidx0 : (Stage.bottom base).raw.idxOf 0 = 0 :=
                idxOf_range_eq (base.items.length + 1) 0 (by omega)
              have hidxb : (Stage.bottom base).raw.idxOf b = b :=
                idxOf_range_eq (base.items.length + 1) b (by omega)
              rw [hcuts0, hm, List.map_cons, List.map_cons, hidx0, hidxb] at hv0
              simp only [List.tail_cons, List.zip_cons_cons, List.zipIdx_cons, List.all_cons,
                List.take_zero, List.reverse_nil, Bool.and_eq_true, Stage.bottom] at hv0
              have hrank_some := hv0.1
              cases hr : r.rank 0 base.items [] 0 b with
              | none => simp [hr] at hrank_some
              | some sc =>
                have hmem := ranked_mem r h0ltb hb_le hr
                rw [h] at hmem
                simp at hmem

private theorem emptyTower_legacy_unique {P : Type u} [LinearOrder P]
    {r : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
    (h : ∀ i, r.ends 0 base.items [] i = []) :
    ∃ a : LegacyAllStartsDecomp r dir base,
      a.val.cuts = [] ∧ ∀ b : LegacyAllStartsDecomp r dir base, b.val.cuts = [] := by
  let a := emptyTower r dir base
  have hv : ValidDecomp a = true := validDecomp_emptyTower r dir base
  have hl : IsLegacyAllStartsCanonical a = true := by
    simp [a, emptyTower, IsLegacyAllStartsCanonical, LevelTower.stages?, LevelTower.cuts,
      realize, Stage.bottom, h]
  refine ⟨⟨a, hv, hl⟩, rfl, fun b => ?_⟩
  exact legacy_sameCuts_of_local b ⟨a, hv, hl⟩

private theorem thirdAt_start_add_three_le {P : Type u} [LinearOrder P]
    {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat}
    (h : z.thirdAt d xs k = true) : z.start + 3 ≤ k := by
  unfold Center.thirdAt at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem firstBreakOrExpand?_some_k_bounds {P : Type} [LinearOrder P]
    {xs : List (Seg P)} {seed : Nat} {req : Bool} {cutEnd : Nat} {flag : Bool}
    (h : firstBreakOrExpand? xs seed req = some (cutEnd, flag)) :
    ∃ (z : Center P) (k : Nat),
      Center.window? xs seed (seed + extRun xs seed) = some z ∧
      (∃ next, xs[z.stop]? = some next ∧ ¬ z.extendsWith next) ∧
      z.start + 3 ≤ k ∧ k + 1 < xs.length ∧
      (∃ leave back, xs[k]? = some leave ∧ xs[k + 1]? = some back ∧
        ((z.thirdAt back.dir.flip xs k = true ∧
          cutEnd = (if (match back.dir.flip with
            | .up => decide (z.leavesUp leave)
            | .down => decide (z.leavesDown leave)) then k else k + 1)) ∨
         (!req = true ∧ k ≤ z.stop ∧ z.start + 3 ≤ k ∧ hasExpansionAfter xs z k = true))) := by
  unfold firstBreakOrExpand? at h
  cases hw : Center.window? xs seed (seed + extRun xs seed) with
  | none => rw [hw] at h; simp at h
  | some z =>
    rw [hw] at h
    dsimp only [bind, Option.bind] at h
    cases hnext : xs[z.stop]? with
    | none => rw [hnext] at h; simp at h
    | some next =>
      rw [hnext] at h
      dsimp only at h
      by_cases hext : z.extendsWith next
      · simp [hext] at h
      · simp only [decide_eq_false hext, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨k, _, hk⟩ := List.exists_of_findSome?_eq_some h
        cases hlv : xs[k]? with
        | none => rw [hlv] at hk; simp at hk
        | some leave =>
          cases hbk : xs[k + 1]? with
          | none => rw [hlv, hbk] at hk; simp at hk
          | some back =>
            have hk1 : k + 1 < xs.length := (List.getElem?_eq_some_iff.mp hbk).1
            rw [hlv, hbk] at hk
            dsimp only [bind, Option.bind] at hk
            by_cases hth : z.thirdAt back.dir.flip xs k = true
            · simp only [hth, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hk
              refine ⟨z, k, rfl, ⟨next, hnext, hext⟩, thirdAt_start_add_three_le hth, hk1,
                leave, back, hlv, hbk, Or.inl ⟨hth, ?_⟩⟩
              cases hf : back.dir.flip <;> rw [hf] at hk <;> exact hk.1.symm
            · simp only [hth, Bool.false_eq_true, ↓reduceIte] at hk
              by_cases hcond : (!req && decide (k ≤ z.stop) && decide (z.start + 3 ≤ k) &&
                  (match back.dir.flip with
                    | .up => (decide (z.core.hi < leave.range.hi), decide (z.leavesUp leave))
                    | .down => (decide (leave.range.lo < z.core.lo), decide (z.leavesDown leave))).1 &&
                  hasExpansionAfter xs z k) = true
              · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                rcases hcond with ⟨⟨⟨⟨hreq, hkle⟩, hk3⟩, _⟩, hexp⟩
                refine ⟨z, k, rfl, ⟨next, hnext, hext⟩, hk3, hk1,
                  leave, back, hlv, hbk, Or.inr ⟨hreq, hkle, hk3, hexp⟩⟩
              · cases hf : back.dir.flip <;> rw [hf] at hk hcond <;> simp [hcond] at hk

private theorem nocap_rank_none_of_len_le_4 {A : Type} [LinearOrder A]
    {xs : List (Seg A)} (hlen : xs.length ≤ 4) (k : Nat) (past : List Nat) (i j : Nat) :
    noCapRule.rank k xs past i j = none := by
  simp only [noCapRule]
  suffices h : completesUncapped xs i j = false by simp [h]
  unfold completesUncapped
  cases hfs : firstSeedFrom xs i with
  | none => rfl
  | some seed =>
    dsimp only
    suffices hon : firstOnlineBreakOrExpand? xs seed false = none by simp [hon]
    unfold firstOnlineBreakOrExpand?
    rw [List.findSome?_eq_none_iff]
    intro t _
    cases hfb : firstBreakOrExpand? (xs.take t) seed false with
    | none => rfl
    | some pair =>
      exfalso
      obtain ⟨z, k', _, _, hk3, hk1, _⟩ := firstBreakOrExpand?_some_k_bounds hfb
      have hlen_t : (xs.take t).length ≤ 4 := by
        simp only [List.length_take]; omega
      omega

private theorem ends_eq_nil_of_rank_none {P : Type u} [LinearOrder P]
    {r : BlockRule.{u}} {k : Nat} {xs : List (Seg P)} {past : List Nat} {i : Nat}
    (h : ∀ j, r.rank k xs past i j = none) : r.ends k xs past i = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro ⟨j, sc⟩ hm
  have hr := (mem_ends r k xs hm).2.2
  rw [h j] at hr
  simp at hr

private theorem ends_eq_singleton_of_unique_rank {P : Type u} [LinearOrder P]
    {r : BlockRule.{u}} {k : Nat} {xs : List (Seg P)} {past : List Nat} {i j sc : Nat}
    (hij : i < j) (hj : j ≤ xs.length)
    (hr : r.rank k xs past i j = some sc)
    (huniq : ∀ j', i < j' → j' ≤ xs.length → r.rank k xs past i j' ≠ none → j' = j) :
    r.ends k xs past i = [(j, sc)] := by
  unfold BlockRule.ends
  have hmem : (j, sc) ∈ (List.range (xs.length + 1)).filterMap
      (fun j' => if i < j' then (r.rank k xs past i j').map (fun score => (j', score)) else none) :=
    ranked_mem r hij hj hr
  have hall : ∀ p ∈ (List.range (xs.length + 1)).filterMap
      (fun j' => if i < j' then (r.rank k xs past i j').map (fun score => (j', score)) else none),
      p = (j, sc) := by
    intro ⟨j', sc'⟩ hp
    have ⟨h1, h2, h3⟩ := mem_ends r k xs hp
    have heq : j' = j := huniq j' h1 h2 (by simp [h3])
    subst heq
    rw [hr] at h3
    simp only [Option.some.injEq] at h3
    subst h3
    rfl
  have hnodup : ((List.range (xs.length + 1)).filterMap
      (fun j' => if i < j' then (r.rank k xs past i j').map (fun score => (j', score)) else none)).Nodup := by
    have hnd_r : (List.range (xs.length + 1)).Nodup := List.nodup_range
    have hnd_fm : ∀ (l : List Nat), l.Nodup →
        (l.filterMap fun j' => if i < j' then (r.rank k xs past i j').map (fun score => (j', score)) else none).Nodup := by
      intro l
      induction l with
      | nil => intro _; exact List.nodup_nil
      | cons a as ih =>
        intro hnd
        obtain ⟨hnotmem, hnd_as⟩ := List.nodup_cons.mp hnd
        rw [List.filterMap_cons]
        split
        · exact ih hnd_as
        · rename_i p hp
          apply List.nodup_cons.mpr
          refine ⟨?_, ih hnd_as⟩
          intro hpmem
          obtain ⟨b, hb, hbp⟩ := List.mem_filterMap.mp hpmem
          have hpa : p.1 = a := by
            split at hp
            · cases hra : r.rank k xs past i a with
              | none => simp [hra] at hp
              | some v => simp [hra] at hp; subst hp; rfl
            · simp at hp
          have hpb : p.1 = b := by
            split at hbp
            · cases hrb : r.rank k xs past i b with
              | none => simp [hrb] at hbp
              | some v => simp [hrb] at hbp; subst hbp; rfl
            · simp at hbp
          have hab : a = b := hpa.symm.trans hpb
          subst hab
          exact hnotmem hb
    exact hnd_fm _ hnd_r
  cases hes : (List.range (xs.length + 1)).filterMap
      (fun j' => if i < j' then (r.rank k xs past i j').map (fun score => (j', score)) else none) with
  | nil => rw [hes] at hmem; simp at hmem
  | cons x rest =>
    have hx : x = (j, sc) := hall x (by rw [hes]; exact List.mem_cons_self)
    subst hx
    cases rest with
    | nil => rfl
    | cons y ys =>
      rw [hes] at hnodup
      have hy : y = (j, sc) := hall y (by rw [hes]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      subst hy
      have hnot := (List.nodup_cons.mp hnodup).1
      exact absurd List.mem_cons_self hnot

private theorem single_row_localCanonical_cuts {P : Type u} [LinearOrder P]
    {r : BlockRule.{u}} {dir : CoarseDirPolicy} {base : AltSeq P}
    {j sc : Nat} (hj0 : 0 < j) (hjlen : j ≤ base.items.length)
    (h0 : r.ends 0 base.items [] 0 = [(j, sc)])
    (hj : r.ends 0 base.items [0] j = [])
    (htop : ∀ s : Seg P, r.ends 1 [s] [] 0 = [])
    (t : LocalCanonicalDecomp r dir base) :
    t.val.cuts = [[0, j]] := by
  obtain ⟨seg0, hseg0⟩ := coarsen_exists base.items dir hj0 hjlen
  let row : CutChain base.items.length :=
    ⟨[0, j], by simp, List.isChain_cons_cons.mpr ⟨hj0, List.isChain_singleton _⟩, by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact Nat.zero_le _
      · exact hjlen⟩
  have hidx0 : (Stage.bottom base).raw.idxOf 0 = 0 :=
    idxOf_range_eq (base.items.length + 1) 0 (by omega)
  have hidxj : (Stage.bottom base).raw.idxOf j = j :=
    idxOf_range_eq (base.items.length + 1) j (by omega)
  have hcontains : ([0, j].all fun x => (Stage.bottom base).raw.contains x) = true := by
    simp [Stage.bottom, List.mem_range, Nat.lt_succ_of_le hjlen]
  have hasc : (Stage.bottom base).ascend dir [0, j] = some ([0, j], ⟨[seg0], [0, j]⟩) := by
    unfold Stage.ascend
    have hcond : (decide ([0, j].length < 2) || !([0, j].all fun x => (Stage.bottom base).raw.contains x)) = false := by
      simp only [List.length_cons, List.length_nil, hcontains]
      rfl
    simp only [hcond, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil, hidx0, hidxj,
      List.tail_cons, List.zip_cons_cons, List.zip_nil_right]
    change (List.mapM (fun p => BlockRule.coarsen base.items p.1 p.2 dir) [(0, j)]).bind
      (fun blocks => some ([0, j], Stage.mk blocks [0, j])) = some ([0, j], Stage.mk [seg0] [0, j])
    simp [hseg0]
  have hreal : realize dir (Stage.bottom base) [[0, j]] =
      some ([(Stage.bottom base, [0, j])], ⟨[seg0], [0, j]⟩) := by
    simp [realize, hasc]
  let single : LevelTower r dir base :=
    ⟨⟨[row], by simp⟩, by intro x hx; simp at hx; subst hx; rfl, by simpa [row] using congrArg Option.isSome hreal⟩
  have hrank : r.rank 0 base.items [] 0 j = some sc :=
    (mem_ends r 0 base.items (by rw [h0]; exact List.mem_cons_self)).2.2
  have hpref : r.preferred 0 base.items [] 0 j = true := by
    unfold BlockRule.preferred
    rw [hrank, h0]
    simp [hj0, hjlen]
  have hdet : DeterministicBlocks r 0 base.items [0, j] = true := by
    unfold DeterministicBlocks
    simp [h0, hpref, hj]
  have hcan : IsLocalCanonical single = true := by
    have hst : single.stages? = some ([(Stage.bottom base, [0, j])], ⟨[seg0], [0, j]⟩) := by
      unfold LevelTower.stages? LevelTower.cuts
      simpa [single, row] using hreal
    unfold IsLocalCanonical
    rw [hst]
    simp [Stage.bottom, hdet, htop]
  exact sameCuts_of_localCanonical t.val single t.property.2 hcan

private theorem earlyTimingPullback_false_of_len_le_six {P : Type} [LinearOrder P]
    {xs : List (Seg P)} {seed j : Nat} (hj : j ≤ 6) :
    earlyTimingPullback xs seed j = false := by
  unfold earlyTimingPullback
  rw [List.any_eq_false]
  intro extra _
  cases hw : Center.window? (xs.take j) seed (seed + 3 + extra) with
  | none => simp
  | some z =>
    dsimp only
    have hstart : z.start = seed := (window?_info hw).2.1
    cases hdep : (z.departureIndex? .up (xs.take j) <|> z.departureIndex? .down (xs.take j)) with
    | none => simp
    | some k =>
      have hk3 : z.start + 3 ≤ k := by
        cases hup : z.departureIndex? .up (xs.take j) with
        | some ku =>
          rw [hup] at hdep
          change some ku = some k at hdep
          simp only [Option.some.injEq] at hdep
          subst hdep
          unfold Center.departureIndex? at hup
          exact thirdAt_start_add_three_le (List.find?_some hup)
        | none =>
          rw [hup] at hdep
          change z.departureIndex? .down (xs.take j) = some k at hdep
          unfold Center.departureIndex? at hdep
          exact thirdAt_start_add_three_le (List.find?_some hdep)
      have hfs_none : firstSeedFrom (xs.take j) (k + 1) = none := by
        cases hfs : firstSeedFrom (xs.take j) (k + 1) with
        | none => rfl
        | some n =>
          exfalso
          have hi := Chan.Proofs.InterfaceLaws.firstSeedFrom_info hfs
          cases hwn : Center.window? (xs.take j) n (n + 3) with
          | none => simp [hwn] at hi
          | some zn =>
            have hle := (window?_info hwn).1
            have hlen_t : (xs.take j).length ≤ 6 := by simp only [List.length_take]; omega
            have := hi.1
            omega
      simp [hfs_none]

private theorem carryClass_default_len_le_six {P : Type} [LinearOrder P]
    {xs : List (Seg P)} (hlen : xs.length ≤ 6) (past : List Nat) (i j : Nat) :
    carryClass CarryNineParams.default xs past i j =
      match firstSeedFrom xs i with
      | none => none
      | some seed =>
        if j > xs.length || j < seed + 3 then none
        else match Center.window? xs seed j, xs[j]? with
          | some z, some leave => if decide (¬ z.extendsWith leave) then some 0 else none
          | _, _ => none := by
  have hcs : carryStart CarryNineParams.default i = i := rfl
  have hsd : carrySeed? CarryNineParams.default xs i = firstSeedFrom xs i := rfl
  unfold carryClass
  rw [hcs, hsd]
  cases hfs : firstSeedFrom xs i with
  | none => rfl
  | some seed =>
    dsimp only [bind, Option.bind]
    by_cases hbad : j > xs.length || j < seed + 3
    · simp only [hbad, ↓reduceIte]
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      have hjle : j ≤ 6 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
        omega
      have hcap' : ¬ (seed + 9 ≤ j) := by omega
      have hetp := earlyTimingPullback_false_of_len_le_six (xs := xs) (seed := seed) hjle
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, hetp, hcap']
      rfl

private theorem carryNine_default_rank_len_le_six {P : Type} [LinearOrder P]
    {xs : List (Seg P)} (hlen : xs.length ≤ 6) (k : Nat) (past : List Nat) (i j : Nat) :
    (carryNineRule CarryNineParams.default).rank k xs past i j =
      match firstSeedFrom xs i with
      | none => none
      | some seed =>
        if j > xs.length || j < seed + 3 then none
        else match Center.window? xs seed j, xs[j]? with
          | some z, some leave => if decide (¬ z.extendsWith leave) then some 0 else none
          | _, _ => none := by
  simp only [carryNineRule, carryScore]
  rw [carryClass_default_len_le_six hlen past i j]
  cases firstSeedFrom xs i with
  | none => rfl
  | some seed =>
    by_cases hbad : j > xs.length || j < seed + 3
    · simp only [hbad, ↓reduceIte]
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
      cases Center.window? xs seed j with
      | none => rfl
      | some z =>
        cases xs[j]? with
        | none => rfl
        | some leave =>
          by_cases he : ¬ z.extendsWith leave
          · simp only [decide_eq_true he, ↓reduceIte]
          · simp only [decide_eq_false he, Bool.false_eq_true, ↓reduceIte]

private theorem sameLevel_zero_ends_nil_of_window_none {P : Type u} [LinearOrder P]
    (sub : BlockRule.{u}) {xs : List (Seg P)}
    (hno : Center.window? xs 0 3 = none) (past : List Nat) :
    (sameLevelRule 0 sub).ends 0 xs past 0 = [] := by
  apply ends_eq_nil_of_rank_none
  intro j
  simp only [sameLevelRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true, Bool.true_and, Nat.zero_add]
  by_cases hj : j = 3
  · subst hj; simp [hno]
  · simp [hj]

private theorem sameLevel_zero_ends_singleton_of_window_some {P : Type u} [LinearOrder P]
    (sub : BlockRule.{u}) {xs : List (Seg P)} {z : Center P}
    (hz : Center.window? xs 0 3 = some z) (past : List Nat) :
    (sameLevelRule 0 sub).ends 0 xs past 0 = [(3, 0)] := by
  have hlen3 : 3 ≤ xs.length := (window?_info hz).1
  apply ends_eq_singleton_of_unique_rank (by omega) hlen3
  · simp [sameLevelRule, hz]
  · intro j' _ _ hne
    simp only [sameLevelRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true, Bool.true_and,
      Nat.zero_add] at hne
    by_cases hj : j' = 3
    · exact hj
    · simp [hj] at hne

private theorem sameLevel_zero_ends_nil_of_len_lt_add3 {P : Type u} [LinearOrder P]
    (sub : BlockRule.{u}) {xs : List (Seg P)} {i : Nat} (hlt : xs.length < i + 3) (past : List Nat) :
    (sameLevelRule 0 sub).ends 0 xs past i = [] := by
  apply ends_eq_nil_of_rank_none
  intro j
  simp only [sameLevelRule, Nat.not_lt_zero, ↓reduceIte, beq_self_eq_true, Bool.true_and]
  by_cases hj : j = i + 3
  · subst hj
    have hwn : Center.window? xs i (i + 3) = none := by
      unfold Center.window?
      simp [show i + 3 > xs.length by omega]
    simp [hwn]
  · simp [hj]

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

/-- 委托不设上限规则的正深度同级别规则 `sameLevelRule (d + 1) noCapRule`
对任意自然数上界 `bound` 均不满足全局单核延伸界 `CarryBoundedProp`。 -/
theorem sameLevel_succ_nocap_not_carryBounded (d bound : Nat) :
    ¬ CarryBoundedProp (sameLevelRule (d + 1) noCapRule) bound := by
  intro hcb
  have h0 := hcb (P := Nat) 0 (gapBreakSeq (bound + 3)) [] 0
  have hends : (sameLevelRule (d + 1) noCapRule).ends 0 (gapBreakSeq (bound + 3)) [] 0 =
      noCapRule.ends 0 (gapBreakSeq (bound + 3)) [] 0 := by
    unfold BlockRule.ends
    simp [sameLevelRule]
  have hfalse := carryBounded_nocap_gapBreakSeq_false bound
  unfold CarryBounded at h0 hfalse
  rw [hends] at h0
  rw [h0] at hfalse
  exact Bool.noConfusion hfalse

/-- 不设上限规则 `noCapRule` 对任意自然数上界 `bound` 均不满足全局单核延伸界 `CarryBoundedProp`。 -/
theorem nocap_not_carryBounded (bound : Nat) :
    ¬ CarryBoundedProp noCapRule bound := by
  intro hcb
  have h0 := hcb (P := Nat) 0 (gapBreakSeq (bound + 3)) [] 0
  have hfalse := carryBounded_nocap_gapBreakSeq_false bound
  rw [h0] at hfalse
  exact Bool.noConfusion hfalse

/-- 对任意自然数上界 `bound`，均存在自然数价位段列使不设上限规则的总块长检查
`BlockLengthBounded noCapRule bound 0 xs [] 0` 返回 `false`。 -/
theorem nocap_not_blockLengthBounded (bound : Nat) :
    ∃ (xs : List (Seg Nat)), BlockLengthBounded noCapRule bound 0 xs [] 0 = false := by
  refine ⟨gapBreakSeq (bound + 3), ?_⟩
  have hmem := mem_ends_nocap_gapBreakSeq (bound + 3) (by omega)
  by_contra hne
  have htrue : BlockLengthBounded noCapRule bound 0 (gapBreakSeq (bound + 3)) [] 0 = true := by
    cases hb : BlockLengthBounded noCapRule bound 0 (gapBreakSeq (bound + 3)) [] 0 with
    | true => rfl
    | false => exact absurd hb hne
  unfold BlockLengthBounded at htrue
  have h0 := List.all_eq_true.mp htrue (bound + 3, 0) hmem
  simp only [decide_eq_true_eq] at h0
  omega

/-! ## 三、第 4 项：永久震荡在不设上限时永不升级 -/

/-- 在任意满足同核持续延伸条件 `AllExtendInitialCore xs` 的段列上，
不设上限规则在任意层深与历史下自起点 0 均无合法块尾。 -/
theorem nocap_allExtendInitialCore_ends_nil {A : Type} [LinearOrder A]
    {xs : List (Seg A)} (hcore : AllExtendInitialCore xs) (k : Nat) (past : List Nat) :
    noCapRule.ends k xs past 0 = [] := by
  obtain ⟨z, hz, hext⟩ := hcore
  have hlen3 : 3 ≤ xs.length := (window?_info hz).1
  have hseed : firstSeedFrom xs 0 = some 0 := by
    unfold firstSeedFrom
    rw [Nat.sub_zero]
    have hpos : 0 < xs.length := by omega
    obtain ⟨m, hm⟩ : ∃ m, xs.length = m + 1 := ⟨xs.length - 1, by omega⟩
    rw [hm, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp [hz]
  have hnone := firstOnlineBreakOrExpand?_none_of_all_extend hz
    (by simpa [List.drop_zero] using hext) false
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro ⟨j, sc⟩ hmem
  have ⟨_, _, hr⟩ := mem_ends noCapRule k xs hmem
  simp [noCapRule, completesUncapped, hseed, hnone] at hr

/-- 在任意满足 `AllExtendInitialCore base.items` 的交替段列与任意粗化方向策略下，
不设上限规则的任意合法塔切点皆为空，且唯一局部规范塔为空塔（既无深度 0 块也无深度 1 块）。 -/
theorem nocap_allExtendInitialCore_unique_empty_tower {A : Type} [LinearOrder A]
    (dir : CoarseDirPolicy) {base : AltSeq A} (hcore : AllExtendInitialCore base.items) :
    (∀ t : LevelTower noCapRule dir base, ValidDecomp t = true → t.cuts = []) ∧
    (∃ a : LocalCanonicalDecomp noCapRule dir base,
      a.val.cuts = [] ∧ ∀ b : LocalCanonicalDecomp noCapRule dir base, b.val.cuts = []) := by
  have hnil := nocap_allExtendInitialCore_ends_nil hcore 0 []
  exact ⟨validDecomp_cuts_nil_of_ends_nil hnil, emptyTower_unique hnil⟩

/-- 在任意长度 `n` 的 `[0, 1]` 严格共端永久震荡输入 `oscAltSeq n` 与任意粗化方向策略下，
不设上限规则的局部规范塔与旧全起点规范塔均唯一存在且切点为空表 `[]`（永不升级）。 -/
theorem nocap_oscAltSeq_never_upgrades (n : Nat) (dir : CoarseDirPolicy) :
    (∃ a : LocalCanonicalDecomp noCapRule dir (oscAltSeq n),
      a.val.cuts = [] ∧ ∀ b : LocalCanonicalDecomp noCapRule dir (oscAltSeq n), b.val.cuts = []) ∧
    (∃ a : LegacyAllStartsDecomp noCapRule dir (oscAltSeq n),
      a.val.cuts = [] ∧ ∀ b : LegacyAllStartsDecomp noCapRule dir (oscAltSeq n), b.val.cuts = []) := by
  have hrange_all : ∀ start m s, s ∈ oscSegsFrom start m → s.range = ⟨0, 1, by decide⟩ := by
    intro start m
    induction m generalizing start with
    | zero => intro s hs; simp [oscSegsFrom] at hs
    | succ k ih =>
      intro s hs
      simp only [oscSegsFrom, List.mem_cons] at hs
      rcases hs with rfl | htail
      · simp [oscSeg, Seg.ofBounds]
      · exact ih (start + 1) s htail
  have hall_ends : ∀ i : Nat, noCapRule.ends 0 (oscAltSeq n).items [] i = [] := by
    intro i
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro ⟨j, sc⟩ hmem
    have ⟨_, _, hr⟩ := mem_ends noCapRule 0 (oscAltSeq n).items hmem
    simp only [noCapRule, completesUncapped] at hr
    cases hfs : firstSeedFrom (oscAltSeq n).items i with
    | none => simp [hfs] at hr
    | some seed =>
      have hwin_some := (Chan.Proofs.InterfaceLaws.firstSeedFrom_info hfs).2.1
      cases hw : Center.window? (oscAltSeq n).items seed (seed + 3) with
      | none => simp [hw] at hwin_some
      | some z =>
        have ⟨_, _, _, hcov⟩ := window?_info hw
        have hmem_cov : ∀ s ∈ z.cover, s ∈ (oscAltSeq n).items := by
          intro s hs
          rw [← hcov] at hs
          exact List.mem_of_mem_drop (List.mem_of_mem_take hs)
        have ha : z.a.range = ⟨0, 1, by decide⟩ :=
          hrange_all 0 n z.a (hmem_cov z.a (by simp [Center.cover]))
        have hb : z.b.range = ⟨0, 1, by decide⟩ :=
          hrange_all 0 n z.b (hmem_cov z.b (by simp [Center.cover]))
        have hc : z.c.range = ⟨0, 1, by decide⟩ :=
          hrange_all 0 n z.c (hmem_cov z.c (by simp [Center.cover]))
        have hext : ∀ s ∈ (oscAltSeq n).items.drop seed, z.extendsWith s := by
          intro s hs
          have hsr : s.range = ⟨0, 1, by decide⟩ :=
            hrange_all 0 n s (List.mem_of_mem_drop hs)
          unfold Center.extendsWith Center.core overlaps seedBounds
          simp [ha, hb, hc, hsr]
        have hnone := firstOnlineBreakOrExpand?_none_of_all_extend hw hext false
        simp [hfs, hnone] at hr
  exact ⟨emptyTower_unique (hall_ends 0), emptyTower_legacy_unique hall_ends⟩

/-! ## 四、第 5 项：三实例分块分离的最小长度下界 -/

/-- 在任意长度不超过 4 的交替段列上，默认九段规则、不设上限规则与目标深度 0 同级别规则
三者的局部规范塔切点必有至少两者相等。 -/
theorem three_rules_no_separation_len_le_four {A : Type} [LinearOrder A]
    (dir : CoarseDirPolicy) {base : AltSeq A} (hlen : base.items.length ≤ 4)
    (tC : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir base)
    (tN : LocalCanonicalDecomp noCapRule dir base)
    (tS : LocalCanonicalDecomp (sameLevelRule 0 noCapRule) dir base) :
    tC.val.cuts = tN.val.cuts ∨ tC.val.cuts = tS.val.cuts ∨ tN.val.cuts = tS.val.cuts := by
  have hN_nil : noCapRule.ends 0 base.items [] 0 = [] :=
    ends_eq_nil_of_rank_none (nocap_rank_none_of_len_le_4 hlen 0 [] 0)
  have htN : tN.val.cuts = [] := (emptyTower_unique (dir := dir) hN_nil).choose_spec.2 tN
  cases hw0 : Center.window? base.items 0 3 with
  | none =>
    have hS_nil := sameLevel_zero_ends_nil_of_window_none noCapRule hw0 []
    have htS : tS.val.cuts = [] := (emptyTower_unique (dir := dir) hS_nil).choose_spec.2 tS
    exact Or.inr (Or.inr (htN.trans htS.symm))
  | some z0 =>
    have hlen3 : 3 ≤ base.items.length := (window?_info hw0).1
    have htS : tS.val.cuts = [[0, 3]] := by
      apply single_row_localCanonical_cuts (by omega) hlen3
        (sameLevel_zero_ends_singleton_of_window_some noCapRule hw0 [])
        (sameLevel_zero_ends_nil_of_len_lt_add3 noCapRule (by omega) [0])
      · intro s
        apply ends_eq_nil_of_rank_none
        intro j
        simp [sameLevelRule]
    have hseed0 : firstSeedFrom base.items 0 = some 0 := by
      unfold firstSeedFrom
      rw [Nat.sub_zero]
      obtain ⟨m, hm⟩ : ∃ m, base.items.length = m + 1 := ⟨base.items.length - 1, by omega⟩
      rw [hm, List.range_succ_eq_map, List.map_cons, List.map_map]
      simp [hw0]
    have hC_top : ∀ s : Seg A, (carryNineRule CarryNineParams.default).ends 1 [s] [] 0 = [] := by
      intro s
      apply ends_eq_nil_of_rank_none
      intro j
      rw [carryNine_default_rank_len_le_six (by simp)]
      cases hfs : firstSeedFrom [s] 0 with
      | none => rfl
      | some seed =>
        have hi := Chan.Proofs.InterfaceLaws.firstSeedFrom_info hfs
        cases hw : Center.window? [s] seed (seed + 3) with
        | none => simp [hw] at hi
        | some z =>
          have h1 := (window?_info hw).1
          simp only [List.length_singleton] at h1
          omega
    cases hget3 : base.items[3]? with
    | none =>
      have hC_nil : (carryNineRule CarryNineParams.default).ends 0 base.items [] 0 = [] := by
        apply ends_eq_nil_of_rank_none
        intro j
        rw [carryNine_default_rank_len_le_six (by omega), hseed0]
        by_cases hj3 : j = 3
        · subst hj3; simp [hget3]
        · by_cases hbad : j > base.items.length || j < 0 + 3
          · simp [hbad]
          · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
            have hlt3 : base.items.length ≤ 3 := by
              have := List.getElem?_eq_none_iff.mp hget3
              omega
            omega
      have htC : tC.val.cuts = [] := (emptyTower_unique (dir := dir) hC_nil).choose_spec.2 tC
      exact Or.inl (htC.trans htN.symm)
    | some s3 =>
      by_cases hext3 : z0.extendsWith s3
      · have hC_nil : (carryNineRule CarryNineParams.default).ends 0 base.items [] 0 = [] := by
          apply ends_eq_nil_of_rank_none
          intro j
          rw [carryNine_default_rank_len_le_six (by omega), hseed0]
          by_cases hbad : j > base.items.length || j < 0 + 3
          · simp [hbad]
          · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
            have hj_cases : j = 3 ∨ j = 4 := by omega
            rcases hj_cases with rfl | rfl
            · simp [hw0, hget3, hext3]
            · have hget4 : base.items[4]? = none := List.getElem?_eq_none hlen
              simp [hget4]
        have htC : tC.val.cuts = [] := (emptyTower_unique (dir := dir) hC_nil).choose_spec.2 tC
        exact Or.inl (htC.trans htN.symm)
      · have hC_0 : (carryNineRule CarryNineParams.default).ends 0 base.items [] 0 = [(3, 0)] := by
          apply ends_eq_singleton_of_unique_rank (by omega) hlen3
          · rw [carryNine_default_rank_len_le_six (by omega), hseed0]
            have hnotbad : (3 > base.items.length || 3 < 0 + 3) = false := by
              simp [Nat.not_lt.mpr hlen3]
            simp only [hnotbad, Bool.false_eq_true, ↓reduceIte, hw0, hget3, decide_eq_true hext3]
          · intro j' _ hj'le hne
            rw [carryNine_default_rank_len_le_six (by omega), hseed0] at hne
            by_cases hbad : j' > base.items.length || j' < 0 + 3
            · simp [hbad] at hne
            · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
              by_cases hj3 : j' = 3
              · exact hj3
              · have hj4 : j' = 4 := by omega
                subst hj4
                have hget4 : base.items[4]? = none := List.getElem?_eq_none hlen
                simp [hget4] at hne
        have hC_3 : (carryNineRule CarryNineParams.default).ends 0 base.items [0] 3 = [] := by
          apply ends_eq_nil_of_rank_none
          intro j
          rw [carryNine_default_rank_len_le_six (by omega)]
          cases hfs : firstSeedFrom base.items 3 with
          | none => rfl
          | some seed =>
            have hi := Chan.Proofs.InterfaceLaws.firstSeedFrom_info hfs
            cases hw : Center.window? base.items seed (seed + 3) with
            | none => simp [hw] at hi
            | some z =>
              have := (window?_info hw).1
              have := hi.1
              omega
        have htC : tC.val.cuts = [[0, 3]] :=
          single_row_localCanonical_cuts (by omega) hlen3 hC_0 hC_3 hC_top tC
        exact Or.inr (Or.inl (htC.trans htS.symm))

end

end Chan.Proofs.SameLevelNoCapBasics
