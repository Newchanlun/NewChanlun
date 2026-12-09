module

public import Chan.Proofs.LevelTowerBasics

/-! # 同级别与不设上限规则基础性质

本模块收同级别规则与不设上限规则的辅助定义、延伸界与块长界、同核持续延伸与震荡输入、三实例分块长度下界、空塔与无旧塔负面结果及规则深度移位相关定理。
各条的前提与结论见各自的陈述。 -/

namespace Chan.Proofs.SameLevelNoCapBasics

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order
open Chan.Proofs.CanonicalTower Chan.Proofs.CanonicalTower.History Chan.Proofs.LevelTowerBasics

universe u

@[expose] public section

/-! ## 一、辅助定义（同核持续延伸谓词 `AllExtendInitialCore` 与 `[0, 1]` 震荡输入族） -/

/-- 同核持续延伸条件（仅覆盖首三段即成核、无前导段的情形）：存在中枢 `z` 满足 `Center.window? xs 0 3 = some z`，
且有限段列 `xs` 中每一段均满足 `z.extendsWith s`（与该首核区间重叠）。 -/
def AllExtendInitialCore {P : Type u} [LinearOrder P] (xs : List (Seg P)) : Prop :=
  ∃ z : Center P, Center.window? xs 0 3 = some z ∧ ∀ s ∈ xs, z.extendsWith s

/-- 手构自然数价位单段：价位区间固定为 `[0, 1]`、来源跨度为 `[i, i + 1]`；`i` 为偶数时方向向上且入口 0、出口 1，`i` 为奇数时方向向下且入口 1、出口 0。 -/
def oscSeg (i : Nat) : Seg Nat :=
  let d : Dir := if i % 2 == 0 then .up else .down
  Seg.ofBounds d ⟨0, 1, by decide⟩ ⟨i, i + 1, Nat.le_succ i⟩
    (if i % 2 == 0 then 0 else 1) (if i % 2 == 0 then 1 else 0)
    (by split <;> decide) (by split <;> decide)

/-- 从下标 `start` 起依次取 `n` 个 `oscSeg` 构成的手构 `[0, 1]` 方向交替 `List (Seg Nat)`（`n = 0` 时为空表）。 -/
def oscSegsFrom : Nat → Nat → List (Seg Nat)
  | _, 0 => []
  | start, n + 1 => oscSeg start :: oscSegsFrom (start + 1) n

/-- 由 `oscSegsFrom 0 n` 包装成的手构长度 `n` 自然数价位交替段列（`AltSeq Nat`），各段价位区间均为 `[0, 1]` 且方向交替。 -/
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

/-- 为手构交替段列 `oscAltSeq n` 附带相邻共端证明所得的长度 `n` 共端折线（`Zigzag Nat`）。 -/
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

/-! ## 私有辅助定义与引理 -/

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

private theorem cover_mem_extendsWith {P : Type u} [LinearOrder P] (z : Center P) {s : Seg P}
    (hs : s ∈ z.cover) : z.extendsWith s := by
  simp only [Center.cover, List.mem_cons] at hs
  have hord : z.core.lo ≤ z.core.hi := z.core.ordered
  rcases hs with rfl | rfl | rfl | hm
  · unfold Center.extendsWith overlaps
    exact max_le (le_min hord (le_trans hord (le_trans (min_le_left _ _) (min_le_left _ _))))
      (le_min (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hord) z.a.range.ordered)
  · unfold Center.extendsWith overlaps
    exact max_le (le_min hord (le_trans hord (le_trans (min_le_left _ _) (min_le_right _ _))))
      (le_min (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hord) z.b.range.ordered)
  · unfold Center.extendsWith overlaps
    exact max_le (le_min hord (le_trans hord (min_le_right _ _)))
      (le_min (le_trans (le_max_right _ _) hord) z.c.range.ordered)
  · exact z.extension s hm

private theorem not_leavesUp_of_extendsWith {P : Type u} [LinearOrder P]
    {z : Center P} {s : Seg P} (h : z.extendsWith s) : ¬ z.leavesUp s := by
  intro hlu
  unfold Center.leavesUp strictAbove at hlu
  have hle : s.range.lo ≤ z.core.hi :=
    le_trans (le_max_right z.core.lo s.range.lo) (le_trans h (min_le_left z.core.hi s.range.hi))
  exact not_lt.mpr hle hlu

private theorem not_leavesDown_of_extendsWith {P : Type u} [LinearOrder P]
    {z : Center P} {s : Seg P} (h : z.extendsWith s) : ¬ z.leavesDown s := by
  intro hld
  unfold Center.leavesDown strictBelow at hld
  have hle : z.core.lo ≤ s.range.hi :=
    le_trans (le_max_left z.core.lo s.range.lo) (le_trans h (min_le_right z.core.hi s.range.hi))
  exact not_lt.mpr hle hld

private theorem getElem?_mem_extract {α : Type*} {xs : List α} {i j k : Nat} {x : α}
    (hik : i ≤ k) (hkj : k < j) (hget : xs[k]? = some x) :
    x ∈ xs.extract i j := by
  have hklen : k < xs.length := (List.getElem?_eq_some_iff.mp hget).1
  have hx : xs[k]'hklen = x := (List.getElem?_eq_some_iff.mp hget).2
  have hlt : k - i < (xs.extract i j).length := by
    simp only [List.extract, List.length_take, List.length_drop]
    omega
  have hget_ex : (xs.extract i j)[k - i]'hlt = x := by
    simp only [List.extract, List.getElem_take, List.getElem_drop]
    have hadd : i + (k - i) = k := by omega
    simpa [hadd] using hx
  rw [← hget_ex]
  exact List.getElem_mem hlt

private theorem thirdAt_cutEnd_eq_stop {P : Type u} [LinearOrder P]
    {z : Center P} {d : Dir} {xs : List (Seg P)} {k : Nat} {leave : Seg P}
    (hth : z.thirdAt d xs k = true) (hlv : xs[k]? = some leave) :
    (if (match d with
      | .up => decide (z.leavesUp leave)
      | .down => decide (z.leavesDown leave)) then k else k + 1) = z.stop := by
  unfold Center.thirdAt Center.firstShapeIndex? at hth
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hth
  rcases hth with ⟨hk3, hfind⟩
  have hshape : z.thirdShapeAt d xs k = true := List.find?_some hfind
  have hkmem : k ∈ [z.stop - 1, z.stop] := List.mem_of_find?_eq_some hfind
  have hcov_eq : xs.extract z.start z.stop = z.cover := by
    unfold Center.thirdShapeAt at hshape
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
    exact hshape.1
  have hstop_ge : z.start + 3 ≤ z.stop := by
    simp only [Center.stop, Center.cover, List.length_cons]
    omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hkmem
  rcases hkmem with rfl | rfl
  · have hmem_ex : leave ∈ xs.extract z.start z.stop :=
      getElem?_mem_extract (by omega) (by omega) hlv
    rw [hcov_eq] at hmem_ex
    have hext := cover_mem_extendsWith z hmem_ex
    have hnu := not_leavesUp_of_extendsWith hext
    have hnd := not_leavesDown_of_extendsWith hext
    cases d
    · simp only [decide_eq_false hnu, Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [decide_eq_false hnd, Bool.false_eq_true, ↓reduceIte]; omega
  · unfold Center.thirdShapeAt at hshape
    rw [hlv] at hshape
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hshape
    have h2 := hshape.2
    cases hbk : xs[z.stop + 1]? with
    | none => simp [hbk] at h2
    | some back =>
      rw [hbk] at h2
      dsimp only at h2
      have hne : (z.stop + 1 == z.stop) = false := beq_false_of_ne (by omega)
      cases d
      · simp only [hne, beq_self_eq_true, Bool.true_and, Bool.false_or, Bool.and_eq_true,
          decide_eq_true_eq] at h2
        simp only [decide_eq_true h2.1, ↓reduceIte]
      · simp only [hne, beq_self_eq_true, Bool.true_and, Bool.false_or, Bool.and_eq_true,
          decide_eq_true_eq] at h2
        simp only [decide_eq_true h2.1, ↓reduceIte]

private theorem window?_same_start_core_eq {P : Type u} [LinearOrder P]
    {xs : List (Seg P)} {seed j1 j2 : Nat} {z1 z2 : Center P}
    (h1 : Center.window? xs seed j1 = some z1)
    (h2 : Center.window? xs seed j2 = some z2) :
    z1.core = z2.core := by
  have ⟨hj1, _, hstop1, hcov1⟩ := window?_info h1
  have ⟨hj2, _, hstop2, hcov2⟩ := window?_info h2
  have hge1 : seed + 3 ≤ j1 := by
    have : 3 ≤ z1.cover.length := by simp [Center.cover]
    have : z1.stop = seed + z1.cover.length := by
      simp [Center.stop, (window?_info h1).2.1]
    omega
  have hge2 : seed + 3 ≤ j2 := by
    have : 3 ≤ z2.cover.length := by simp [Center.cover]
    have : z2.stop = seed + z2.cover.length := by
      simp [Center.stop, (window?_info h2).2.1]
    omega
  have ht1 : (xs.extract seed j1).take 3 = [z1.a, z1.b, z1.c] := by
    rw [hcov1]; simp [Center.cover]
  have ht2 : (xs.extract seed j2).take 3 = [z2.a, z2.b, z2.c] := by
    rw [hcov2]; simp [Center.cover]
  have heq : (xs.extract seed j1).take 3 = (xs.extract seed j2).take 3 := by
    simp only [List.extract, List.take_take]
    rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
  rw [ht1, ht2] at heq
  simp only [List.cons.injEq, and_true] at heq
  rcases heq with ⟨ha, hb, hc⟩
  cases z1; cases z2
  simp only at ha hb hc
  subst ha; subst hb; subst hc
  rfl

private theorem len_le_six_nocap_nonempty_eq_carry {A : Type} [LinearOrder A]
    (dir : CoarseDirPolicy) {base : AltSeq A} (hlen : base.items.length ≤ 6)
    (tC : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir base)
    (tN : LocalCanonicalDecomp noCapRule dir base)
    (hne : tN.val.cuts ≠ []) :
    tC.val.cuts = tN.val.cuts := by
  have hN_ne : noCapRule.ends 0 base.items [] 0 ≠ [] := by
    intro hnil
    exact hne ((emptyTower_unique (dir := dir) hnil).choose_spec.2 tN)
  obtain ⟨⟨j0, sc0⟩, hmem0⟩ := List.exists_mem_of_ne_nil _ hN_ne
  have ⟨hj0_pos, hj0_le, hr0⟩ := mem_ends noCapRule 0 base.items hmem0
  simp only [noCapRule] at hr0
  have hcomp0 : completesUncapped base.items 0 j0 = true := by
    by_contra hnc
    simp [hnc] at hr0
  unfold completesUncapped at hcomp0
  cases hfs : firstSeedFrom base.items 0 with
  | none => simp [hfs] at hcomp0
  | some seed =>
    rw [hfs] at hcomp0
    dsimp only at hcomp0
    cases hon : firstOnlineBreakOrExpand? base.items seed false with
    | none => simp [hon] at hcomp0
    | some pair =>
      rcases pair with ⟨cutEnd, flag⟩
      rw [hon] at hcomp0
      simp only [Option.map_some, beq_iff_eq, Option.some.injEq] at hcomp0
      subst hcomp0
      have hon_orig : firstOnlineBreakOrExpand? base.items seed false = some (cutEnd, flag) := hon
      unfold firstOnlineBreakOrExpand? at hon
      obtain ⟨t, ht_mem, hfb⟩ := List.exists_of_findSome?_eq_some hon
      have ht_le : t ≤ base.items.length := by
        have := List.mem_range.mp ht_mem; omega
      obtain ⟨z, k, hw_t, ⟨next, hnext_t, hnoext⟩, hk3, hk1_t, leave, back, hlv_t, _, hbranch⟩ :=
        firstBreakOrExpand?_some_k_bounds hfb
      have hlen_t : (base.items.take t).length = t := by simp [ht_le]
      have hhasexp_false : hasExpansionAfter (base.items.take t) z k = false := by
        unfold hasExpansionAfter
        cases hfs2 : firstSeedFrom (base.items.take t) (k + 1) with
        | none => rfl
        | some n =>
          exfalso
          have hi2 := Chan.Proofs.InterfaceLaws.firstSeedFrom_info hfs2
          cases hwn : Center.window? (base.items.take t) n (n + 3) with
          | none => simp [hwn] at hi2
          | some zn =>
            have hle_n := (window?_info hwn).1
            have := hi2.1
            omega
      have hth_branch : z.thirdAt back.dir.flip (base.items.take t) k = true ∧
          cutEnd = (if (match back.dir.flip with
            | .up => decide (z.leavesUp leave)
            | .down => decide (z.leavesDown leave)) then k else k + 1) := by
        rcases hbranch with h1 | h2
        · exact h1
        · rw [hhasexp_false] at h2
          exact Bool.noConfusion h2.2.2.2
      have hcut_eq_stop : cutEnd = z.stop := by
        rw [hth_branch.2]
        exact thirdAt_cutEnd_eq_stop hth_branch.1 hlv_t
      have hstop_lt_t : z.stop < t := by
        have := (List.getElem?_eq_some_iff.mp hnext_t).1
        omega
      have hpre_t : base.items.take t <+: base.items := List.take_prefix t base.items
      have hw_full : Center.window? base.items seed cutEnd = some z := by
        have ⟨_, _, hstop_eq, _⟩ := window?_info hw_t
        rw [hcut_eq_stop]
        rw [← hstop_eq] at hw_t
        have hp := Chan.Proofs.InterfaceLaws.window?_prefix hpre_t (i := seed) (j := z.stop)
          (by rw [hlen_t]; omega)
        rw [hp]
        exact hw_t
      have hnext_full : base.items[cutEnd]? = some next := by
        rw [hcut_eq_stop]
        have hlt : z.stop < t := hstop_lt_t
        rw [List.getElem?_take_of_lt hlt] at hnext_t
        exact hnext_t
      have hcut_ge3 : 3 ≤ cutEnd := by
        have ⟨_, hst, hsp, _⟩ := window?_info hw_full
        have h3 : 3 ≤ z.cover.length := by simp [Center.cover]
        have hdef : z.stop = z.start + z.cover.length := rfl
        omega
      have hseed_le_cut : seed ≤ cutEnd := by
        have ⟨_, hst, hsp, _⟩ := window?_info hw_full
        have hdef : z.stop = z.start + z.cover.length := rfl
        omega
      have hN_0 : noCapRule.ends 0 base.items [] 0 = [(cutEnd, 0)] := by
        apply ends_eq_singleton_of_unique_rank hj0_pos hj0_le
        · simp [noCapRule, completesUncapped, hfs, hon_orig]
        · intro j' _ _ hne'
          simp only [noCapRule, completesUncapped, hfs, hon_orig, Option.map_some] at hne'
          by_cases hjeq : j' = cutEnd
          · exact hjeq
          · have hbf : (some cutEnd == some j') = false := beq_false_of_ne (by simp [Ne.symm hjeq])
            simp [hbf] at hne'
      have hN_j : noCapRule.ends 0 base.items [0] cutEnd = [] := by
        apply ends_eq_nil_of_rank_none
        intro j'
        simp only [noCapRule]
        suffices hc : completesUncapped base.items cutEnd j' = false by simp [hc]
        unfold completesUncapped
        cases hfs' : firstSeedFrom base.items cutEnd with
        | none => rfl
        | some seed' =>
          have hge_s : cutEnd ≤ seed' := (Chan.Proofs.InterfaceLaws.firstSeedFrom_info hfs').1
          dsimp only
          suffices hon' : firstOnlineBreakOrExpand? base.items seed' false = none by simp [hon']
          unfold firstOnlineBreakOrExpand?
          rw [List.findSome?_eq_none_iff]
          intro t' _
          cases hfb' : firstBreakOrExpand? (base.items.take t') seed' false with
          | none => rfl
          | some pair' =>
            exfalso
            obtain ⟨z', k', hw', _, hk3', hk1', _⟩ := firstBreakOrExpand?_some_k_bounds hfb'
            have hst' := (window?_info hw').2.1
            have hlt' : (base.items.take t').length ≤ 6 := by
              simp only [List.length_take]; omega
            omega
      have hN_top : ∀ s : Seg A, noCapRule.ends 1 [s] [] 0 = [] := by
        intro s
        exact ends_eq_nil_of_rank_none (nocap_rank_none_of_len_le_4 (by simp) 1 [] 0)
      have hC_0 : (carryNineRule CarryNineParams.default).ends 0 base.items [] 0 = [(cutEnd, 0)] := by
        apply ends_eq_singleton_of_unique_rank hj0_pos hj0_le
        · rw [carryNine_default_rank_len_le_six hlen, hfs]
          have hnotbad : (decide (cutEnd > base.items.length) || decide (cutEnd < seed + 3)) = false := by
            have h3 : seed + 3 ≤ cutEnd := by
              have ⟨_, hst, hsp, _⟩ := window?_info hw_full
              have hcl : 3 ≤ z.cover.length := by simp [Center.cover]
              have hdef : z.stop = z.start + z.cover.length := rfl
              omega
            simp [Nat.not_lt.mpr hj0_le, Nat.not_lt.mpr h3]
          simp only [hnotbad, Bool.false_eq_true, ↓reduceIte, hw_full, hnext_full,
            decide_eq_true hnoext]
        · intro j' _ _ hne'
          rw [carryNine_default_rank_len_le_six hlen, hfs] at hne'
          by_cases hbad : j' > base.items.length || j' < seed + 3
          · simp [hbad] at hne'
          · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hne'
            cases hw' : Center.window? base.items seed j' with
            | none => simp [hw'] at hne'
            | some z' =>
              cases hlv' : base.items[j']? with
              | none => simp [hw', hlv'] at hne'
              | some lv' =>
                rw [hw', hlv'] at hne'
                dsimp only at hne'
                have hnoext' : ¬ z'.extendsWith lv' := by
                  by_contra hex
                  simp [hex] at hne'
                have hcore_eq : z'.core = z.core := window?_same_start_core_eq hw' hw_full
                have hge_s : seed ≤ j' := by
                  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad; omega
                by_contra hneq
                rcases lt_or_gt_of_ne hneq with hlt | hgt
                · have hmem_ex : lv' ∈ base.items.extract seed cutEnd :=
                    getElem?_mem_extract hge_s hlt hlv'
                  rw [(window?_info hw_full).2.2.2] at hmem_ex
                  have hext_z := cover_mem_extendsWith z hmem_ex
                  apply hnoext'
                  unfold Center.extendsWith
                  rw [hcore_eq]
                  exact hext_z
                · have hmem_ex : next ∈ base.items.extract seed j' :=
                    getElem?_mem_extract hseed_le_cut hgt hnext_full
                  rw [(window?_info hw').2.2.2] at hmem_ex
                  have hext_z' := cover_mem_extendsWith z' hmem_ex
                  apply hnoext
                  unfold Center.extendsWith
                  rw [← hcore_eq]
                  exact hext_z'
      have hC_j : (carryNineRule CarryNineParams.default).ends 0 base.items [0] cutEnd = [] := by
        apply ends_eq_nil_of_rank_none
        intro j'
        rw [carryNine_default_rank_len_le_six hlen]
        cases hfs' : firstSeedFrom base.items cutEnd with
        | none => rfl
        | some seed' =>
          have hge_s : cutEnd ≤ seed' := (Chan.Proofs.InterfaceLaws.firstSeedFrom_info hfs').1
          by_cases hbad : j' > base.items.length || j' < seed' + 3
          · simp only [hbad, ↓reduceIte]
          · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
            have hj6 : base.items.length ≤ j' := by omega
            have hnone : base.items[j']? = none := List.getElem?_eq_none hj6
            simp [hbad, hnone]
      have hC_top : ∀ s : Seg A, (carryNineRule CarryNineParams.default).ends 1 [s] [] 0 = [] := by
        intro s
        apply ends_eq_nil_of_rank_none
        intro j'
        rw [carryNine_default_rank_len_le_six (by simp)]
        cases hfs' : firstSeedFrom [s] 0 with
        | none => rfl
        | some seed' =>
          have hi := Chan.Proofs.InterfaceLaws.firstSeedFrom_info hfs'
          cases hw' : Center.window? [s] seed' (seed' + 3) with
          | none => simp [hw'] at hi
          | some z' =>
            have h1 := (window?_info hw').1
            simp only [List.length_singleton] at h1
            omega
      have htN_eq := single_row_localCanonical_cuts hj0_pos hj0_le hN_0 hN_j hN_top tN
      have htC_eq := single_row_localCanonical_cuts hj0_pos hj0_le hC_0 hC_j hC_top tC
      exact htC_eq.trans htN_eq.symm

public section

/-! ## 二、延伸界与块长界（`CarryBoundedProp` 与 `BlockLengthBounded`） -/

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

/-! ## 三、同核持续延伸输入（`AllExtendInitialCore`）与 `oscAltSeq` 在不设上限规则下不闭块 -/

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

/-- 在任意满足 `AllExtendInitialCore base.items` 的交替段列 `base` 与任意粗化方向策略 `dir` 下，
不设上限规则的任意合法塔（`ValidDecomp t = true`）切点均为 `[]`，且存在切点为 `[]` 的现行局部规范塔（`LocalCanonicalDecomp`），
并且任一现行局部规范塔切点均为 `[]`（不涉及旧全起点规范塔）。 -/
theorem nocap_allExtendInitialCore_unique_empty_tower {A : Type} [LinearOrder A]
    (dir : CoarseDirPolicy) {base : AltSeq A} (hcore : AllExtendInitialCore base.items) :
    (∀ t : LevelTower noCapRule dir base, ValidDecomp t = true → t.cuts = []) ∧
    (∃ a : LocalCanonicalDecomp noCapRule dir base,
      a.val.cuts = [] ∧ ∀ b : LocalCanonicalDecomp noCapRule dir base, b.val.cuts = []) := by
  have hnil := nocap_allExtendInitialCore_ends_nil hcore 0 []
  exact ⟨validDecomp_cuts_nil_of_ends_nil hnil, emptyTower_unique hnil⟩

/-- 在任意长度 `n` 的手构交替段列 `oscAltSeq n` 与任意粗化方向策略 `dir` 下，
不设上限规则在现行局部规范性（`LocalCanonicalDecomp`）与旧全起点规范性（`LegacyAllStartsDecomp`）下均存在切点为空表 `[]` 的塔，
且各自任一规范塔的切点均为 `[]`（在此输入族上对任意 `n` 均不产生任何层块）。 -/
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

/-! ## 四、三实例分块分离的长度下界（一般交替段列、共端折线、三者均非空） -/

/-- 一般交替段列（`AltSeq`）口径下界：在任意长度不超过 4 的交替段列与任意粗化方向策略 `dir` 下，
默认九段规则 `carryNineRule CarryNineParams.default`、
不设上限规则 `noCapRule` 与目标深度 0 同级别规则 `sameLevelRule 0 noCapRule` 三者的现行局部规范塔（`LocalCanonicalDecomp`）切点必有至少两者相等。 -/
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

/-- 共端折线（`Zigzag`）口径下界：在任意长度不超过 5 的共端折线与任意粗化方向策略 `dir` 下，
默认九段规则 `carryNineRule CarryNineParams.default`、
不设上限规则 `noCapRule` 与目标深度 0 同级别规则 `sameLevelRule 0 noCapRule` 三者的现行局部规范塔（`LocalCanonicalDecomp`）切点必有至少两者相等。 -/
theorem three_rules_no_zigzag_separation_len_le_five {A : Type} [LinearOrder A]
    (dir : CoarseDirPolicy) {z : Zigzag A} (hlen : z.val.items.length ≤ 5)
    (tC : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir z.val)
    (tN : LocalCanonicalDecomp noCapRule dir z.val)
    (tS : LocalCanonicalDecomp (sameLevelRule 0 noCapRule) dir z.val) :
    tC.val.cuts = tN.val.cuts ∨ tC.val.cuts = tS.val.cuts ∨ tN.val.cuts = tS.val.cuts := by
  by_cases hle4 : z.val.items.length ≤ 4
  · exact three_rules_no_separation_len_le_four dir hle4 tC tN tS
  · have hlen5 : z.val.items.length = 5 := by omega
    by_cases hneN : tN.val.cuts ≠ []
    · exact Or.inl (len_le_six_nocap_nonempty_eq_carry dir (by omega) tC tN hneN)
    · have htN : tN.val.cuts = [] := Classical.not_not.mp hneN
      have hN_nil : noCapRule.ends 0 z.val.items [] 0 = [] := by
        have hcan : IsLocalCanonical tN.val = true := tN.property.2
        unfold IsLocalCanonical at hcan
        unfold LevelTower.stages? at hcan
        rw [htN] at hcan
        simp only [realize, List.zipIdx_nil, List.all_nil, List.length_nil, Stage.bottom,
          Bool.true_and, List.isEmpty_iff] at hcan
        exact hcan
      cases hw0 : Center.window? z.val.items 0 3 with
      | none =>
        have hS_nil := sameLevel_zero_ends_nil_of_window_none noCapRule hw0 []
        have htS : tS.val.cuts = [] := (emptyTower_unique (dir := dir) hS_nil).choose_spec.2 tS
        exact Or.inr (Or.inr (htN.trans htS.symm))
      | some z0 =>
        have htS : tS.val.cuts = [[0, 3]] := by
          apply single_row_localCanonical_cuts (by omega) (by omega)
            (sameLevel_zero_ends_singleton_of_window_some noCapRule hw0 [])
            (sameLevel_zero_ends_nil_of_len_lt_add3 noCapRule (by omega) [0])
          · intro s
            apply ends_eq_nil_of_rank_none
            intro j
            simp [sameLevelRule]
        have hseed0 : firstSeedFrom z.val.items 0 = some 0 := by
          unfold firstSeedFrom
          rw [hlen5, Nat.sub_zero, List.range_succ_eq_map, List.map_cons, List.map_map]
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
            | some zz =>
              have h1 := (window?_info hw).1
              simp only [List.length_singleton] at h1
              omega
        let s3 := z.val.items[3]'(by omega)
        let s4 := z.val.items[4]'(by omega)
        have hget3 : z.val.items[3]? = some s3 := List.getElem?_eq_getElem (by omega)
        have hget4 : z.val.items[4]? = some s4 := List.getElem?_eq_getElem (by omega)
        by_cases hext3 : z0.extendsWith s3
        · by_cases hext4 : z0.extendsWith s4
          · have hC_nil : (carryNineRule CarryNineParams.default).ends 0 z.val.items [] 0 = [] := by
              apply ends_eq_nil_of_rank_none
              intro j
              rw [carryNine_default_rank_len_le_six (by omega), hseed0]
              by_cases hbad : j > z.val.items.length || j < 0 + 3
              · simp only [hbad, ↓reduceIte]
              · simp only [hbad, Bool.false_eq_true, ↓reduceIte]
                simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
                have hjc : j = 3 ∨ j = 4 ∨ j = 5 := by omega
                rcases hjc with rfl | rfl | rfl
                · simp only [hw0, hget3, decide_eq_false (not_not.mpr hext3), Bool.false_eq_true, ↓reduceIte]
                · cases hw4 : Center.window? z.val.items 0 4 with
                  | none => rfl
                  | some z4 =>
                    have hcore_eq : z4.core = z0.core := window?_same_start_core_eq hw4 hw0
                    have he4 : z4.extendsWith s4 := by
                      unfold Center.extendsWith; rw [hcore_eq]; exact hext4
                    simp only [hget4, decide_eq_false (not_not.mpr he4), Bool.false_eq_true, ↓reduceIte]
                · have hget5 : z.val.items[5]? = none := List.getElem?_eq_none (by omega)
                  simp [hget5]
            have htC : tC.val.cuts = [] := (emptyTower_unique (dir := dir) hC_nil).choose_spec.2 tC
            exact Or.inl (htC.trans htN.symm)
          · exfalso
            have ⟨_, _, _, hcov0⟩ := window?_info hw0
            have hmore0 : z0.more = [] := by
              have hlen3 : (z.val.items.extract 0 3).length = 3 := by
                simp only [List.extract, List.length_take, List.length_drop, hlen5]; omega
              rw [hcov0] at hlen3
              simp only [Center.cover, List.length_cons] at hlen3
              exact List.eq_nil_of_length_eq_zero (by omega)
            have hlist5 : z.val.items = [z0.a, z0.b, z0.c, s3, s4] := by
              have htake3 : z.val.items.take 3 = [z0.a, z0.b, z0.c] := by
                have hex3 : z.val.items.extract 0 3 = z.val.items.take 3 := by simp [List.extract]
                rw [← hex3, hcov0]; simp [Center.cover, hmore0]
              have hdrop3 : z.val.items.drop 3 = [s3, s4] := by
                apply List.ext_getElem (by simp [hlen5])
                intro idx h1 h2
                have hidxc : idx = 0 ∨ idx = 1 := by simp at h2; omega
                rcases hidxc with rfl | rfl
                · simp [s3]
                · simp [s4]
              have hsp := (List.take_append_drop 3 z.val.items).symm
              rw [htake3, hdrop3] at hsp
              simpa using hsp
            have hjoin34 : s3.zigEnd = s4.zigStart := by
              have hmem : (s3, s4) ∈ z.val.items.zip z.val.items.tail := by
                rw [hlist5]; simp
              exact z.property (s3, s4) hmem
            have hdir34 : s3.dir ≠ s4.dir := by
              have hch := z.val.alternating
              rw [hlist5] at hch
              have h1 := (List.isChain_cons_cons.mp hch).2
              have h2 := (List.isChain_cons_cons.mp h1).2
              have h3 := (List.isChain_cons_cons.mp h2).2
              exact (List.isChain_cons_cons.mp h3).1
            have hextr4 : extRun z.val.items 0 = 4 := by
              unfold extRun
              rw [List.drop_zero, hlist5]
              dsimp only
              rw [dite_eq_left_of_eq_true (eq_true z0.seed)]
              have he3_b : decide (overlaps ⟨(seedBounds z0.a z0.b z0.c).1,
                  (seedBounds z0.a z0.b z0.c).2, z0.seed⟩ s3.range) = true := decide_eq_true hext3
              have he4_b : decide (overlaps ⟨(seedBounds z0.a z0.b z0.c).1,
                  (seedBounds z0.a z0.b z0.c).2, z0.seed⟩ s4.range) = false := decide_eq_false hext4
              simp only [List.takeWhile_cons, he3_b, he4_b, ↓reduceIte, Bool.false_eq_true,
                List.length_cons, List.length_nil]
            have hw4_ex : ∃ z4 : Center A, Center.window? z.val.items 0 4 = some z4 ∧
                z4.start = 0 ∧ z4.stop = 4 ∧ z4.core = z0.core := by
              have hext_s3 : ∀ s ∈ [s3],
                  overlaps ⟨(seedBounds z0.a z0.b z0.c).1, (seedBounds z0.a z0.b z0.c).2, z0.seed⟩ s.range := by
                intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact hext3
              refine ⟨⟨0, z0.a, z0.b, z0.c, [s3], z0.seed, hext_s3⟩, ?_, rfl, rfl, rfl⟩
              unfold Center.window?
              have hex4 : z.val.items.extract 0 4 = [z0.a, z0.b, z0.c, s3] := by
                rw [hlist5]; rfl
              simp only [hlen5, show ¬ (4 > 5) by omega, ↓reduceIte, hex4,
                dite_eq_left_of_eq_true (eq_true z0.seed), dite_eq_left_of_eq_true (eq_true hext_s3)]
            obtain ⟨z4, hw4, hst4, hsp4, hcore4⟩ := hw4_ex
            have hcov4 : z.val.items.extract z4.start z4.stop = z4.cover := by
              rw [hst4, hsp4]; exact (window?_info hw4).2.2.2
            have hcases4 : z4.leavesUp s4 ∨ z4.leavesDown s4 := by
              have hno : ¬ overlaps z0.core s4.range := hext4
              unfold overlaps at hno
              have hco := z0.core.ordered
              have hso := s4.range.ordered
              by_cases h1 : z0.core.hi < s4.range.lo
              · exact Or.inl (by unfold Center.leavesUp strictAbove; rw [hcore4]; exact h1)
              · right
                unfold Center.leavesDown strictBelow
                rw [hcore4]
                by_contra h2
                exact hno (max_le (le_min hco (not_lt.mp h2)) (le_min (not_lt.mp h1) hso))
            have hth3 : z4.thirdAt s4.dir.flip z.val.items 3 = true := by
              rcases hcases4 with hlu | hld
              · have hdir3 : s3.dir = .up := by
                  cases hd3 : s3.dir with
                  | up => rfl
                  | down =>
                    exfalso
                    have hlo : z0.core.hi < s3.range.lo := by
                      have h1 : z0.core.hi < s4.range.lo := by
                        unfold Center.leavesUp strictAbove at hlu; rw [hcore4] at hlu; exact hlu
                      have h2 : s4.range.lo ≤ s4.zigStart := by
                        cases hd4' : s4.dir <;> simp [Seg.zigStart, hd4', s4.range.ordered]
                      have h3 : s3.zigEnd = s3.range.lo := by simp [Seg.zigEnd, hd3]
                      exact lt_of_lt_of_le h1 (le_trans h2 (hjoin34.symm.trans h3 ▸ le_rfl))
                    exact not_leavesUp_of_extendsWith hext3 hlo
                have hdir4 : s4.dir = .down := by
                  cases hd4 : s4.dir with
                  | down => rfl
                  | up => exact absurd (hdir3.trans hd4.symm) hdir34
                have hhi3 : z4.core.hi < s3.range.hi := by
                  have h1 : z4.core.hi < s4.range.lo := hlu
                  have h2 : s4.range.lo ≤ s4.range.hi := s4.range.ordered
                  have h3 : s4.zigStart = s4.range.hi := by simp [Seg.zigStart, hdir4]
                  have h4 : s3.zigEnd = s3.range.hi := by simp [Seg.zigEnd, hdir3]
                  exact lt_of_lt_of_le h1 (le_trans h2 (h3.symm.trans (hjoin34.symm.trans h4) ▸ le_rfl))
                have hbuy : z4.thirdBuyEvent s3 s4 := ⟨hhi3, hdir4, hlu⟩
                have hsh3 : z4.thirdShapeAt .up z.val.items 3 = true := by
                  unfold Center.thirdShapeAt
                  rw [hcov4, hget3, hget4, hsp4]
                  simp [hbuy]
                unfold Center.thirdAt Center.firstShapeIndex?
                rw [hst4, hsp4]
                simp [hdir4, Dir.flip, hsh3]
              · have hdir3 : s3.dir = .down := by
                  cases hd3 : s3.dir with
                  | down => rfl
                  | up =>
                    exfalso
                    have hhi : s3.range.hi < z0.core.lo := by
                      have h1 : s4.range.hi < z0.core.lo := by
                        unfold Center.leavesDown strictBelow at hld; rw [hcore4] at hld; exact hld
                      have h2 : s4.zigStart ≤ s4.range.hi := by
                        cases hd4' : s4.dir <;> simp [Seg.zigStart, hd4', s4.range.ordered]
                      have h3 : s3.zigEnd = s3.range.hi := by simp [Seg.zigEnd, hd3]
                      exact lt_of_le_of_lt (h3 ▸ hjoin34 ▸ h2) h1
                    exact not_leavesDown_of_extendsWith hext3 hhi
                have hdir4 : s4.dir = .up := by
                  cases hd4 : s4.dir with
                  | up => rfl
                  | down => exact absurd (hdir3.trans hd4.symm) hdir34
                have hlo3 : s3.range.lo < z4.core.lo := by
                  have h1 : s4.range.hi < z4.core.lo := hld
                  have h2 : s4.range.lo ≤ s4.range.hi := s4.range.ordered
                  have h3 : s4.zigStart = s4.range.lo := by simp [Seg.zigStart, hdir4]
                  have h4 : s3.zigEnd = s3.range.lo := by simp [Seg.zigEnd, hdir3]
                  exact lt_of_le_of_lt (le_trans (h4.symm.trans (hjoin34.trans h3) ▸ le_rfl) h2) h1
                have hsell : z4.thirdSellEvent s3 s4 := ⟨hlo3, hdir4, hld⟩
                have hsh3 : z4.thirdShapeAt .down z.val.items 3 = true := by
                  unfold Center.thirdShapeAt
                  rw [hcov4, hget3, hget4, hsp4]
                  simp [hsell]
                unfold Center.thirdAt Center.firstShapeIndex?
                rw [hst4, hsp4]
                simp [hdir4, Dir.flip, hsh3]
            have hfb5 : ∃ b : Bool, firstBreakOrExpand? z.val.items 0 false = some (4, b) := by
              unfold firstBreakOrExpand?
              rw [hextr4, Nat.zero_add, hw4]
              dsimp only [bind, Option.bind]
              rw [hsp4, hget4]
              dsimp only
              have hne4 : ¬ z4.extendsWith s4 := by
                unfold Center.extendsWith; rw [hcore4]; exact hext4
              rw [decide_eq_false hne4]
              simp only [Bool.false_eq_true, ↓reduceIte, hlen5]
              have hrange2 : (List.range (5 - (4 - 1))).map ((4 - 1) + ·) = [3, 4] := by decide
              rw [hrange2, List.findSome?_cons, hget3, hget4]
              dsimp only [bind, Option.bind]
              rw [hth3]
              simp only [↓reduceIte]
              have he3_4 : z4.extendsWith s3 := by
                unfold Center.extendsWith; rw [hcore4]; exact hext3
              have hnu := not_leavesUp_of_extendsWith he3_4
              have hnd := not_leavesDown_of_extendsWith he3_4
              cases hf : s4.dir.flip
              · simp only [decide_eq_false hnu, Bool.false_eq_true, ↓reduceIte]
                exact ⟨hasExpansionAfter z.val.items z4 3, rfl⟩
              · simp only [decide_eq_false hnd, Bool.false_eq_true, ↓reduceIte]
                exact ⟨hasExpansionAfter z.val.items z4 3, rfl⟩
            have honline : ∃ b : Bool, firstOnlineBreakOrExpand? z.val.items 0 false = some (4, b) := by
              unfold firstOnlineBreakOrExpand?
              rw [hlen5, List.range_succ, List.findSome?_append, List.findSome?_singleton]
              have hprev : (List.range 5).findSome?
                  (fun t => firstBreakOrExpand? (z.val.items.take t) 0 false) = none := by
                rw [List.findSome?_eq_none_iff]
                intro t ht
                have hlt : t ≤ 4 := by have := List.mem_range.mp ht; omega
                cases hfb : firstBreakOrExpand? (z.val.items.take t) 0 false with
                | none => rfl
                | some pair =>
                  exfalso
                  obtain ⟨zz, kk, _, _, hk3, hk1, _⟩ := firstBreakOrExpand?_some_k_bounds hfb
                  have hlt_t : (z.val.items.take t).length ≤ 4 := by simp only [List.length_take]; omega
                  omega
              rw [hprev]
              have htake5 : z.val.items.take 5 = z.val.items := List.take_of_length_le (by omega)
              rw [htake5]
              obtain ⟨b, hb⟩ := hfb5
              exact ⟨b, by simp [hb]⟩
            have hcomp4 : completesUncapped z.val.items 0 4 = true := by
              unfold completesUncapped
              rw [hseed0]
              obtain ⟨b, hb⟩ := honline
              simp [hb]
            have hmem4 : (4, 0) ∈ noCapRule.ends 0 z.val.items [] 0 :=
              ranked_mem noCapRule (by omega) (by omega) (by simp [noCapRule, hcomp4])
            rw [hN_nil] at hmem4
            simp at hmem4
        · have hC_0 : (carryNineRule CarryNineParams.default).ends 0 z.val.items [] 0 = [(3, 0)] := by
            apply ends_eq_singleton_of_unique_rank (by omega) (by omega)
            · rw [carryNine_default_rank_len_le_six (by omega), hseed0]
              have hnotbad : (decide (3 > z.val.items.length) || decide (3 < 0 + 3)) = false := by
                simp [hlen5]
              simp only [hnotbad, Bool.false_eq_true, ↓reduceIte, hw0, hget3, decide_eq_true hext3]
            · intro j' _ _ hne'
              rw [carryNine_default_rank_len_le_six (by omega), hseed0] at hne'
              by_cases hbad : j' > z.val.items.length || j' < 0 + 3
              · simp [hbad] at hne'
              · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hne'
                simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbad
                by_cases hj3 : j' = 3
                · exact hj3
                · exfalso
                  have hj_ge4 : 4 ≤ j' := by omega
                  cases hw' : Center.window? z.val.items 0 j' with
                  | none => simp [hw'] at hne'
                  | some z' =>
                    have hcore_eq : z'.core = z0.core := window?_same_start_core_eq hw' hw0
                    have hmem3 : s3 ∈ z.val.items.extract 0 j' :=
                      getElem?_mem_extract (by omega) (by omega) hget3
                    rw [(window?_info hw').2.2.2] at hmem3
                    have he3' := cover_mem_extendsWith z' hmem3
                    apply hext3
                    unfold Center.extendsWith
                    rw [← hcore_eq]
                    exact he3'
          have hC_3 : (carryNineRule CarryNineParams.default).ends 0 z.val.items [0] 3 = [] := by
            apply ends_eq_nil_of_rank_none
            intro j'
            rw [carryNine_default_rank_len_le_six (by omega)]
            cases hfs : firstSeedFrom z.val.items 3 with
            | none => rfl
            | some seed =>
              have hi := Chan.Proofs.InterfaceLaws.firstSeedFrom_info hfs
              cases hw : Center.window? z.val.items seed (seed + 3) with
              | none => simp [hw] at hi
              | some zz =>
                have h1 := (window?_info hw).1
                have := hi.1
                omega
          have htC : tC.val.cuts = [[0, 3]] :=
            single_row_localCanonical_cuts (by omega) (by omega) hC_0 hC_3 hC_top tC
          exact Or.inr (Or.inl (htC.trans htS.symm))

/-- 三者均非空口径下界：在任意长度不超过 6 的交替段列与任意粗化方向策略 `dir` 下，
若不设上限规则的现行局部规范塔（`LocalCanonicalDecomp`）切点非空（`tN.val.cuts ≠ []`），
则其切点必与默认九段规则 `carryNineRule CarryNineParams.default` 的现行局部规范塔切点相等（`tC.val.cuts = tN.val.cuts`；
本陈述直接给此等式，由此排除三者均非空且两两不同）。 -/
theorem three_rules_no_all_nonempty_separation_len_le_six {A : Type} [LinearOrder A]
    (dir : CoarseDirPolicy) {base : AltSeq A} (hlen : base.items.length ≤ 6)
    (tC : LocalCanonicalDecomp (carryNineRule CarryNineParams.default) dir base)
    (tN : LocalCanonicalDecomp noCapRule dir base)
    (hne : tN.val.cuts ≠ []) :
    tC.val.cuts = tN.val.cuts :=
  len_le_six_nocap_nonempty_eq_carry dir hlen tC tN hne

/-! ## 五、空塔与无旧塔负面结果的一般结构陈述 -/

/-- 对任意首三段不成核（`Center.window? base.items 0 3 = none`）的交替段列、任意委托子规则 `sub` 与任意粗化方向策略 `dir`，
目标深度 0 同级别规则 `sameLevelRule 0 sub` 的任意合法塔（`ValidDecomp t = true`）切点均为 `[]`，
且存在切点为 `[]` 的现行局部规范塔（`LocalCanonicalDecomp`），并且任一现行局部规范塔切点均为 `[]`。 -/
theorem sameLevel_zero_unseeded_head_local_empty {P : Type u} [LinearOrder P]
    (sub : BlockRule.{u}) (dir : CoarseDirPolicy) {base : AltSeq P}
    (hno : Center.window? base.items 0 3 = none) :
    (∀ t : LevelTower (sameLevelRule 0 sub) dir base, ValidDecomp t = true → t.cuts = []) ∧
    (∃ a : LocalCanonicalDecomp (sameLevelRule 0 sub) dir base,
      a.val.cuts = [] ∧ ∀ b : LocalCanonicalDecomp (sameLevelRule 0 sub) dir base, b.val.cuts = []) := by
  have hnil := sameLevel_zero_ends_nil_of_window_none sub hno []
  exact ⟨validDecomp_cuts_nil_of_ends_nil hnil, emptyTower_unique hnil⟩

/-- 若交替段列首三段不成核（`Center.window? base.items 0 3 = none`），
且存在位置 `i < base.items.length` 使 `(Center.window? base.items i (i + 3)).isSome = true`，
则对任意委托子规则 `sub` 与任意粗化方向策略 `dir`，
目标深度 0 同级别规则 `sameLevelRule 0 sub` 不存在旧全起点规范塔（`¬ Nonempty (LegacyAllStartsDecomp (sameLevelRule 0 sub) dir base)`，
即无塔而非空塔）。 -/
theorem sameLevel_zero_unseeded_head_with_later_seed_no_legacy {P : Type u} [LinearOrder P]
    (sub : BlockRule.{u}) (dir : CoarseDirPolicy) {base : AltSeq P}
    (hno : Center.window? base.items 0 3 = none)
    {i : Nat} (hi : i < base.items.length)
    (hlater : (Center.window? base.items i (i + 3)).isSome = true) :
    ¬ Nonempty (LegacyAllStartsDecomp (sameLevelRule 0 sub) dir base) := by
  let t := emptyTower (sameLevelRule 0 sub) dir base
  have hnil := sameLevel_zero_ends_nil_of_window_none sub hno []
  have hnew : IsLocalCanonical t = true := (emptyTower_checks (dir := dir) hnil).2
  have hnotold : IsLegacyAllStartsCanonical t = false := by
    cases hw : Center.window? base.items i (i + 3) with
    | none => simp [hw] at hlater
    | some z =>
      have hle : i + 3 ≤ base.items.length := (window?_info hw).1
      have hrank : (sameLevelRule 0 sub).rank 0 base.items [] i (i + 3) = some 0 := by
        simp [sameLevelRule, hw]
      have hmem : (i + 3, 0) ∈ (sameLevelRule 0 sub).ends 0 base.items [] i :=
        ranked_mem (sameLevelRule 0 sub) (by omega) hle hrank
      have hne : ((sameLevelRule 0 sub).ends 0 base.items [] i).isEmpty = false := by
        cases he : (sameLevelRule 0 sub).ends 0 base.items [] i with
        | nil => rw [he] at hmem; simp at hmem
        | cons _ _ => rfl
      simp only [t, emptyTower, IsLegacyAllStartsCanonical, LevelTower.stages?, LevelTower.cuts,
        List.map_nil, realize, List.zipIdx_nil, List.all_nil, List.length_nil, Stage.bottom,
        Bool.true_and]
      exact List.all_eq_false.mpr ⟨i, List.mem_range.mpr hi, by simp [hne]⟩
  exact no_legacy_of_local_not_legacy t hnew hnotold

/-- 在任意长度不超过 4 的段列 `xs` 上，不设上限规则 `noCapRule` 在任意层深 `k`、历史 `past` 与起止下标 `i`、
`j` 处的评分 `noCapRule.rank k xs past i j` 恒为 `none`。 -/
theorem nocap_rank_none_of_len_le_four {A : Type} [LinearOrder A]
    {xs : List (Seg A)} (hlen : xs.length ≤ 4)
    (k : Nat) (past : List Nat) (i j : Nat) :
    noCapRule.rank k xs past i j = none :=
  nocap_rank_none_of_len_le_4 hlen k past i j

/-- 在任意长度不超过 4 的交替段列 `base` 与任意粗化方向策略 `dir` 下，
不设上限规则 `noCapRule` 的任意合法塔（`ValidDecomp t = true`）切点均为 `[]`，
且在现行局部规范性（`LocalCanonicalDecomp`）与旧全起点规范性（`LegacyAllStartsDecomp`）下均存在切点为 `[]` 的空塔，
并且各自任一规范塔的切点均为 `[]`。 -/
theorem nocap_empty_canonical_of_len_le_four {A : Type} [LinearOrder A]
    (dir : CoarseDirPolicy) {base : AltSeq A} (hlen : base.items.length ≤ 4) :
    (∀ t : LevelTower noCapRule dir base, ValidDecomp t = true → t.cuts = []) ∧
    (∃ a : LocalCanonicalDecomp noCapRule dir base,
      a.val.cuts = [] ∧ ∀ b : LocalCanonicalDecomp noCapRule dir base, b.val.cuts = []) ∧
    (∃ a : LegacyAllStartsDecomp noCapRule dir base,
      a.val.cuts = [] ∧ ∀ b : LegacyAllStartsDecomp noCapRule dir base, b.val.cuts = []) := by
  have hall : ∀ i : Nat, noCapRule.ends 0 base.items [] i = [] :=
    fun i => ends_eq_nil_of_rank_none (nocap_rank_none_of_len_le_four hlen 0 [] i)
  exact ⟨validDecomp_cuts_nil_of_ends_nil (hall 0),
    emptyTower_unique (hall 0),
    emptyTower_legacy_unique hall⟩

/-! ## 六、塔的移位（`DepthShiftRank` 与 `DepthShiftAgreement`） -/

/-- 不设上限规则对任意移位深度 `k` 自身满足 `DepthShiftRank noCapRule noCapRule k`。 -/
theorem nocap_depthShiftRank (k : Nat) :
    DepthShiftRank noCapRule noCapRule k := by
  intro _ _ _ _ _ _ _
  rfl

/-- 不设上限规则对任意移位深度 `k` 自身满足 `DepthShiftAgreement noCapRule noCapRule k`。 -/
theorem nocap_depthShiftAgreement (k : Nat) :
    DepthShiftAgreement noCapRule noCapRule k := by
  intro _ _ _ _ _ _ _
  exact ⟨rfl, rfl⟩

/-- 同级别规则保持绝对目标深度 `d` 不平移时，对任意正移位深度 `0 < k` 与任意委托子规则 `sub`，
均不满足 `DepthShiftRank (sameLevelRule d sub) (sameLevelRule d sub) k`。 -/
theorem sameLevel_unshifted_not_depthShiftRank (d k : Nat) (sub : BlockRule.{u})
    (hk : 0 < k) :
    ¬ DepthShiftRank (sameLevelRule d sub) (sameLevelRule d sub) k := by
  intro hshift
  let s : Seg PUnit.{u + 1} :=
    Seg.ofBounds .up ⟨PUnit.unit, PUnit.unit, le_rfl⟩ ⟨0, 1, Nat.le_succ 0⟩
      PUnit.unit PUnit.unit ⟨le_rfl, le_rfl⟩ ⟨le_rfl, le_rfl⟩
  let xs : List (Seg PUnit.{u + 1}) := [s, s, s]
  have hwin : (Center.window? xs 0 3).isSome = true := by
    unfold Center.window?
    have hex : xs.extract 0 3 = [s, s, s] := rfl
    have hsb : (seedBounds s s s).1 ≤ (seedBounds s s s).2 := le_rfl
    have hext : ∀ x ∈ ([] : List (Seg PUnit.{u + 1})),
        overlaps ⟨(seedBounds s s s).1, (seedBounds s s s).2, hsb⟩ x.range := by simp
    simp only [xs, List.length_cons, List.length_nil, show ¬ (3 > 3) by omega, ↓reduceIte,
      hex, dite_eq_left_of_eq_true (eq_true hsb), dite_eq_left_of_eq_true (eq_true hext),
      Option.isSome_some]
  have heq := hshift (A := PUnit.{u + 1}) d xs [] 0 3
  have hlt1 : ¬ (d < d) := Nat.lt_irrefl d
  have hlt2 : ¬ (k + d < d) := by omega
  have hne : (k + d == d) = false := beq_false_of_ne (by omega)
  simp only [sameLevelRule, hlt1, hlt2, ↓reduceIte, beq_self_eq_true, Bool.true_and,
    Nat.zero_add, hwin, hne, Bool.false_and, Bool.false_eq_true] at heq
  cases heq

/-- 当 `k ≤ d` 且重起委托子规则 `subRestart` 对任意严格低于 `d - k` 的局部深度 `j`（以及任意线序载体、段列、
历史与起止下标）满足 `subRestart.rank j xs past i stop = sub.rank (k + j) xs past i stop` 时，
平移目标深度后的同级别规则满足 `DepthShiftRank (sameLevelRule d sub) (sameLevelRule (d - k) subRestart) k`。 -/
theorem sameLevel_shifted_depthShiftRank_of_lt
    (d k : Nat) (hk : k ≤ d) (sub subRestart : BlockRule.{u})
    (hsub : ∀ {A : Type u} [LinearOrder A] (j : Nat) (xs : List (Seg A)) (past : List Nat)
      (i stop : Nat), j < d - k → subRestart.rank j xs past i stop = sub.rank (k + j) xs past i stop) :
    DepthShiftRank (sameLevelRule d sub) (sameLevelRule (d - k) subRestart) k := by
  intro A _ j xs past i stop
  by_cases hlt : j < d - k
  · have hlt' : k + j < d := by omega
    simp only [sameLevelRule, hlt, hlt', ↓reduceIte]
    exact hsub j xs past i stop hlt
  · have hlt' : ¬ (k + j < d) := by omega
    have hbeq : (j == d - k) = (k + j == d) := by
      by_cases heq : j = d - k
      · have heq' : k + j = d := by omega
        rw [heq', heq]; simp
      · have heq' : k + j ≠ d := by omega
        simp [beq_false_of_ne heq, beq_false_of_ne heq']
    simp only [sameLevelRule, hlt, hlt', ↓reduceIte, hbeq]

/-- 当 `k ≤ d` 且委托规则满足 `DepthShiftRank sub subRestart k` 时，
平移目标深度后的同级别规则满足 `DepthShiftRank (sameLevelRule d sub) (sameLevelRule (d - k) subRestart) k`。 -/
theorem sameLevel_shifted_depthShiftRank
    (d k : Nat) (hk : k ≤ d) (sub subRestart : BlockRule.{u})
    (hsub : DepthShiftRank sub subRestart k) :
    DepthShiftRank (sameLevelRule d sub) (sameLevelRule (d - k) subRestart) k :=
  sameLevel_shifted_depthShiftRank_of_lt d k hk sub subRestart
    (fun j xs past i stop _ => hsub j xs past i stop)

/-- 当 `k ≤ d` 且委托子规则满足 `DepthShiftAgreement sub subRestart k` 时，
平移目标深度后的同级别规则满足 `DepthShiftAgreement (sameLevelRule d sub) (sameLevelRule (d - k) subRestart) k`。 -/
theorem sameLevel_shifted_depthShiftAgreement
    (d k : Nat) (hk : k ≤ d) (sub subRestart : BlockRule.{u})
    (hsub : DepthShiftAgreement sub subRestart k) :
    DepthShiftAgreement (sameLevelRule d sub) (sameLevelRule (d - k) subRestart) k := by
  intro A _ j xs past i stop
  by_cases hlt : j < d - k
  · have hlt' : k + j < d := by omega
    simp only [sameLevelRule, hlt, hlt', ↓reduceIte]
    exact hsub j xs past i stop
  · have hlt' : ¬ (k + j < d) := by omega
    have hbeq : (j == d - k) = (k + j == d) := by
      by_cases heq : j = d - k
      · have heq' : k + j = d := by omega
        rw [heq', heq]; simp
      · have heq' : k + j ≠ d := by omega
        simp [beq_false_of_ne heq, beq_false_of_ne heq']
    simp only [sameLevelRule, hlt, hlt', ↓reduceIte, hbeq, and_self]

/-- 当移位深度恰好等于目标深度 `d` 时，平移至目标深度 0 的同级别规则对任意委托子规则均满足
`DepthShiftAgreement (sameLevelRule d sub) (sameLevelRule 0 subRestart) d`。 -/
theorem sameLevel_shifted_to_zero_depthShiftAgreement
    (d : Nat) (sub subRestart : BlockRule.{u}) :
    DepthShiftAgreement (sameLevelRule d sub) (sameLevelRule 0 subRestart) d := by
  intro A _ j xs past i stop
  have hlt1 : ¬ (j < 0) := Nat.not_lt_zero j
  have hlt2 : ¬ (d + j < d) := by omega
  have hbeq : (j == 0) = (d + j == d) := by
    by_cases hj : j = 0
    · rw [hj]; simp
    · have hne : d + j ≠ d := by omega
      simp [beq_false_of_ne hj, beq_false_of_ne hne]
  simp only [sameLevelRule, hlt1, hlt2, ↓reduceIte, hbeq, and_self]

/-- 当 `k ≤ d` 时，委托不设上限规则的同级别规则平移目标深度为 `d - k` 后满足 `DepthShiftRank`。 -/
theorem sameLevel_shifted_nocap_depthShiftRank (d k : Nat) (hk : k ≤ d) :
    DepthShiftRank (sameLevelRule d noCapRule) (sameLevelRule (d - k) noCapRule) k :=
  sameLevel_shifted_depthShiftRank d k hk noCapRule noCapRule (nocap_depthShiftRank k)

/-- 当 `k ≤ d` 时，委托任意参数九段规则的同级别规则平移目标深度为 `d - k` 后满足 `DepthShiftRank`。 -/
theorem sameLevel_shifted_carry_depthShiftRank (d k : Nat) (hk : k ≤ d) (p : CarryNineParams) :
    DepthShiftRank (sameLevelRule d (carryNineRule p)) (sameLevelRule (d - k) (carryNineRule p)) k :=
  sameLevel_shifted_depthShiftRank d k hk (carryNineRule p) (carryNineRule p)
    (fun _ _ _ _ _ => rfl)

/-- 当移位深度严格超过目标深度（`d < k`）时，对任意委托子规则 `sub`，
同级别规则 `sameLevelRule d sub` 与静默规则 `silentRule` 满足 `DepthShiftAgreement (sameLevelRule d sub) silentRule k`（即对任意局部深度 `j`，
在深度 `k + j` 处评分恒为 `none`、确认标志恒为 `false`）。 -/
theorem sameLevel_past_target_depthShiftAgreement (d k : Nat) (hk : d < k) (sub : BlockRule.{u}) :
    DepthShiftAgreement (sameLevelRule d sub) (silentRule.{u}) k := by
  intro A _ j xs past i stop
  have hlt : ¬ (k + j < d) := by omega
  have hne : (k + j == d) = false := beq_false_of_ne (by omega)
  simp only [sameLevelRule, silentRule, hlt, hne, ↓reduceIte, Bool.false_and, Bool.false_eq_true,
    and_self]

end

end Chan.Proofs.SameLevelNoCapBasics
