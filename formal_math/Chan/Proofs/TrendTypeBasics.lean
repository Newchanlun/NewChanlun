module

public import Chan.Defs.Level.TrendType
public import Chan.Defs.Level.CarryNine
public import Chan.Defs.Alt.Zigzag
import Chan.Proofs.OrderIntervals
import Chan.Proofs.AltBasics
import Chan.Proofs.CenterBasics
import Chan.Proofs.InterfaceLaws

/-! # 走势类型基础定理

本文件收录 `Chan.Defs.Level.TrendType` 相关的辅助定义与定理，涵盖以下主题：
1. 盘整、上涨与下跌的几何谓词、`finishedDual` 对偶构造与有分类完成块链定义；
2. `classifyTrend` 各分支及有值与无值的充要条件，以及相邻教义外缘重叠、方向混杂时的无值充分条件；
3. 三类几何刻画条件的互斥性与 `classifyTrend` 有值时的分类唯一性；
4. 完成块判为上涨或下跌时的跨度下界，以及 `TrendFormingProspect` 的观测切点下界；
5. `TrendKind.dual`、`finishedDual`、`classifyTrend` 与 `TrendFormingProspect` 的多空对偶性质；
6. 有限段列上的有分类完成块链存在性、`classifyTrend` 有值时的跨度下界、有限后继完成块存在性，以及三段或三连续块构成中枢窗口的充要条件；
7. 相邻两枢满足 `expandsWith` 时的无值充分条件。 -/

namespace Chan.Proofs.TrendTypeBasics

open Chan.Defs Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level

universe u

variable {P : Type u} [LinearOrder P]

@[expose] public section

/-! ## 辅助定义 -/

/-- 盘整的几何刻画：完成块恰含一个同级中枢。 -/
def IsConsolidation {xs : List (Seg P)} (b : Finished xs) : Prop :=
  b.centers.length = 1

/-- 上涨趋势的几何刻画：完成块至少含两个中枢，且相邻中枢的教义外缘 `zZone.hull` 逐对满足 `gapUp`。 -/
def IsUptrend {xs : List (Seg P)} (b : Finished xs) : Prop :=
  2 ≤ b.centers.length ∧ b.centers.IsChain (fun a c => gapUp a.zZone.hull c.zZone.hull)

/-- 下跌趋势的几何刻画：完成块至少含两个中枢，且相邻中枢的教义外缘 `zZone.hull` 逐对满足 `gapDown`。 -/
def IsDowntrend {xs : List (Seg P)} (b : Finished xs) : Prop :=
  2 ≤ b.centers.length ∧ b.centers.IsChain (fun a c => gapDown a.zZone.hull c.zZone.hull)

private theorem dual_start_eq (z : Center P) :
    z.dual.start = z.start := rfl

private theorem dual_cover_eq (z : Center P) :
    z.dual.cover = z.cover.map dualSeg := rfl

private theorem dual_stop_eq (z : Center P) :
    z.dual.stop = z.stop := by
  simp [Center.stop, dual_start_eq, dual_cover_eq]

private theorem extract_map_eq {α β : Type _} (g : α → β) (xs : List α) (i j : Nat) :
    (xs.map g).extract i j = (xs.extract i j).map g := by
  simp [List.extract, List.map_drop, List.map_take]

private theorem canSeedCenter_map_dualSeg (xs : List (Seg P)) (i : Nat) :
    CanSeedCenter (xs.map dualSeg) i = CanSeedCenter xs i := by
  unfold CanSeedCenter
  simp only [List.getElem?_map]
  cases ha : xs[i]? with
  | none => rfl
  | some a =>
    cases hb : xs[i + 1]? with
    | none => rfl
    | some b =>
      cases hc : xs[i + 2]? with
      | none => rfl
      | some c =>
        simp only [Option.map_some, Center.seedBounds, dualSeg, dualBar,
          ← toDual_min, ← toDual_max, OrderDual.toDual_le_toDual]
        by_cases h : max (max a.range.lo b.range.lo) c.range.lo ≤ min (min a.range.hi b.range.hi) c.range.hi <;>
          simp [h]

/-- 完成块的价格与方向对偶：起止边界不变，段列经 `dualSeg` 逐项取对偶，中枢列表经 `Center.dual` 逐项取对偶。 -/
def finishedDual {xs : List (Seg P)} (b : Finished xs) : Finished (xs.map dualSeg) where
  first := b.first
  stop := b.stop
  bounded := ⟨b.bounded.1, by simpa using b.bounded.2⟩
  centers := b.centers.map Center.dual
  inside := by
    intro z' hz'
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hz'
    obtain ⟨h1, h2, h3⟩ := b.inside z hz
    refine ⟨?_, ?_, ?_⟩
    · simpa [dual_start_eq] using h1
    · simpa [dual_stop_eq] using h2
    · rw [dual_start_eq, dual_stop_eq, extract_map_eq, h3, dual_cover_eq]
  ordered := by
    refine List.Pairwise.map Center.dual ?_ b.ordered
    intro a c hac
    simpa [dual_start_eq, dual_stop_eq] using hac
  accounted := by
    intro i hi hfi hi3 hseed
    rw [canSeedCenter_map_dualSeg] at hseed
    have hacc := b.accounted i hi hfi hi3 hseed
    rw [List.any_map]
    simpa only [Function.comp_def, dual_start_eq, dual_stop_eq] using hacc

/-- 有限段列上的有分类完成块连接：块列非空，首块起于 `0`，末块止于 `xs.length`，相邻块首尾相接，且每块的 `classifyTrend` 有值。 -/
def IsClassifiedChain (xs : List (Seg P)) (blocks : List (Finished xs)) : Prop :=
  blocks ≠ [] ∧
  blocks.head?.map Finished.first = some 0 ∧
  blocks.getLast?.map Finished.stop = some xs.length ∧
  blocks.IsChain (fun a b => a.stop = b.first) ∧
  ∀ b ∈ blocks, (classifyTrend b).isSome = true

end

public section

private theorem isChain_iff_forall_zip_tail {α : Type _} (R : α → α → Prop) (l : List α) :
    l.IsChain R ↔ ∀ p ∈ l.zip l.tail, R p.1 p.2 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      simp only [List.isChain_cons_cons, List.tail_cons, List.zip_cons_cons,
        List.mem_cons, forall_eq_or_imp]
      exact and_congr_right fun _ => ih

private theorem zip_tail_all_eq_true_iff_isChain {α : Type _} (R : α → α → Prop)
    [DecidableRel R] (l : List α) :
    (l.zip l.tail).all (fun p => decide (R p.1 p.2)) = true ↔ l.IsChain R := by
  rw [List.all_eq_true, isChain_iff_forall_zip_tail]
  simp

/-! ## 一、`classifyTrend` 各分支与有值、无值的判定条件 -/

/-- 完成块被 `classifyTrend` 判为盘整，当且仅当它恰含一个中枢。 -/
theorem classifyTrend_eq_consolidation_iff {xs : List (Seg P)} (b : Finished xs) :
    classifyTrend b = some .consolidation ↔ IsConsolidation b := by
  unfold classifyTrend IsConsolidation
  cases h : b.centers with
  | nil => simp
  | cons c1 rest =>
    cases rest with
    | nil => simp
    | cons c2 rest2 =>
      dsimp only
      split_ifs <;> simp

/-- 完成块被 `classifyTrend` 判为上涨，当且仅当它至少含两个中枢且相邻中枢教义外缘 `zZone.hull` 逐对满足 `gapUp`；
该刻画只比较中枢个数与相邻中枢的 `zZone.hull`，不约束成核三段方向。 -/
theorem classifyTrend_eq_uptrend_iff {xs : List (Seg P)} (b : Finished xs) :
    classifyTrend b = some .uptrend ↔ IsUptrend b := by
  unfold classifyTrend IsUptrend
  cases h : b.centers with
  | nil => simp
  | cons c1 rest =>
    cases rest with
    | nil => simp
    | cons c2 rest2 =>
      dsimp only
      have hlen : 2 ≤ (c1 :: c2 :: rest2).length := by simp
      simp only [hlen, true_and]
      rw [← zip_tail_all_eq_true_iff_isChain (fun a c : Center P => gapUp a.zZone.hull c.zZone.hull)]
      split_ifs with hu hd
      · simp only [hu]
      · simp only [hu, reduceCtorEq, Option.some.injEq]
      · simp only [hu, reduceCtorEq]

/-- 完成块被 `classifyTrend` 判为下跌，当且仅当它至少含两个中枢且相邻中枢教义外缘 `zZone.hull` 逐对满足 `gapDown`；
该刻画只比较中枢个数与相邻中枢的 `zZone.hull`，不约束成核三段方向。 -/
theorem classifyTrend_eq_downtrend_iff {xs : List (Seg P)} (b : Finished xs) :
    classifyTrend b = some .downtrend ↔ IsDowntrend b := by
  unfold classifyTrend IsDowntrend
  cases h : b.centers with
  | nil => simp
  | cons c1 rest =>
    cases rest with
    | nil => simp
    | cons c2 rest2 =>
      dsimp only
      have hlen : 2 ≤ (c1 :: c2 :: rest2).length := by simp
      simp only [hlen, true_and]
      rw [← zip_tail_all_eq_true_iff_isChain (fun a c : Center P => gapDown a.zZone.hull c.zZone.hull)]
      split_ifs with hu hd
      · simp only [Option.some.injEq, reduceCtorEq, false_iff]
        intro hdn
        have h1 : gapUp c1.zZone.hull c2.zZone.hull :=
          of_decide_eq_true (List.all_eq_true.mp hu (c1, c2) (by simp))
        have h2 : gapDown c1.zZone.hull c2.zZone.hull :=
          of_decide_eq_true (List.all_eq_true.mp hdn (c1, c2) (by simp))
        exact Chan.Proofs.OrderIntervals.gapUp_not_gapDown h1 h2
      · simp only [hd]
      · simp only [hd, reduceCtorEq]

/-- `classifyTrend b` 有值，当且仅当 `b` 满足盘整、上涨或下跌三条几何刻画条件之一。 -/
theorem classifyTrend_isSome_iff {xs : List (Seg P)} (b : Finished xs) :
    (classifyTrend b).isSome = true ↔
      IsConsolidation b ∨ IsUptrend b ∨ IsDowntrend b := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | consolidation => exact Or.inl ((classifyTrend_eq_consolidation_iff b).mp hk)
    | uptrend => exact Or.inr (Or.inl ((classifyTrend_eq_uptrend_iff b).mp hk))
    | downtrend => exact Or.inr (Or.inr ((classifyTrend_eq_downtrend_iff b).mp hk))
  · rintro (h | h | h)
    · exact ⟨.consolidation, (classifyTrend_eq_consolidation_iff b).mpr h⟩
    · exact ⟨.uptrend, (classifyTrend_eq_uptrend_iff b).mpr h⟩
    · exact ⟨.downtrend, (classifyTrend_eq_downtrend_iff b).mpr h⟩

/-- `classifyTrend b = none`，当且仅当 `b` 不含中枢，或者至少含两个中枢但相邻教义外缘既不全满足 `gapUp` 也不全满足 `gapDown`。 -/
theorem classifyTrend_eq_none_iff {xs : List (Seg P)} (b : Finished xs) :
    classifyTrend b = none ↔
      b.centers = [] ∨
        (2 ≤ b.centers.length ∧
          ¬ b.centers.IsChain (fun a c => gapUp a.zZone.hull c.zZone.hull) ∧
          ¬ b.centers.IsChain (fun a c => gapDown a.zZone.hull c.zZone.hull)) := by
  unfold classifyTrend
  cases h : b.centers with
  | nil => simp
  | cons c1 rest =>
    cases rest with
    | nil => simp
    | cons c2 rest2 =>
      dsimp only
      have hlen : 2 ≤ (c1 :: c2 :: rest2).length := by simp
      simp only [reduceCtorEq, false_or, hlen, true_and]
      rw [← zip_tail_all_eq_true_iff_isChain (fun a c : Center P => gapUp a.zZone.hull c.zZone.hull),
        ← zip_tail_all_eq_true_iff_isChain (fun a c : Center P => gapDown a.zZone.hull c.zZone.hull)]
      split_ifs with hu hd
      · exact iff_of_false (by simp) (fun h => h.1 hu)
      · exact iff_of_false (by simp) (fun h => h.2 hd)
      · exact iff_of_true rfl ⟨hu, hd⟩

private theorem len_ge_two_of_mem_zip_tail {α : Type _} {l : List α} {a b : α}
    (h : (a, b) ∈ l.zip l.tail) : 2 ≤ l.length := by
  cases l with
  | nil => simp at h
  | cons _ t =>
    cases t with
    | nil => simp at h
    | cons _ _ => simp

/-- 若完成块中存在相邻两枢的教义外缘 `zZone.hull` 重叠（含端点相触），则 `classifyTrend b = none`。 -/
theorem classifyTrend_eq_none_of_adjacent_overlaps {xs : List (Seg P)} (b : Finished xs)
    {z1 z2 : Center P} (hmem : (z1, z2) ∈ b.centers.zip b.centers.tail)
    (hov : overlaps z1.zZone.hull z2.zZone.hull) :
    classifyTrend b = none := by
  rw [classifyTrend_eq_none_iff]
  right
  obtain ⟨hnu, hnd⟩ := (Chan.Proofs.OrderIntervals.overlaps_iff_not_gap _ _).mp hov
  refine ⟨len_ge_two_of_mem_zip_tail hmem, ?_, ?_⟩
  · intro hup
    exact hnu ((isChain_iff_forall_zip_tail _ _).mp hup (z1, z2) hmem)
  · intro hdn
    exact hnd ((isChain_iff_forall_zip_tail _ _).mp hdn (z1, z2) hmem)

/-- 若完成块中既有相邻两枢教义外缘满足 `gapUp`，又有相邻两枢教义外缘满足 `gapDown`（方向混杂），则 `classifyTrend b = none`。 -/
theorem classifyTrend_eq_none_of_mixed_direction {xs : List (Seg P)} (b : Finished xs)
    {u1 u2 d1 d2 : Center P}
    (huMem : (u1, u2) ∈ b.centers.zip b.centers.tail)
    (hdMem : (d1, d2) ∈ b.centers.zip b.centers.tail)
    (hup : gapUp u1.zZone.hull u2.zZone.hull)
    (hdn : gapDown d1.zZone.hull d2.zZone.hull) :
    classifyTrend b = none := by
  rw [classifyTrend_eq_none_iff]
  right
  refine ⟨len_ge_two_of_mem_zip_tail huMem, ?_, ?_⟩
  · intro hallUp
    have hdUp : gapUp d1.zZone.hull d2.zZone.hull :=
      (isChain_iff_forall_zip_tail _ _).mp hallUp (d1, d2) hdMem
    exact Chan.Proofs.OrderIntervals.gapUp_not_gapDown hdUp hdn
  · intro hallDn
    have huDn : gapDown u1.zZone.hull u2.zZone.hull :=
      (isChain_iff_forall_zip_tail _ _).mp hallDn (u1, u2) huMem
    exact Chan.Proofs.OrderIntervals.gapUp_not_gapDown hup huDn

/-! ## 二、三类几何刻画互斥与有值时的唯一分类 -/

/-- 盘整、上涨与下跌三条几何刻画条件在任意完成块上两两互斥。 -/
theorem trendKind_clauses_pairwise_disjoint {xs : List (Seg P)} (b : Finished xs) :
    ¬ (IsConsolidation b ∧ IsUptrend b) ∧
    ¬ (IsConsolidation b ∧ IsDowntrend b) ∧
    ¬ (IsUptrend b ∧ IsDowntrend b) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hc, hu⟩
    unfold IsConsolidation at hc
    unfold IsUptrend at hu
    omega
  · rintro ⟨hc, hd⟩
    unfold IsConsolidation at hc
    unfold IsDowntrend at hd
    omega
  · rintro ⟨hu, hd⟩
    unfold IsUptrend at hu
    unfold IsDowntrend at hd
    cases h : b.centers with
    | nil => simp [h] at hu
    | cons c1 rest =>
      cases rest with
      | nil => simp [h] at hu
      | cons c2 rest2 =>
        rw [h] at hu hd
        have h1 : gapUp c1.zZone.hull c2.zZone.hull := (List.isChain_cons_cons.mp hu.2).1
        have h2 : gapDown c1.zZone.hull c2.zZone.hull := (List.isChain_cons_cons.mp hd.2).1
        exact Chan.Proofs.OrderIntervals.gapUp_not_gapDown h1 h2

/-- 当 `classifyTrend b` 有值时，存在唯一的 `TrendKind` 等于其分类值。 -/
theorem classifyTrend_existsUnique_of_isSome {xs : List (Seg P)} (b : Finished xs)
    (h : (classifyTrend b).isSome = true) :
    ∃! k : TrendKind, classifyTrend b = some k := by
  cases hct : classifyTrend b with
  | none => simp [hct] at h
  | some k => exact ⟨k, rfl, fun k' hk' => Option.some.inj hk'.symm⟩

/-- 当 `classifyTrend b` 有值时，`classifyTrend b` 恰落入盘整、上涨、下跌三类之一且与其余两类不等。 -/
theorem classifyTrend_trichotomy_of_isSome {xs : List (Seg P)} (b : Finished xs)
    (h : (classifyTrend b).isSome = true) :
    (classifyTrend b = some .consolidation ∧
      classifyTrend b ≠ some .uptrend ∧ classifyTrend b ≠ some .downtrend) ∨
    (classifyTrend b = some .uptrend ∧
      classifyTrend b ≠ some .consolidation ∧ classifyTrend b ≠ some .downtrend) ∨
    (classifyTrend b = some .downtrend ∧
      classifyTrend b ≠ some .consolidation ∧ classifyTrend b ≠ some .uptrend) := by
  cases hct : classifyTrend b with
  | none => simp [hct] at h
  | some k => cases k <;> simp

/-! ## 三、趋势跨度下界与 `TrendFormingProspect` 切点下界 -/

private theorem center_stop_ge_start_add_three (z : Center P) : z.start + 3 ≤ z.stop := by
  simp only [Center.stop, Center.cover, List.length_cons]
  omega

/-- 任意 `List (Seg P)` 段列上，若完成块 `b` 被 `classifyTrend` 判为上涨或下跌，则其跨度 `b.stop - b.first` 至少包含 6 个本层输入段。 -/
theorem trend_len_ge_six {xs : List (Seg P)} (b : Finished xs)
    (h : classifyTrend b = some .uptrend ∨ classifyTrend b = some .downtrend) :
    6 ≤ b.stop - b.first := by
  have hlen : 2 ≤ b.centers.length := by
    rcases h with hu | hd
    · exact ((classifyTrend_eq_uptrend_iff b).mp hu).1
    · exact ((classifyTrend_eq_downtrend_iff b).mp hd).1
  cases hcs : b.centers with
  | nil => simp [hcs] at hlen
  | cons z1 rest =>
    cases rest with
    | nil => simp [hcs] at hlen
    | cons z2 rest2 =>
      have hord : z1.stop ≤ z2.start := by
        have hp := b.ordered
        rw [hcs, List.pairwise_cons] at hp
        exact hp.1 z2 List.mem_cons_self
      have h1 := b.inside z1 (by rw [hcs]; exact List.mem_cons_self)
      have h2 := b.inside z2 (by rw [hcs]; exact List.mem_cons_of_mem z1 List.mem_cons_self)
      have hs1 := center_stop_ge_start_add_three z1
      have hs2 := center_stop_ge_start_add_three z2
      omega

private theorem overlaps_of_contains_overlaps {a b c d : Bar P}
    (ha : a.contains c) (hb : b.contains d) (hcd : overlaps c d) :
    overlaps a b := by
  rw [Chan.Proofs.OrderIntervals.overlaps_iff_exists_common] at hcd ⊢
  obtain ⟨p, hcp, hdp⟩ := hcd
  exact ⟨p, ⟨le_trans ha.1 hcp.1, le_trans hcp.2 ha.2⟩,
    ⟨le_trans hb.1 hdp.1, le_trans hdp.2 hb.2⟩⟩

private theorem getElem?_of_extract_eq {α : Type _} {xs ys : List α} {i j k : Nat}
    (hex : xs.extract i j = ys) (hk : k < ys.length) :
    xs[i + k]? = ys[k]? := by
  have hk' : k < j - i := by
    have hlen : ys.length ≤ j - i := by
      rw [← hex]
      simp [List.extract]
    omega
  rw [← hex, List.extract, List.getElem?_take_of_lt hk', List.getElem?_drop]

/-- 在方向交替且相邻共端的 `Zigzag` 段列上，被判为上涨或下跌的完成块跨度 `b.stop - b.first` 至少包含 7 个输入段。 -/
theorem trend_len_ge_seven_of_zigzag (z : Zigzag P) (b : Finished z.toAltSeq.items)
    (h : classifyTrend b = some .uptrend ∨ classifyTrend b = some .downtrend) :
    7 ≤ b.stop - b.first := by
  have h6 := trend_len_ge_six b h
  by_contra hlt
  have hlen : 2 ≤ b.centers.length := by
    rcases h with hu | hd
    · exact ((classifyTrend_eq_uptrend_iff b).mp hu).1
    · exact ((classifyTrend_eq_downtrend_iff b).mp hd).1
  cases hcs : b.centers with
  | nil => simp [hcs] at hlen
  | cons z1 rest =>
    cases rest with
    | nil => simp [hcs] at hlen
    | cons z2 rest2 =>
      have hord : z1.stop ≤ z2.start := by
        have hp := b.ordered
        rw [hcs, List.pairwise_cons] at hp
        exact hp.1 z2 List.mem_cons_self
      have h1 := b.inside z1 (by rw [hcs]; exact List.mem_cons_self)
      have h2 := b.inside z2 (by rw [hcs]; exact List.mem_cons_of_mem z1 List.mem_cons_self)
      have hs1 := center_stop_ge_start_add_three z1
      have hs2 := center_stop_ge_start_add_three z2
      have hz2start : z2.start = z1.start + 3 := by omega
      have hget1a : z.toAltSeq.items[z1.start]? = some z1.a := by
        have := getElem?_of_extract_eq h1.2.2 (k := 0) (by simp [Center.cover])
        simpa [Center.cover] using this
      have hget1c : z.toAltSeq.items[z1.start + 2]? = some z1.c := by
        have := getElem?_of_extract_eq h1.2.2 (k := 2) (by simp [Center.cover])
        simpa [Center.cover] using this
      have hget2a : z.toAltSeq.items[z1.start + 2 + 1]? = some z2.a := by
        have := getElem?_of_extract_eq h2.2.2 (k := 0) (by simp [Center.cover])
        rw [hz2start] at this
        simpa [Center.cover] using this
      have hdir : z1.a.dir = z1.c.dir :=
        (Chan.Proofs.AltBasics.altSeq_dir_eq_iff_parity z.toAltSeq hget1a hget1c).mpr (by omega)
      have hcMem : z1.c ∈ z1.zSegs :=
        (Chan.Proofs.CenterBasics.mem_zSegs_iff z1 z1.c).mpr ⟨by simp [Center.cover], hdir.symm⟩
      have haMem : z2.a ∈ z2.zSegs := Chan.Proofs.CenterBasics.a_mem_zSegs z2
      have hcov1 : z1.zZone.hull.contains z1.c.range :=
        Chan.Proofs.CenterBasics.zZone_hull_contains_zSegs z1 z1.c hcMem
      have hcov2 : z2.zZone.hull.contains z2.a.range :=
        Chan.Proofs.CenterBasics.zZone_hull_contains_zSegs z2 z2.a haMem
      have hadj : overlaps z1.c.range z2.a.range :=
        Chan.Proofs.AltBasics.zigzag_adjacent_overlaps z hget1c hget2a
      have hov : overlaps z1.zZone.hull z2.zZone.hull :=
        overlaps_of_contains_overlaps hcov1 hcov2 hadj
      have hmem : (z1, z2) ∈ b.centers.zip b.centers.tail := by
        rw [hcs]; exact List.mem_cons_self
      have hnone := classifyTrend_eq_none_of_adjacent_overlaps b hmem hov
      rw [hnone] at h
      simp at h

/-- 在任意 `List (Seg P)` 段列 `xs` 上，当单枢形成中趋势前瞻 `TrendFormingProspect xs [z] d atCut = true` 时，
观测切点满足 `z.start + 6 ≤ atCut` 且 `atCut ≤ xs.length`。 -/
theorem trendFormingProspect_atCut_ge_six {xs : List (Seg P)} {z : Center P}
    {d : Dir} {atCut : Nat} (h : TrendFormingProspect xs [z] d atCut = true) :
    z.start + 6 ≤ atCut ∧ atCut ≤ xs.length := by
  unfold TrendFormingProspect at h
  cases hdep : z.departureIndex? d (xs.take atCut) with
  | none => simp [hdep] at h
  | some k =>
    simp only [hdep, Bool.and_eq_true, decide_eq_true_eq] at h
    have hthird :=
      (Chan.Proofs.CenterBasics.departureIndex?_eq_some_iff z d (xs.take atCut) k).mp hdep
    have hk : z.start + 3 ≤ k := Chan.Proofs.CenterBasics.thirdAt_imp_start_add_three_le hthird
    have hle : atCut ≤ xs.length := h.1.1
    cases hxk : xs[k]? with
    | none => simp [hxk] at h
    | some leave =>
      have hany := h.2
      simp only [hxk] at hany
      obtain ⟨x, hxMem, _⟩ := List.any_eq_true.mp hany
      have hne : (xs.extract (k + 2) atCut).length ≠ 0 := by
        intro h0
        rw [List.length_eq_zero_iff.mp h0] at hxMem
        simp at hxMem
      have hlen : (xs.extract (k + 2) atCut).length ≤ atCut - (k + 2) := by
        simp [List.extract]
      exact ⟨by omega, hle⟩

/-! ## 四、多空对偶 -/

/-- `TrendKind.dual` 是对合：连取两次回到自身。 -/
theorem trendKind_dual_dual (k : TrendKind) : k.dual.dual = k := by
  cases k <;> rfl

private theorem dualCenter_zZone_hull (z : Center P) :
    z.dual.zZone.hull = dualBar z.zZone.hull := by
  rw [Chan.Proofs.InterfaceLaws.zZone_dual]
  rfl

private theorem gapUp_dualBar (a b : Bar P) :
    gapUp (dualBar a) (dualBar b) ↔ gapDown a b := by
  simp [gapUp, gapDown, dualBar, OrderDual.toDual_lt_toDual]

private theorem gapDown_dualBar (a b : Bar P) :
    gapDown (dualBar a) (dualBar b) ↔ gapUp a b := by
  simp [gapUp, gapDown, dualBar, OrderDual.toDual_lt_toDual]

/-- 若完成块 `b'` 的中枢列表等于 `b` 的中枢列表逐项取 `Center.dual`，则 `classifyTrend b'` 等于 `(classifyTrend b).map TrendKind.dual`。 -/
theorem classifyTrend_dual_of_centers {xs : List (Seg P)} {xs' : List (Seg (OrderDual P))}
    (b : Finished xs) (b' : Finished xs')
    (hcs : b'.centers = b.centers.map Center.dual) :
    classifyTrend b' = (classifyTrend b).map TrendKind.dual := by
  unfold classifyTrend
  rw [hcs]
  cases hbc : b.centers with
  | nil => rfl
  | cons c1 rest =>
    cases rest with
    | nil => rfl
    | cons c2 rest2 =>
      let pairs := (c1 :: c2 :: rest2).zip (c2 :: rest2)
      let pairs' := (c1.dual :: c2.dual :: rest2.map Center.dual).zip (c2.dual :: rest2.map Center.dual)
      have hzip : pairs' = pairs.map (fun p => (p.1.dual, p.2.dual)) := by
        show (List.map Center.dual (c1 :: c2 :: rest2)).zip (List.map Center.dual (c2 :: rest2)) = _
        exact List.zip_map
      have hallUp : pairs'.all (fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) =
          pairs.all (fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) := by
        rw [hzip, List.all_map]
        congr 1; funext p
        simp only [Function.comp_apply, dualCenter_zZone_hull]
        exact decide_eq_decide.mpr (gapUp_dualBar p.1.zZone.hull p.2.zZone.hull)
      have hallDn : pairs'.all (fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) =
          pairs.all (fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) := by
        rw [hzip, List.all_map]
        congr 1; funext p
        simp only [Function.comp_apply, dualCenter_zZone_hull]
        exact decide_eq_decide.mpr (gapDown_dualBar p.1.zZone.hull p.2.zZone.hull)
      change (if pairs'.all (fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) then some .uptrend
        else if pairs'.all (fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) then some .downtrend
        else none) =
        Option.map TrendKind.dual
          (if pairs.all (fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) then some .uptrend
           else if pairs.all (fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) then some .downtrend
           else none)
      rw [hallUp, hallDn]
      by_cases hu : pairs.all (fun p => decide (gapUp p.1.zZone.hull p.2.zZone.hull)) = true
      · have hnotd : pairs.all (fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) = false := by
          have hmem : gapUp c1.zZone.hull c2.zZone.hull :=
            of_decide_eq_true (List.all_eq_true.mp hu (c1, c2) (by simp [pairs]))
          have hnd : ¬ gapDown c1.zZone.hull c2.zZone.hull :=
            Chan.Proofs.OrderIntervals.gapUp_not_gapDown hmem
          rw [List.all_eq_false]
          exact ⟨(c1, c2), by simp [pairs], by simp [hnd]⟩
        rw [hu, hnotd]; rfl
      · simp only [Bool.not_eq_true] at hu
        by_cases hd : pairs.all (fun p => decide (gapDown p.1.zZone.hull p.2.zZone.hull)) = true
        · rw [hu, hd]; rfl
        · simp only [Bool.not_eq_true] at hd
          rw [hu, hd]; rfl

/-- 对任意完成块 `b`，将其段列经 `dualSeg` 取价格序与方向对偶、中枢列表经 `Center.dual` 逐项取对偶且保持起止边界不变所得的 `finishedDual b`，
满足 `classifyTrend (finishedDual b) = (classifyTrend b).map TrendKind.dual`。 -/
theorem classifyTrend_finishedDual {xs : List (Seg P)} (b : Finished xs) :
    classifyTrend (finishedDual b) = (classifyTrend b).map TrendKind.dual :=
  classifyTrend_dual_of_centers b (finishedDual b) rfl

/-- 将完成块 `b` 经 `finishedDual`（保持起止边界不变，段列经 `dualSeg`、中枢经 `Center.dual` 取对偶）变换后，
`classifyTrend (finishedDual b) = some .uptrend` 当且仅当 `classifyTrend b = some .downtrend`。 -/
theorem classifyTrend_finishedDual_uptrend_iff {xs : List (Seg P)} (b : Finished xs) :
    classifyTrend (finishedDual b) = some .uptrend ↔ classifyTrend b = some .downtrend := by
  rw [classifyTrend_finishedDual]
  cases classifyTrend b with
  | none => simp
  | some k => cases k <;> simp [TrendKind.dual]

/-- 将完成块 `b` 经 `finishedDual`（保持起止边界不变，段列经 `dualSeg`、中枢经 `Center.dual` 取对偶）变换后，
`classifyTrend (finishedDual b) = some .downtrend` 当且仅当 `classifyTrend b = some .uptrend`。 -/
theorem classifyTrend_finishedDual_downtrend_iff {xs : List (Seg P)} (b : Finished xs) :
    classifyTrend (finishedDual b) = some .downtrend ↔ classifyTrend b = some .uptrend := by
  rw [classifyTrend_finishedDual]
  cases classifyTrend b with
  | none => simp
  | some k => cases k <;> simp [TrendKind.dual]

/-- `TrendFormingProspect` 在观测切点 `atCut` 不变、段列经 `dualSeg`、中枢列表经 `Center.dual`、
方向经 `Dir.flip` 同时取对偶后取值不变。 -/
theorem trendFormingProspect_dual (xs : List (Seg P)) (centers : List (Center P))
    (d : Dir) (atCut : Nat) :
    TrendFormingProspect (xs.map dualSeg) (centers.map Center.dual) d.flip atCut =
      TrendFormingProspect xs centers d atCut := by
  unfold TrendFormingProspect
  cases centers with
  | nil => rfl
  | cons z rest =>
    cases rest with
    | cons _ _ => rfl
    | nil =>
      simp only [List.map_cons, List.map_nil]
      have hdep : z.dual.departureIndex? d.flip ((xs.map dualSeg).take atCut) =
          z.departureIndex? d (xs.take atCut) := by
        rw [Chan.Proofs.InterfaceLaws.take_map, Chan.Proofs.InterfaceLaws.departureIndex?_dual]
        cases d <;> rfl
      rw [hdep]
      clear hdep
      cases z.departureIndex? d (xs.take atCut) with
      | none => rfl
      | some k =>
        dsimp only
        rw [extract_map_eq, List.length_map, List.all_map, List.getElem?_map]
        cases d with
        | up =>
          simp only [Dir.flip]
          have hall : (xs.extract (k + 2) atCut).all
              ((fun x => decide (z.dual.leavesDown x)) ∘ dualSeg) =
              (xs.extract (k + 2) atCut).all (fun x => decide (z.leavesUp x)) :=
            congrArg _ (funext fun x =>
              decide_eq_decide.mpr (Chan.Proofs.CenterBasics.leavesDown_dual z x))
          rw [hall]
          cases xs[k]? with
          | none => simp
          | some leave =>
            simp only [Option.map_some, List.any_map]
            congr 1
            congr 1
            funext x
            cases hx : x.dir <;>
              simp [Function.comp_apply, dualSeg, dualBar, hx, Dir.flip, OrderDual.toDual_lt_toDual]
        | down =>
          simp only [Dir.flip]
          have hall : (xs.extract (k + 2) atCut).all
              ((fun x => decide (z.dual.leavesUp x)) ∘ dualSeg) =
              (xs.extract (k + 2) atCut).all (fun x => decide (z.leavesDown x)) :=
            congrArg _ (funext fun x =>
              decide_eq_decide.mpr (Chan.Proofs.CenterBasics.leavesUp_dual z x))
          rw [hall]
          cases xs[k]? with
          | none => simp
          | some leave =>
            simp only [Option.map_some, List.any_map]
            congr 1
            congr 1
            funext x
            cases hx : x.dir <;>
              simp [Function.comp_apply, dualSeg, dualBar, hx, Dir.flip, OrderDual.toDual_lt_toDual]

/-! ## 五、有限段列分解、有限后继与三段成核高一级中枢 -/

private theorem window3_of_canSeed {xs : List (Seg P)} {i : Nat}
    (h : CanSeedCenter xs i = true) :
    ∃ z : Center P, z.start = i ∧ z.stop = i + 3 ∧ i + 3 ≤ xs.length ∧
      xs.extract z.start z.stop = z.cover := by
  have hwin := (Chan.Proofs.CenterBasics.canSeedCenter_iff_window3 xs i).mp h
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hwin
  unfold Center.window? at hz
  by_cases hgt : i + 3 > xs.length
  · simp [hgt] at hz
  · simp only [hgt, ↓reduceIte] at hz
    cases hex : xs.extract i (i + 3) with
    | nil => simp [hex] at hz
    | cons a rest1 =>
      cases rest1 with
      | nil => simp [hex] at hz
      | cons b rest2 =>
        cases rest2 with
        | nil => simp [hex] at hz
        | cons c tail =>
          simp only [hex] at hz
          split_ifs at hz with hk he
          injection hz with hz'
          subst hz'
          have hlen : (a :: b :: c :: tail).length = 3 := by
            rw [← hex]
            simp [List.extract]
            omega
          have hstop : (⟨i, a, b, c, tail, hk, he⟩ : Center P).stop = i + 3 := by
            simp only [Center.stop, Center.cover]
            omega
          refine ⟨⟨i, a, b, c, tail, hk, he⟩, rfl, hstop, by omega, ?_⟩
          rw [hstop]
          exact hex

private theorem canSeed_of_extract_cover {xs : List (Seg P)} {z : Center P}
    (hex : xs.extract z.start z.stop = z.cover) :
    CanSeedCenter xs z.start = true := by
  have ha : xs[z.start]? = some z.a := by
    have := getElem?_of_extract_eq hex (k := 0) (by simp [Center.cover])
    simpa [Center.cover] using this
  have hb : xs[z.start + 1]? = some z.b := by
    have := getElem?_of_extract_eq hex (k := 1) (by simp [Center.cover])
    simpa [Center.cover] using this
  have hc : xs[z.start + 2]? = some z.c := by
    have := getElem?_of_extract_eq hex (k := 2) (by simp [Center.cover])
    simpa [Center.cover] using this
  unfold CanSeedCenter
  rw [ha, hb, hc]
  exact decide_eq_true z.seed

private theorem mk_single_center_finished {xs : List (Seg P)} (start stop : Nat)
    (z : Center P) (hstart : start ≤ z.start) (hstop : z.stop ≤ stop) (hlen : stop ≤ xs.length)
    (hex : xs.extract z.start z.stop = z.cover)
    (hacc : ∀ i, start ≤ i → i + 3 ≤ stop → CanSeedCenter xs i = true →
      i < z.stop ∧ z.start < i + 3) :
    ∃ b : Finished xs, b.first = start ∧ b.stop = stop ∧ (classifyTrend b).isSome = true := by
  have hlt : start < stop := by
    have := center_stop_ge_start_add_three z
    omega
  refine ⟨⟨start, stop, ⟨hlt, hlen⟩, [z], ?_, ?_, ?_⟩, rfl, rfl, ?_⟩
  · intro z' hz'
    rw [List.mem_singleton.mp hz']
    exact ⟨hstart, hstop, hex⟩
  · simp
  · intro i _ hfi hi3 hseed
    simp only [List.any_cons, List.any_nil, Bool.or_false, decide_eq_true_eq]
    exact hacc i hfi hi3 hseed
  · rw [classifyTrend_isSome_iff]
    exact Or.inl rfl

private theorem exists_classified_chain_from (xs : List (Seg P)) (start : Nat)
    (hseed : ∃ i, start ≤ i ∧ CanSeedCenter xs i = true) :
    ∃ blocks : List (Finished xs),
      blocks ≠ [] ∧
      blocks.head?.map Finished.first = some start ∧
      blocks.getLast?.map Finished.stop = some xs.length ∧
      blocks.IsChain (fun a b => a.stop = b.first) ∧
      ∀ b ∈ blocks, (classifyTrend b).isSome = true := by
  let i0 := Nat.find hseed
  have hi0 : start ≤ i0 ∧ CanSeedCenter xs i0 = true := Nat.find_spec hseed
  have hmin : ∀ m, start ≤ m → CanSeedCenter xs m = true → i0 ≤ m :=
    fun m hm1 hm2 => Nat.find_min' hseed ⟨hm1, hm2⟩
  obtain ⟨z0, hz0s, hz0e, hle, hex0⟩ := window3_of_canSeed hi0.2
  by_cases hmore : ∃ j, i0 + 3 ≤ j ∧ CanSeedCenter xs j = true
  · obtain ⟨b, hbf, hbs, hbc⟩ := mk_single_center_finished start (i0 + 3) z0
      (by omega) (by omega) hle hex0 (fun i hfi hi3 hs => by
        have hge := hmin i hfi hs
        omega)
    have hdec : xs.length - (i0 + 3) < xs.length - start := by omega
    obtain ⟨rest, hne, hhead, hlast, hchain, hall⟩ :=
      exists_classified_chain_from xs (i0 + 3) hmore
    cases rest with
    | nil => exact absurd rfl hne
    | cons r1 rrest =>
      have hr1f : r1.first = i0 + 3 := by
        simpa using hhead
      refine ⟨b :: r1 :: rrest, List.cons_ne_nil _ _, ?_, ?_, ?_, ?_⟩
      · simp [hbf]
      · simpa using hlast
      · exact List.isChain_cons_cons.mpr ⟨by omega, hchain⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hbc
        · exact hall x hx'
  · obtain ⟨b, hbf, hbs, hbc⟩ := mk_single_center_finished start xs.length z0
      (by omega) (by omega) (le_refl _) hex0 (fun i hfi _ hs => by
        have hge := hmin i hfi hs
        have hlt : i < i0 + 3 := by
          by_contra hnot
          exact hmore ⟨i, by omega, hs⟩
        omega)
    refine ⟨[b], List.cons_ne_nil _ _, ?_, ?_, ?_, ?_⟩
    · simp [hbf]
    · simp [hbs]
    · simp
    · intro x hx
      rw [List.mem_singleton.mp hx]
      exact hbc
termination_by xs.length - start

/-- 有限段列 `xs` 上存在满足 `IsClassifiedChain xs blocks` 的非空有分类完成块列，
当且仅当存在位置 `i` 使 `CanSeedCenter xs i = true`。 -/
theorem finished_decomp_exists_iff (xs : List (Seg P)) :
    (∃ blocks : List (Finished xs), IsClassifiedChain xs blocks) ↔
      ∃ i, CanSeedCenter xs i = true := by
  constructor
  · rintro ⟨blocks, hne, _, _, _, hall⟩
    cases blocks with
    | nil => exact absurd rfl hne
    | cons b _ =>
      have hsome := hall b List.mem_cons_self
      cases hcs : b.centers with
      | nil =>
        have hnone : classifyTrend b = none := by unfold classifyTrend; simp [hcs]
        simp [hnone] at hsome
      | cons z _ =>
        have hzIn := b.inside z (by rw [hcs]; exact List.mem_cons_self)
        exact ⟨z.start, canSeed_of_extract_cover hzIn.2.2⟩
  · rintro ⟨i, hi⟩
    exact exists_classified_chain_from xs 0 ⟨i, Nat.zero_le i, hi⟩

/-- 任意 `List (Seg P)` 段列上，若完成块 `b` 的 `classifyTrend b` 有值，则其跨度 `b.stop - b.first` 至少包含 3 个本层输入段。 -/
theorem classifyTrend_isSome_imp_len_ge_three {xs : List (Seg P)} (b : Finished xs)
    (h : (classifyTrend b).isSome = true) :
    3 ≤ b.stop - b.first := by
  cases hcs : b.centers with
  | nil =>
    have hnone : classifyTrend b = none := by unfold classifyTrend; simp [hcs]
    simp [hnone] at h
  | cons z _ =>
    have hzIn := b.inside z (by rw [hcs]; exact List.mem_cons_self)
    have hstop := center_stop_ge_start_add_three z
    omega

/-- 有限后继可成核前提下的下一完成块存在性：若存在不早于 `b.stop` 的位置 `i` 使 `CanSeedCenter xs i = true`，
则存在紧接其后的完成块 `b'` 使 `b'.first = b.stop` 且 `(classifyTrend b').isSome = true`。 -/
theorem next_classified_block_exists_of_canSeed {xs : List (Seg P)} (b : Finished xs)
    (h : ∃ i, b.stop ≤ i ∧ CanSeedCenter xs i = true) :
    ∃ b' : Finished xs, b'.first = b.stop ∧ (classifyTrend b').isSome = true := by
  let i0 := Nat.find h
  have hi0 : b.stop ≤ i0 ∧ CanSeedCenter xs i0 = true := Nat.find_spec h
  have hmin : ∀ m, b.stop ≤ m → CanSeedCenter xs m = true → i0 ≤ m :=
    fun m hm1 hm2 => Nat.find_min' h ⟨hm1, hm2⟩
  obtain ⟨z0, hz0s, hz0e, hle, hex0⟩ := window3_of_canSeed hi0.2
  obtain ⟨b', hbf, _, hbc⟩ := mk_single_center_finished b.stop (i0 + 3) z0
    (by omega) (by omega) hle hex0 (fun i hfi hi3 hs => by
      have hge := hmin i hfi hs
      omega)
  exact ⟨b', hbf, hbc⟩

/-- 相邻段值域重叠前提下的三段成核充要条件：若 `s1` 与 `s2` 值域重叠且 `s2` 与 `s3` 值域重叠，
则 `CanSeedCenter [s1, s2, s3] 0 = true` 当且仅当 `s1` 与 `s3` 值域重叠。 -/
theorem three_segs_canSeed_iff_of_adjacent_overlaps (s1 s2 s3 : Seg P)
    (h12 : overlaps s1.range s2.range) (h23 : overlaps s2.range s3.range) :
    CanSeedCenter [s1, s2, s3] 0 = true ↔ overlaps s1.range s3.range := by
  have heq : (CanSeedCenter [s1, s2, s3] 0 = true) ↔
      overlapsList s1.range [s2.range, s3.range] := by
    simp [CanSeedCenter, Center.seedBounds, overlapsList]
  rw [heq, Chan.Proofs.OrderIntervals.overlapsList_iff_pairwise_overlaps]
  constructor
  · intro hpair
    exact hpair s1.range (by simp) s3.range (by simp)
  · intro h13 x hx y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact Chan.Proofs.OrderIntervals.overlaps_refl _
    · exact h12
    · exact h13
    · exact (Chan.Proofs.OrderIntervals.overlaps_comm _ _).mp h12
    · exact Chan.Proofs.OrderIntervals.overlaps_refl _
    · exact h23
    · exact (Chan.Proofs.OrderIntervals.overlaps_comm _ _).mp h13
    · exact (Chan.Proofs.OrderIntervals.overlaps_comm _ _).mp h23
    · exact Chan.Proofs.OrderIntervals.overlaps_refl _

private theorem coarsen_contains_mem {xs : List (Seg P)} {i j : Nat} {dir : CoarseDirPolicy}
    {s x : Seg P} (h : BlockRule.coarsen xs i j dir = some s) (hx : x ∈ xs.extract i j) :
    s.range.contains x.range := by
  unfold BlockRule.coarsen at h
  split_ifs at h with hbd
  · cases hex : xs.extract i j with
    | nil => simp [hex] at h
    | cons a tail =>
      simp only [hex, Option.some.injEq] at h
      subst h
      rw [hex] at hx
      rcases List.mem_cons.mp hx with hxa | hxt
      · rw [hxa]
        exact Chan.Proofs.OrderIntervals.hullInterval_contains_head a.range (tail.map Seg.range)
      · exact Chan.Proofs.OrderIntervals.hullInterval_contains_mem a.range (tail.map Seg.range)
          (List.mem_map_of_mem hxt)

private theorem coarsen_adjacent_overlaps_of_zigzag (z : Zigzag P) (dir : CoarseDirPolicy)
    {b1 b2 : Finished z.toAltSeq.items} (h12 : b1.stop = b2.first)
    {s1 s2 : Seg P}
    (hs1 : BlockRule.coarsen z.toAltSeq.items b1.first b1.stop dir = some s1)
    (hs2 : BlockRule.coarsen z.toAltSeq.items b2.first b2.stop dir = some s2) :
    overlaps s1.range s2.range := by
  have hb1 := b1.bounded
  have hb2 := b2.bounded
  have h1lt : b1.stop - 1 < z.toAltSeq.items.length := by omega
  have h2lt : b2.first < z.toAltSeq.items.length := by omega
  let u := z.toAltSeq.items[b1.stop - 1]
  let v := z.toAltSeq.items[b2.first]
  have huGet : z.toAltSeq.items[b1.stop - 1]? = some u := List.getElem?_eq_getElem h1lt
  have hvGet : z.toAltSeq.items[(b1.stop - 1) + 1]? = some v := by
    have heq : (b1.stop - 1) + 1 = b2.first := by omega
    rw [heq]
    exact List.getElem?_eq_getElem h2lt
  have huMem : u ∈ z.toAltSeq.items.extract b1.first b1.stop := by
    have hk : b1.stop - 1 - b1.first < (z.toAltSeq.items.extract b1.first b1.stop).length := by
      simp [List.extract]
      omega
    have hget : (z.toAltSeq.items.extract b1.first b1.stop)[b1.stop - 1 - b1.first]? = some u := by
      rw [← getElem?_of_extract_eq rfl hk]
      have : b1.first + (b1.stop - 1 - b1.first) = b1.stop - 1 := by omega
      rw [this]
      exact huGet
    exact List.mem_of_getElem? hget
  have hvMem : v ∈ z.toAltSeq.items.extract b2.first b2.stop := by
    have hk : 0 < (z.toAltSeq.items.extract b2.first b2.stop).length := by
      simp [List.extract]
      omega
    have hget : (z.toAltSeq.items.extract b2.first b2.stop)[0]? = some v := by
      rw [← getElem?_of_extract_eq rfl hk, Nat.add_zero]
      exact List.getElem?_eq_getElem h2lt
    exact List.mem_of_getElem? hget
  have hcov1 := coarsen_contains_mem hs1 huMem
  have hcov2 := coarsen_contains_mem hs2 hvMem
  have hadj := Chan.Proofs.AltBasics.zigzag_adjacent_overlaps z huGet hvGet
  exact overlaps_of_contains_overlaps hcov1 hcov2 hadj

/-- 在 `Zigzag` 共端折线上，三个首尾相接的完成块粗化为上层三段 `s1, s2, s3` 后，三段构成高一级中枢窗口当且仅当第三块粗化值域与第一块重叠。 -/
theorem three_consecutive_blocks_higher_center_iff_of_zigzag
    (z : Zigzag P) (dir : CoarseDirPolicy)
    (b1 b2 b3 : Finished z.toAltSeq.items)
    (h12 : b1.stop = b2.first) (h23 : b2.stop = b3.first)
    {s1 s2 s3 : Seg P}
    (hs1 : BlockRule.coarsen z.toAltSeq.items b1.first b1.stop dir = some s1)
    (hs2 : BlockRule.coarsen z.toAltSeq.items b2.first b2.stop dir = some s2)
    (hs3 : BlockRule.coarsen z.toAltSeq.items b3.first b3.stop dir = some s3) :
    (Center.window? [s1, s2, s3] 0 3).isSome = true ↔ overlaps s1.range s3.range := by
  rw [← Chan.Proofs.CenterBasics.canSeedCenter_iff_window3]
  have hov12 := coarsen_adjacent_overlaps_of_zigzag z dir h12 hs1 hs2
  have hov23 := coarsen_adjacent_overlaps_of_zigzag z dir h23 hs2 hs3
  exact three_segs_canSeed_iff_of_adjacent_overlaps s1 s2 s3 hov12 hov23

/-! ## 六、相邻两枢核分离而教义外缘相交时分类无值 -/

/-- 若完成块中存在相邻两枢满足 `expandsWith z1 z2 = true`（即核分离而教义外缘 `zZone.hull` 相交），则 `classifyTrend b = none`，故既不是上涨也不是下跌趋势。 -/
theorem classifyTrend_eq_none_of_adjacent_expandsWith {xs : List (Seg P)} (b : Finished xs)
    {z1 z2 : Center P} (hmem : (z1, z2) ∈ b.centers.zip b.centers.tail)
    (hexp : expandsWith z1 z2 = true) :
    classifyTrend b = none := by
  have hrel : relPos z1.zZone z2.zZone = .expansionUp ∨
      relPos z1.zZone z2.zZone = .expansionDown := by
    unfold expandsWith at hexp
    cases h : relPos z1.zZone z2.zZone <;> simp [h] at hexp ⊢
  have hov : overlaps z1.zZone.hull z2.zZone.hull :=
    Chan.Proofs.OrderIntervals.relPos_expansion_imp_hulls_overlap hrel
  exact classifyTrend_eq_none_of_adjacent_overlaps b hmem hov

end

end Chan.Proofs.TrendTypeBasics
