module

public import ChanLab.Proved.Tower.SettledParity
import Chan.Proofs.CenterBasics
import Chan.Proofs.InterfaceLaws
import Chan.Proofs.OrderIntervals

/-!
# 末段仍在延伸时的稳定性与可判定刻画（#2634 猜想 4 (a) 与 (c)）

设段列 `xs` 的末段尚未完成；把末段终点沿其方向推得更远（其余各段不变）得到 `xs'`
（`ExtendsLastSeg xs xs'`），再对 `xs'` 做任意前缀延长得到 `ys`（`xs' <+: ys`）。本模块证明：

1. **去末段稳定性（猜想 4 (a)）**（`settledConfirmedRow_dropLast_stable_of_extendsLastSeg`）：
   对任意段列 `xs`、任意层深 `k`，`settledConfirmedRow k xs.dropLast` 恒为
   `walkRow R k ys [] 0` 与 `settledConfirmedRow k ys` 的前缀。
2. **不被撤销多确认切点的精确可判定刻画（猜想 4 (c)）**：
   定义可判定条件 `isLiveSafeExtra xs i j`：
   - `j = xs.length`（该块以当前末段收尾），
   - 默认九段规则已原档确认（`R.confirmed 0 xs [] i j = true`，即九段封顶或途径二升级），且
   - 满足以下三者之一：`atCarryCap`（九段封顶）、`j < i + 10`（块长不足 10），
     或 `(Center.window? xs (j - 10) (j - 1)).isNone`（末段之前 9 段不构成同一中枢，
     故末段延伸不可能把块内任一起点的单核延伸推到 10 而破坏 `blockExtWithin 9`）。
   定义 `liveConfirmedRow k xs`：在 `settledConfirmedRow k xs.dropLast` 尾部，若满足
   `isLiveSafeExtra` 则追加 `xs.length`。
   在 `Zigzag` 上证明：
   - `settledConfirmedRow k xs.dropLast <+: liveConfirmedRow k xs <+: settledConfirmedRow k xs`；
   - 对任意 `ExtendsLastSeg xs xs'` 与任意前缀延长 `xs' <+: ys`，
     `liveConfirmedRow k xs <+: walkRow R k ys [] 0` 且 `liveConfirmedRow k xs <+: settledConfirmedRow k ys`。
-/

namespace ChanLab.Tower

open Chan.Defs Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level Chan.Defs.Order Chan.Defs.Path
open Chan.Proofs.CanonicalTower Chan.Proofs.CenterBasics Chan.Proofs.InterfaceLaws
open Chan.Proofs.OrderIntervals

universe u

@[expose] public section

/-- 单段沿自身方向把终点推得更远（方向与起端不变；向上段上沿不降，向下段下沿不升）。 -/
def ExtendsSeg {P : Type u} [LinearOrder P] (s s' : Seg P) : Prop :=
  s'.dir = s.dir ∧ s'.zigStart = s.zigStart ∧
    (s.dir = .up → s.range.hi ≤ s'.range.hi) ∧
    (s.dir = .down → s'.range.lo ≤ s.range.lo)

/-- 段列末段沿自身方向推得更远，其余各段保持不变。 -/
def ExtendsLastSeg {P : Type u} [LinearOrder P] (xs xs' : List (Seg P)) : Prop :=
  ∃ pref s s', xs = pref ++ [s] ∧ xs' = pref ++ [s'] ∧ ExtendsSeg s s'

/-- 末段仍在延伸时，安全追加的单个末块切点判据（可判定、可求值）。 -/
def isLiveSafeExtra {P : Type u} [LinearOrder P] (xs : List (Seg P)) (i j : Nat) : Bool :=
  let p := CarryNineParams.default
  let r := carryNineRule p
  j == xs.length &&
    r.confirmed 0 xs [] i j &&
      (atCarryCap p xs i j || j < i + 10 || (Center.window? xs (j - 10) (j - 1)).isNone)

/-- 末段尚未完成时安全可用的确认切点行：先取 `settledConfirmedRow k xs.dropLast`，
若尾部切点满足 `isLiveSafeExtra` 再追加 `xs.length`。 -/
def liveConfirmedRow {P : Type u} [LinearOrder P] (k : Nat) (xs : List (Seg P)) : List Nat :=
  let base := settledConfirmedRow k xs.dropLast
  let lastStart := base.getLastD 0
  if isLiveSafeExtra xs lastStart xs.length then base ++ [xs.length] else base

end

public section

variable {P : Type u} [LinearOrder P]

/-! ## 一、末段延伸的基础几何性质与猜想 4 (a) -/

theorem extendsSeg_lo_eq_of_up {s s' : Seg P} (h : ExtendsSeg s s') (hu : s.dir = .up) :
    s'.range.lo = s.range.lo := by
  have hd : s'.dir = .up := h.1.trans hu
  have hst := h.2.1
  simpa [Seg.zigStart, hd, hu] using hst

theorem extendsSeg_hi_eq_of_down {s s' : Seg P} (h : ExtendsSeg s s') (hdn : s.dir = .down) :
    s'.range.hi = s.range.hi := by
  have hd : s'.dir = .down := h.1.trans hdn
  have hst := h.2.1
  simpa [Seg.zigStart, hd, hdn] using hst

theorem extendsSeg_contains {s s' : Seg P} (h : ExtendsSeg s s') :
    s'.range.contains s.range := by
  cases hd : s.dir with
  | up => exact ⟨le_of_eq (extendsSeg_lo_eq_of_up h hd), h.2.2.1 hd⟩
  | down => exact ⟨h.2.2.2 hd, le_of_eq (extendsSeg_hi_eq_of_down h hd).symm⟩

theorem extendsLastSeg_dropLast_prefix {xs xs' : List (Seg P)} (hext : ExtendsLastSeg xs xs') :
    xs.dropLast <+: xs' := by
  obtain ⟨pref, s, s', rfl, rfl, _⟩ := hext
  simp only [List.dropLast_concat]
  exact List.prefix_append pref [s']

theorem extendsLastSeg_props {xs xs' : List (Seg P)} (hext : ExtendsLastSeg xs xs') :
    xs'.length = xs.length ∧ 1 ≤ xs.length ∧
      (∀ t < xs.length - 1, xs'[t]? = xs[t]?) ∧
      (∀ t < xs.length, xs'.take t = xs.take t) := by
  obtain ⟨pref, s, s', rfl, rfl, _⟩ := hext
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro t ht
    simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel] at ht
    rw [List.getElem?_append_left ht, List.getElem?_append_left ht]
  · intro t ht
    simp only [List.length_append, List.length_singleton] at ht
    rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]

/-- **猜想 4 (a) 主定理（任意段列、任意层深）**：
末段沿方向推远得到 `xs'` 再做任意延长 `xs' <+: ys`，
`settledConfirmedRow k xs.dropLast` 始终是 `walkRow R k ys [] 0` 与 `settledConfirmedRow k ys` 的前缀。 -/
theorem settledConfirmedRow_dropLast_stable_of_extendsLastSeg {xs xs' ys : List (Seg P)}
    (hext : ExtendsLastSeg xs xs') (hpre : xs' <+: ys) (k : Nat) :
    settledConfirmedRow k xs.dropLast <+:
      walkRow (carryNineRule CarryNineParams.default) k ys [] 0 ∧
    settledConfirmedRow k xs.dropLast <+: settledConfirmedRow k ys :=
  settledConfirmedRow_stable k ((extendsLastSeg_dropLast_prefix hext).trans hpre)

/-! ## 二、末段延伸下 `window?`、`firstSeedFrom`、`blockExtWithin` 与 `earlyTimingPullback` 的保持 -/

theorem extract_eq_of_extendsLastSeg {xs xs' : List (Seg P)} (hext : ExtendsLastSeg xs xs')
    {a b : Nat} (hb : b < xs.length) :
    xs'.extract a b = xs.extract a b := by
  obtain ⟨_, _, _, htake⟩ := extendsLastSeg_props hext
  rw [List.extract_eq_take_drop, List.extract_eq_take_drop]
  have h1 : (xs'.drop a).take (b - a) = (xs'.take b).drop a := by rw [List.drop_take]
  have h2 : (xs.drop a).take (b - a) = (xs.take b).drop a := by rw [List.drop_take]
  rw [h1, h2, htake b hb]

theorem window?_eq_of_extendsLastSeg {xs xs' : List (Seg P)} (hext : ExtendsLastSeg xs xs')
    {a b : Nat} (hb : b < xs.length) :
    Center.window? xs' a b = Center.window? xs a b := by
  obtain ⟨hlen, _, _, _⟩ := extendsLastSeg_props hext
  unfold Center.window?
  rw [hlen, extract_eq_of_extendsLastSeg hext hb]

private theorem extract_append_singleton (pref : List (Seg P)) (s0 : Seg P) {s : Nat}
    (hs : s ≤ pref.length) :
    (pref ++ [s0]).extract s (pref.length + 1) = pref.extract s pref.length ++ [s0] := by
  rw [List.extract_eq_take_drop, List.extract_eq_take_drop]
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro idx hi1 hi2
    simp only [List.length_take, List.length_drop, List.length_append, List.length_singleton] at hi1 hi2
    simp only [List.getElem_take, List.getElem_drop]
    by_cases hlt : idx < pref.length - s
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by simp; omega)]
      simp [List.getElem_take, List.getElem_drop]
    · have heq : idx = pref.length - s := by omega
      subst heq
      rw [List.getElem_append_right (by omega)]
      have h0 : s + (pref.length - s) - pref.length = 0 := by omega
      simp [List.getElem_append_right, h0]

theorem window?_last_preserved {xs xs' : List (Seg P)} (hext : ExtendsLastSeg xs xs')
    {s : Nat} {z : Center P}
    (hw : Center.window? xs s xs.length = some z) (hge4 : s + 4 ≤ xs.length) :
    ∃ z', Center.window? xs' s xs.length = some z' ∧
      z'.core = z.core ∧ z'.start = z.start ∧ z'.stop = z.stop ∧
      z'.zZone.hull.contains z.zZone.hull := by
  obtain ⟨pref, s0, s0', rfl, rfl, hseg0⟩ := hext
  have hlen_p : (pref ++ [s0]).length = pref.length + 1 := by simp
  have hs_lt : s + 3 ≤ pref.length := by simp at hge4; omega
  have hext_xs := extract_append_singleton pref s0 (by omega : s ≤ pref.length)
  have hext_xs' := extract_append_singleton pref s0' (by omega : s ≤ pref.length)
  have hcov_len : 3 ≤ (pref.extract s pref.length).length := by
    rw [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
  match hpe : pref.extract s pref.length with
  | [] => simp [hpe] at hcov_len
  | [_] => simp [hpe] at hcov_len
  | [_, _] => simp [hpe] at hcov_len
  | a :: b :: c :: rest =>
    rw [hpe] at hext_xs hext_xs'
    unfold Center.window? at hw
    rw [hlen_p] at hw
    have hnot : ¬ (pref.length + 1 > pref.length + 1) := by omega
    simp only [hnot, ↓reduceIte, hext_xs, List.cons_append] at hw
    split at hw
    · rename_i hk
      split at hw
      · rename_i hext_all
        injection hw with hzEq
        subst hzEq
        have hsub0 := extendsSeg_contains hseg0
        have hext_all' : ∀ u ∈ rest ++ [s0'],
            overlaps ⟨(Center.seedBounds a b c).1, (Center.seedBounds a b c).2, hk⟩ u.range := by
          intro u hu
          rw [List.mem_append, List.mem_singleton] at hu
          rcases hu with hr | rfl
          · exact hext_all u (List.mem_append_left [s0] hr)
          · have hov0 := hext_all s0 (List.mem_append_right rest (by simp))
            unfold overlaps at hov0 ⊢
            exact le_trans (max_le_max le_rfl hsub0.1) (le_trans hov0 (min_le_min le_rfl hsub0.2))
        let z' : Center P := ⟨s, a, b, c, rest ++ [s0'], hk, hext_all'⟩
        have hw' : Center.window? (pref ++ [s0']) s (pref ++ [s0]).length = some z' := by
          unfold Center.window?
          have hlen_p' : (pref ++ [s0']).length = pref.length + 1 := by simp
          rw [hlen_p, hlen_p']
          simp only [hnot, ↓reduceIte, hext_xs', List.cons_append, hk, ↓reduceDIte]
          split
          · rfl
          · contradiction
        refine ⟨z', hw', rfl, rfl, ?_, ?_⟩
        · simp [Center.stop, Center.cover, z']
        · apply zZone_hull_minimal
          intro u hu
          rw [mem_zSegs_iff] at hu
          obtain ⟨hucov, hudir⟩ := hu
          simp only [Center.cover, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hucov
          rcases hucov with rfl | rfl | rfl | hr | rfl
          · exact zZone_hull_contains_zSegs z' u ((mem_zSegs_iff z' u).mpr ⟨by simp [Center.cover, z'], rfl⟩)
          · exact zZone_hull_contains_zSegs z' u ((mem_zSegs_iff z' u).mpr ⟨by simp [Center.cover, z'], hudir⟩)
          · exact zZone_hull_contains_zSegs z' u ((mem_zSegs_iff z' u).mpr ⟨by simp [Center.cover, z'], hudir⟩)
          · exact zZone_hull_contains_zSegs z' u ((mem_zSegs_iff z' u).mpr
              ⟨by simp [Center.cover, z', hr], hudir⟩)
          · have hz's : s0' ∈ z'.zSegs := (mem_zSegs_iff z' s0').mpr
              ⟨by simp [Center.cover, z'], hseg0.1.trans hudir⟩
            have hc' := zZone_hull_contains_zSegs z' s0' hz's
            exact ⟨le_trans hc'.1 hsub0.1, le_trans hsub0.2 hc'.2⟩
      · cases hw
    · cases hw

theorem window3_last_preserved {xs xs' : List (Seg P)} (hext : ExtendsLastSeg xs xs')
    {s : Nat} {z : Center P}
    (hw : Center.window? xs s (s + 3) = some z) (hs3 : s + 3 = xs.length) :
    ∃ z', Center.window? xs' s (s + 3) = some z' ∧
      z'.a = z.a ∧ z'.b = z.b ∧ ExtendsSeg z.c z'.c ∧
      z'.core.contains z.core ∧ z'.zZone.hull.contains z.zZone.hull := by
  obtain ⟨pref, s0, s0', rfl, rfl, hseg0⟩ := hext
  have hs_eq : s + 2 = pref.length := by simp at hs3; omega
  have hext_xs : (pref ++ [s0]).extract s (s + 3) =
      [pref[s]'(by omega), pref[s + 1]'(by omega), s0] := by
    rw [List.extract_eq_take_drop]
    have hsub : s + 3 - s = 3 := by omega
    rw [hsub]
    apply List.ext_getElem
    · simp [List.length_take, List.length_drop]; omega
    · intro idx hi1 hi2
      have : idx = 0 ∨ idx = 1 ∨ idx = 2 := by simp at hi2; omega
      rcases this with rfl | rfl | rfl
      · simp [List.getElem_take, List.getElem_drop, List.getElem_append_left (by omega : s < pref.length)]
      · simp [List.getElem_take, List.getElem_drop, List.getElem_append_left (by omega : s + 1 < pref.length)]
      · simp [List.getElem_take, List.getElem_drop, List.getElem_append_right (by omega : pref.length ≤ s + 2),
          show s + 2 - pref.length = 0 by omega]
  have hext_xs' : (pref ++ [s0']).extract s (s + 3) =
      [pref[s]'(by omega), pref[s + 1]'(by omega), s0'] := by
    rw [List.extract_eq_take_drop]
    have hsub : s + 3 - s = 3 := by omega
    rw [hsub]
    apply List.ext_getElem
    · simp [List.length_take, List.length_drop]; omega
    · intro idx hi1 hi2
      have : idx = 0 ∨ idx = 1 ∨ idx = 2 := by simp at hi2; omega
      rcases this with rfl | rfl | rfl
      · simp [List.getElem_take, List.getElem_drop, List.getElem_append_left (by omega : s < pref.length)]
      · simp [List.getElem_take, List.getElem_drop, List.getElem_append_left (by omega : s + 1 < pref.length)]
      · simp [List.getElem_take, List.getElem_drop, List.getElem_append_right (by omega : pref.length ≤ s + 2),
          show s + 2 - pref.length = 0 by omega]
  unfold Center.window? at hw
  have hnot : ¬ (s + 3 > (pref ++ [s0]).length) := by simp; omega
  simp only [hnot, ↓reduceIte, hext_xs] at hw
  split at hw
  · rename_i hk
    split at hw
    · injection hw with hzEq
      subst hzEq
      have hsub0 := extendsSeg_contains hseg0
      have hcore_lo : (Center.seedBounds (pref[s]'(by omega)) (pref[s + 1]'(by omega)) s0').1 ≤
          (Center.seedBounds (pref[s]'(by omega)) (pref[s + 1]'(by omega)) s0).1 :=
        max_le_max le_rfl hsub0.1
      have hcore_hi : (Center.seedBounds (pref[s]'(by omega)) (pref[s + 1]'(by omega)) s0).2 ≤
          (Center.seedBounds (pref[s]'(by omega)) (pref[s + 1]'(by omega)) s0').2 :=
        min_le_min le_rfl hsub0.2
      have hk' : (Center.seedBounds (pref[s]'(by omega)) (pref[s + 1]'(by omega)) s0').1 ≤
          (Center.seedBounds (pref[s]'(by omega)) (pref[s + 1]'(by omega)) s0').2 :=
        le_trans hcore_lo (le_trans hk hcore_hi)
      let z' : Center P := ⟨s, pref[s]'(by omega), pref[s + 1]'(by omega), s0', [], hk', by simp⟩
      have hw' : Center.window? (pref ++ [s0']) s (s + 3) = some z' := by
        unfold Center.window?
        have hnot' : ¬ (s + 3 > (pref ++ [s0']).length) := by simp; omega
        simp only [hnot', ↓reduceIte, hext_xs', hk', ↓reduceDIte]
        simp [z']
      refine ⟨z', hw', rfl, rfl, hseg0, ⟨hcore_lo, hcore_hi⟩, ?_⟩
      apply zZone_hull_minimal
      intro u hu
      rw [mem_zSegs_iff] at hu
      obtain ⟨hucov, hudir⟩ := hu
      simp only [Center.cover, List.mem_cons, List.not_mem_nil, or_false] at hucov
      rcases hucov with rfl | rfl | rfl
      · exact zZone_hull_contains_zSegs z' _ ((mem_zSegs_iff z' _).mpr ⟨by simp [Center.cover, z'], rfl⟩)
      · exact zZone_hull_contains_zSegs z' _ ((mem_zSegs_iff z' _).mpr ⟨by simp [Center.cover, z'], hudir⟩)
      · have hz's : s0' ∈ z'.zSegs := (mem_zSegs_iff z' s0').mpr
          ⟨by simp [Center.cover, z'], hseg0.1.trans hudir⟩
        have hc' := zZone_hull_contains_zSegs z' s0' hz's
        exact ⟨le_trans hc'.1 hsub0.1, le_trans hsub0.2 hc'.2⟩
    · cases hw
  · cases hw

theorem firstSeedFrom_preserved_of_extendsLastSeg {xs xs' : List (Seg P)}
    (hext : ExtendsLastSeg xs xs') {start seed : Nat}
    (hf : firstSeedFrom xs start = some seed) :
    firstSeedFrom xs' start = some seed := by
  obtain ⟨hlen, _, _, _⟩ := extendsLastSeg_props hext
  obtain ⟨hge, hseed_le, hsome, hbefore⟩ := firstSeedFrom_props hf
  have hsome' : (Center.window? xs' seed (seed + 3)).isSome = true := by
    cases hw : Center.window? xs seed (seed + 3) with
    | none => simp [hw] at hsome
    | some z =>
      by_cases hlt : seed + 3 < xs.length
      · rw [window?_eq_of_extendsLastSeg hext hlt, hw]; rfl
      · have heq : seed + 3 = xs.length := by omega
        obtain ⟨z', hw', _⟩ := window3_last_preserved hext hw heq
        simp [hw']
  have hbefore' : ∀ t, start ≤ t → t < seed → (Center.window? xs' t (t + 3)).isSome = false := by
    intro t ht1 ht2
    rw [window?_eq_of_extendsLastSeg hext (by omega)]
    exact hbefore t ht1 ht2
  unfold firstSeedFrom
  rw [hlen, List.find?_eq_some_iff_append]
  refine ⟨hsome', ((List.range (seed - start)).map (start + ·)),
    ((List.range (xs.length - start - (seed - start) - 1)).map (seed + 1 + ·)), ?_, ?_⟩
  · apply List.ext_getElem
    · simp; omega
    · intro idx hi1 hi2
      simp only [List.length_map, List.length_range] at hi1
      by_cases hlt : idx < seed - start
      · rw [List.getElem_append_left (by simp; omega)]
        simp [List.getElem_map, List.getElem_range]
      · by_cases heq : idx = seed - start
        · subst heq
          rw [List.getElem_append_right (by simp)]
          simp [List.getElem_map, List.getElem_range]; omega
        · rw [List.getElem_append_right (by simp; omega)]
          simp only [List.length_map, List.length_range]
          rw [List.getElem_cons]
          have hne : idx - (seed - start) ≠ 0 := by omega
          simp only [hne, ↓reduceDIte, List.getElem_map, List.getElem_range]
          omega
  · intro x hx
    rw [List.mem_map] at hx
    obtain ⟨off, hoff, rfl⟩ := hx
    rw [List.mem_range] at hoff
    have hb := hbefore' (start + off) (by omega) (by omega)
    simp [hb]

/-- 若 `t < xs.length`，则末段延伸不改变 `carryClass` 在 `t` 处是否为 `some 1`。 -/
theorem carryClass_eq_one_lt_of_extendsLastSeg {xs xs' : List (Seg P)}
    (hext : ExtendsLastSeg xs xs') {i t : Nat} (ht : t < xs.length) :
    (carryClass CarryNineParams.default xs' [] i t == some 1) =
      (carryClass CarryNineParams.default xs [] i t == some 1) := by
  obtain ⟨hlen, _, _, htake⟩ := extendsLastSeg_props hext
  unfold carryClass
  rw [carrySeed?_default_eq, carrySeed?_default_eq]
  cases hseed : firstSeedFrom xs i with
  | none =>
    cases hseed' : firstSeedFrom xs' i with
    | none => simp
    | some seed' =>
      obtain ⟨hge', hle', hsome', _⟩ := firstSeedFrom_props hseed'
      by_cases hlt_s : seed' + 3 < xs.length
      · have hsome_xs : (Center.window? xs seed' (seed' + 3)).isSome = true := by
          rw [← window?_eq_of_extendsLastSeg hext hlt_s]; exact hsome'
        unfold firstSeedFrom at hseed
        rw [List.find?_eq_none] at hseed
        have hmem : seed' ∈ (List.range (xs.length - i)).map (i + ·) := by
          rw [List.mem_map]
          exact ⟨seed' - i, List.mem_range.mpr (by omega), by omega⟩
        exact False.elim (hseed seed' hmem hsome_xs)
      · have hlt_t : t < seed' + 3 := by omega
        simp [Bind.bind, Option.bind, hlt_t]
  | some seed =>
    have hseed' := firstSeedFrom_preserved_of_extendsLastSeg hext hseed
    rw [hseed']
    simp only [Bind.bind, Option.bind, hlen]
    by_cases hrange : (decide (t > xs.length) || decide (t < seed + 3)) = true
    · simp [hrange]
    · have hrf : (decide (t > xs.length) || decide (t < seed + 3)) = false := Bool.eq_false_iff.mpr hrange
      simp only [hrf, Bool.false_eq_true, ↓reduceIte]
      have hcap_eq : (decide (seed + 9 ≤ t) && (Center.window? xs' seed (seed + 9)).isSome) =
          (decide (seed + 9 ≤ t) && (Center.window? xs seed (seed + 9)).isSome) := by
        by_cases h9 : seed + 9 ≤ t
        · rw [window?_eq_of_extendsLastSeg hext (by omega)]
        · simp [h9]
      rw [hcap_eq]
      split
      · rename_i hcap
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcap
        by_cases hjc : (t != seed + 9) = true
        · simp [hjc]
        · have hjcf : (t != seed + 9) = false := Bool.eq_false_iff.mpr hjc
          simp only [hjcf, Bool.false_eq_true, ↓reduceIte]
          have h9eq : nineAt xs' seed = nineAt xs seed := by
            unfold nineAt
            dsimp only
            have hw9 := window?_eq_of_extendsLastSeg hext (a := seed) (b := seed + 9) (by omega)
            have hc1 : BlockRule.coarsen xs' seed (seed + 3) .firstSegment =
                BlockRule.coarsen xs seed (seed + 3) .firstSegment := by
              unfold BlockRule.coarsen
              rw [hlen, extract_eq_of_extendsLastSeg hext (by omega)]
            have hc2 : BlockRule.coarsen xs' (seed + 3) (seed + 6) .firstSegment =
                BlockRule.coarsen xs (seed + 3) (seed + 6) .firstSegment := by
              unfold BlockRule.coarsen
              rw [hlen, extract_eq_of_extendsLastSeg hext (by omega)]
            have hc3 : BlockRule.coarsen xs' (seed + 6) (seed + 9) .firstSegment =
                BlockRule.coarsen xs (seed + 6) (seed + 9) .firstSegment := by
              unfold BlockRule.coarsen
              rw [hlen, extract_eq_of_extendsLastSeg hext (by omega)]
            rw [hw9, hc1, hc2, hc3]
          simp [nineEnd?, h9eq]
      · have hetp_eq : earlyTimingPullback xs' seed t = earlyTimingPullback xs seed t := by
          unfold earlyTimingPullback
          rw [htake t ht]
        have hbew_eq : blockExtWithin CarryNineParams.default.carryBound (xs'.extract i t) =
            blockExtWithin CarryNineParams.default.carryBound (xs.extract i t) := by
          rw [extract_eq_of_extendsLastSeg hext ht]
        rw [hetp_eq, hbew_eq]
        split
        · rfl
        · split
          · rfl
          · dsimp only [CarryNineParams.default]
            cases Center.window? xs' seed t <;> cases xs'[t]? <;>
              cases Center.window? xs seed t <;> cases xs[t]? <;>
              simp

private theorem takeWhile_len_le {α : Type _} (p : α → Bool) :
    ∀ l : List α, (l.takeWhile p).length ≤ l.length
  | [] => Nat.le_refl 0
  | a :: t => by
    unfold List.takeWhile
    cases p a
    · simp
    · simp [takeWhile_len_le p t]

private theorem takeWhile_all_true {α : Type _} (p : α → Bool) :
    ∀ l : List α, ∀ x ∈ l.takeWhile p, p x = true
  | [] => by simp
  | a :: t => by
    intro x hx
    unfold List.takeWhile at hx
    cases h : p a with
    | false => simp [h] at hx
    | true =>
      simp only [h, List.mem_cons] at hx
      rcases hx with rfl | ht
      · exact h
      · exact takeWhile_all_true p t x ht

private theorem takeWhile_take_of_all_true {α : Type _} (p : α → Bool) :
    ∀ (l : List α) (k : Nat), k ≤ l.length → (∀ x ∈ l.take k, p x = true) →
      k ≤ (l.takeWhile p).length
  | _, 0, _, _ => Nat.zero_le _
  | [], k + 1, hk, _ => by simp at hk
  | a :: t, k + 1, hk, hall => by
    have ha : p a = true := hall a (by simp)
    unfold List.takeWhile
    simp only [ha, List.length_cons]
    have ih := takeWhile_take_of_all_true p t k (by simp at hk; omega)
      (fun x hx => hall x (by simp [hx]))
    omega

theorem extRun_ge_iff_window?_isSome {xs : List (Seg P)} {s k : Nat} (hk3 : 3 ≤ k) :
    k ≤ extRun xs s ↔ (Center.window? xs s (s + k)).isSome = true := by
  constructor
  · intro hge
    unfold extRun at hge
    cases hd : xs.drop s with
    | nil => simp [hd] at hge; omega
    | cons a t1 =>
      cases t1 with
      | nil => simp [hd] at hge; omega
      | cons b t2 =>
        cases t2 with
        | nil => simp [hd] at hge; omega
        | cons c tail =>
          simp only [hd] at hge
          split at hge
          · rename_i hk
            have htw_len : k - 3 ≤ (tail.takeWhile (fun u => decide (overlaps ⟨_, _, hk⟩ u.range))).length := by omega
            have htail_len : k - 3 ≤ tail.length := le_trans htw_len (takeWhile_len_le _ tail)
            have hxs_len : s + k ≤ xs.length := by
              have hdl : (xs.drop s).length = xs.length - s := List.length_drop
              rw [hd] at hdl; simp at hdl; omega
            have hext : xs.extract s (s + k) = a :: b :: c :: tail.take (k - 3) := by
              rw [List.extract_eq_take_drop, hd]
              have hksub : s + k - s = (k - 3) + 3 := by omega
              rw [hksub]; rfl
            have hall : ∀ u ∈ tail.take (k - 3),
                overlaps ⟨(Center.seedBounds a b c).1, (Center.seedBounds a b c).2, hk⟩ u.range := by
              intro u hu
              have hpre_tw : tail.take (k - 3) <+: tail.takeWhile (fun v => decide (overlaps ⟨_, _, hk⟩ v.range)) := by
                have hp1 : tail.take (k - 3) <+: tail := List.take_prefix (k - 3) tail
                have hp2 : tail.takeWhile (fun v : Seg P => decide (overlaps ⟨_, _, hk⟩ v.range)) <+: tail :=
                  List.takeWhile_prefix (fun v : Seg P => decide (overlaps ⟨_, _, hk⟩ v.range))
                obtain ⟨r1, hr1⟩ := hp1
                obtain ⟨r2, hr2⟩ := hp2
                refine ⟨(tail.takeWhile (fun v : Seg P => decide (overlaps ⟨_, _, hk⟩ v.range))).drop (k - 3), ?_⟩
                apply List.ext_getElem
                · simp only [List.length_append, List.length_take, List.length_drop]; omega
                · intro idx hi1 hi2
                  simp only [List.length_append, List.length_take, List.length_drop] at hi1
                  by_cases hlt : idx < k - 3
                  · rw [List.getElem_append_left (by simp; omega)]
                    have hopt1 := congrArg (·[idx]?) hr1
                    have hopt2 := congrArg (·[idx]?) hr2
                    rw [List.getElem?_append_left (by simp; omega)] at hopt1
                    rw [List.getElem?_append_left (by omega)] at hopt2
                    have hEq := hopt1.trans hopt2.symm
                    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by omega)] at hEq
                    exact Option.some.inj hEq
                  · rw [List.getElem_append_right (by simp; omega)]
                    have htk_len : (tail.take (k - 3)).length = k - 3 := by simp; omega
                    simp only [htk_len, List.getElem_drop, Nat.add_sub_cancel' (by omega : k - 3 ≤ idx)]
              have hu_tw : u ∈ tail.takeWhile (fun v : Seg P => decide (overlaps ⟨_, _, hk⟩ v.range)) := by
                obtain ⟨suf, hsuf⟩ := hpre_tw
                rw [← hsuf]
                exact List.mem_append_left suf hu
              exact of_decide_eq_true (takeWhile_all_true _ tail u hu_tw)
            unfold Center.window?
            have hnot : ¬ (s + k > xs.length) := by omega
            simp only [hnot, ↓reduceIte, hext, hk, ↓reduceDIte]
            split
            · rfl
            · contradiction
          · omega
  · intro hsome
    cases hw : Center.window? xs s (s + k) with
    | none => simp [hw] at hsome
    | some z =>
      obtain ⟨_, _, _, hle, hext⟩ := window?_info hw
      rw [List.extract_eq_take_drop] at hext
      have hksub : s + k - s = (k - 3) + 3 := by omega
      rw [hksub] at hext
      unfold extRun
      cases hd : xs.drop s with
      | nil => simp [hd, Center.cover] at hext
      | cons a t1 =>
        cases t1 with
        | nil => simp [hd, Center.cover] at hext
        | cons b t2 =>
          cases t2 with
          | nil => simp [hd, Center.cover] at hext
          | cons c tail =>
            rw [hd] at hext
            simp only [Center.cover, List.take_succ_cons, List.cons.injEq] at hext
            obtain ⟨rfl, rfl, rfl, hmore⟩ := hext
            have hhk : (Center.seedBounds z.a z.b z.c).1 ≤ (Center.seedBounds z.a z.b z.c).2 := z.seed
            simp only [hhk, ↓reduceDIte]
            have htail_len : k - 3 ≤ tail.length := by
              have hdl : (xs.drop s).length = xs.length - s := List.length_drop
              rw [hd] at hdl; simp at hdl; omega
            have hall : ∀ u ∈ tail.take (k - 3),
                decide (overlaps ⟨(Center.seedBounds z.a z.b z.c).1, (Center.seedBounds z.a z.b z.c).2, hhk⟩ u.range) = true := by
              intro u hu
              rw [hmore] at hu
              exact decide_eq_true (z.extension u hu)
            have hlen_tw := takeWhile_take_of_all_true _ tail (k - 3) htail_len hall
            omega

theorem extRun_le_length (l : List (Seg P)) (s : Nat) : extRun l s ≤ l.length - s := by
  unfold extRun
  cases hd : l.drop s with
  | nil => simp
  | cons a t1 =>
    cases t1 with
    | nil => simp
    | cons b t2 =>
      cases t2 with
      | nil => simp
      | cons c tail =>
        dsimp only
        split
        · rename_i hk
          have h1 := takeWhile_len_le
            (fun u : Seg P => decide (overlaps ⟨(Center.seedBounds a b c).1, (Center.seedBounds a b c).2, hk⟩ u.range))
            tail
          have h2 : (l.drop s).length = l.length - s := List.length_drop
          rw [hd] at h2; simp at h2; omega
        · simp

/-- 在不构成前 9 段中枢（或块长 `< 10`）条件下，`blockExtWithin 9 (xs.extract i xs.length)` 在末段延伸下保持。 -/
theorem blockExtWithin_preserved_of_no_window9 {xs xs' : List (Seg P)}
    (hext : ExtendsLastSeg xs xs') {i : Nat}
    (hbew : blockExtWithin 9 (xs.extract i xs.length) = true)
    (hsafe : xs.length < i + 10 ∨ (Center.window? xs (xs.length - 10) (xs.length - 1)).isNone = true) :
    blockExtWithin 9 (xs'.extract i xs.length) = true := by
  obtain ⟨hlen, _, hlt, _⟩ := extendsLastSeg_props hext
  have hlen_ext1 : (xs.extract i xs.length).length = xs.length - i := by
    rw [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
  have hlen_ext2 : (xs'.extract i xs.length).length = xs.length - i := by
    rw [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
  unfold blockExtWithin at hbew ⊢
  rw [List.all_eq_true] at hbew ⊢
  intro s hs_mem
  rw [List.mem_range, hlen_ext2] at hs_mem
  have hbound : extRun (xs.extract i xs.length) s ≤ 9 :=
    of_decide_eq_true (hbew s (by rw [List.mem_range, hlen_ext1]; exact hs_mem))
  simp only [decide_eq_true_eq]
  by_contra hgt
  have h10 : 10 ≤ extRun (xs'.extract i xs.length) s := by omega
  have hlen_s : s + 10 ≤ xs.length - i := by
    have := extRun_le_length (xs'.extract i xs.length) s; omega
  have hwin10' : (Center.window? (xs'.extract i xs.length) s (s + 10)).isSome = true :=
    (extRun_ge_iff_window?_isSome (by omega)).mp h10
  by_cases hlt10 : s + 10 < xs.length - i
  · -- 所有 10 段都在末段之前，故 `xs.extract i xs.length` 在 `s..s+10` 上完全相同，矛盾于 `hbound`
    have hext_same : (xs'.extract i xs.length).extract s (s + 10) =
        (xs.extract i xs.length).extract s (s + 10) := by
      rw [List.extract_eq_take_drop, List.extract_eq_take_drop,
          List.extract_eq_take_drop, List.extract_eq_take_drop]
      apply List.ext_getElem
      · simp [List.length_take, List.length_drop]; omega
      · intro idx hi1 hi2
        simp only [List.length_take, List.length_drop] at hi1 hi2
        simp only [List.getElem_take, List.getElem_drop]
        have hopt := hlt (i + (s + idx)) (by omega)
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hopt
        exact Option.some.inj hopt
    have hwin10 : (Center.window? (xs.extract i xs.length) s (s + 10)).isSome = true := by
      unfold Center.window? at hwin10' ⊢
      have h1 : ¬ (s + 10 > (xs'.extract i xs.length).length) := by omega
      have h2 : ¬ (s + 10 > (xs.extract i xs.length).length) := by omega
      simp only [h1, ↓reduceIte, hext_same] at hwin10'
      simp only [h2, ↓reduceIte]
      exact hwin10'
    have h10_xs := (extRun_ge_iff_window?_isSome (by omega)).mpr hwin10
    omega
  · -- `s + 10 = xs.length - i`，故 `i + 10 ≤ xs.length` 且 `s..s+9` 与 `xs[n-10..n-1)` 相同，
    -- 而 `extRun ≥ 10` 蕴含 `window? (s..s+9)` 存在，与 `hsafe` 矛盾
    have hge10 : i + 10 ≤ xs.length := by omega
    rcases hsafe with hlt_i10 | hnone9
    · omega
    · have h9 : 9 ≤ extRun (xs'.extract i xs.length) s := by omega
      have hwin9' : (Center.window? (xs'.extract i xs.length) s (s + 9)).isSome = true :=
        (extRun_ge_iff_window?_isSome (by omega)).mp h9
      have hext_eq : (xs'.extract i xs.length).extract s (s + 9) =
          xs.extract (xs.length - 10) (xs.length - 1) := by
        rw [List.extract_eq_take_drop, List.extract_eq_take_drop, List.extract_eq_take_drop]
        apply List.ext_getElem
        · simp [List.length_take, List.length_drop]; omega
        · intro idx hi1 hi2
          simp only [List.length_take, List.length_drop] at hi1 hi2
          simp only [List.getElem_take, List.getElem_drop]
          have hopt := hlt (i + (s + idx)) (by omega)
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hopt
          have hidx_eq : i + (s + idx) = xs.length - 10 + idx := by omega
          simpa [hidx_eq] using Option.some.inj hopt
      have hsome9_xs : (Center.window? xs (xs.length - 10) (xs.length - 1)).isSome = true := by
        unfold Center.window? at hwin9' ⊢
        have h1 : ¬ (s + 9 > (xs'.extract i xs.length).length) := by omega
        have h2 : ¬ (xs.length - 1 > xs.length) := by omega
        simp only [h1, ↓reduceIte, hext_eq] at hwin9'
        simp only [h2, ↓reduceIte]
        cases hsp : xs.extract (xs.length - 10) (xs.length - 1) with
        | nil => simp [hsp] at hwin9'
        | cons a t1 =>
          cases t1 with
          | nil => simp [hsp] at hwin9'
          | cons b t2 =>
            cases t2 with
            | nil => simp [hsp] at hwin9'
            | cons c tail =>
              simp only [hsp] at hwin9' ⊢
              by_cases hk : (Center.seedBounds a b c).1 ≤ (Center.seedBounds a b c).2
              · simp only [hk, ↓reduceDIte] at hwin9' ⊢
                split at hwin9'
                · rename_i he
                  split
                  · rfl
                  · contradiction
                · cases hwin9'
              · simp only [hk, ↓reduceDIte] at hwin9'; cases hwin9'
      rw [Option.isNone_iff_eq_none] at hnone9
      simp [hnone9] at hsome9_xs

/-- `Zigzag` 上 `earlyTimingPullback xs seed xs.length = true` 在末段延伸下恒保持为真。 -/
theorem zigzag_earlyTimingPullback_last_preserved (zz : Zigzag P) {xs' : List (Seg P)}
    (hext : ExtendsLastSeg zz.toAltSeq.items xs') {seed : Nat}
    (hetp : earlyTimingPullback zz.toAltSeq.items seed zz.toAltSeq.items.length = true) :
    earlyTimingPullback xs' seed zz.toAltSeq.items.length = true := by
  obtain ⟨hlen, _, hlt, _⟩ := extendsLastSeg_props hext
  set xs := zz.toAltSeq.items
  have htake_xs : xs.take xs.length = xs := List.take_length
  have htake_xs' : xs'.take xs.length = xs' := by rw [← hlen, List.take_length]
  unfold earlyTimingPullback at hetp ⊢
  rw [htake_xs] at hetp
  rw [htake_xs']
  rw [List.any_eq_true] at hetp ⊢
  obtain ⟨extra, hex_mem, hex_true⟩ := hetp
  refine ⟨extra, hex_mem, ?_⟩
  cases hwz : Center.window? xs seed (seed + 3 + extra) with
  | none => simp [hwz] at hex_true
  | some z =>
    simp only [hwz] at hex_true
    cases hdep : (z.departureIndex? .up xs <|> z.departureIndex? .down xs) with
    | none => simp [hdep] at hex_true
    | some k =>
      simp only [hdep, Option.bind_some] at hex_true
      cases hfn : firstSeedFrom xs (k + 1) with
      | none => simp [hfn] at hex_true
      | some n =>
        simp only [hfn, Option.any_some] at hex_true
        cases hwn : Center.window? xs n xs.length with
        | none => simp [hwn] at hex_true
        | some nxt =>
          simp only [hwn, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hex_true
          obtain ⟨hcov_le9, hexp⟩ := hex_true
          have hn_ge : k + 1 ≤ n := (firstSeedFrom_props hfn).1
          have hn_le3 : n + 3 ≤ xs.length := (window?_info hwn).2.2.1
          have hdep_one : z.departureIndex? .up xs = some k ∨ z.departureIndex? .down xs = some k := by
            cases hu : z.departureIndex? .up xs with
            | some k' =>
              rw [hu] at hdep
              change some k' = some k at hdep
              exact Or.inl hdep
            | none =>
              rw [hu] at hdep
              change z.departureIndex? .down xs = some k at hdep
              exact Or.inr hdep
          have hk_eq : k = z.stop - 1 := by
            rcases hdep_one with hdu | hdd
            · exact (zigzag_departureIndex?_eq_stop_sub_one zz hwz hdu).1
            · exact (zigzag_departureIndex?_eq_stop_sub_one zz hwz hdd).1
          have hzstop : z.stop = seed + 3 + extra := (window?_info hwz).2.1
          have hz_lt : seed + 3 + extra < xs.length := by omega
          have hwz' : Center.window? xs' seed (seed + 3 + extra) = some z := by
            rw [window?_eq_of_extendsLastSeg hext hz_lt]; exact hwz
          have hdep' : (z.departureIndex? .up xs' <|> z.departureIndex? .down xs') = some k := by
            have hsh_eq : ∀ d m, m ≤ z.stop → z.thirdShapeAt d xs' m = z.thirdShapeAt d xs m := by
              intro d m hm
              unfold Center.thirdShapeAt
              have hext_z := extract_eq_of_extendsLastSeg hext (a := z.start) (b := z.stop) (by omega)
              have hm1 := hlt m (by omega)
              have hm2 := hlt (m + 1) (by omega)
              rw [hext_z, hm1, hm2]
            have hfs_eq : ∀ d, z.firstShapeIndex? d xs' = z.firstShapeIndex? d xs := by
              intro d
              unfold Center.firstShapeIndex?
              simp only [List.find?_cons, List.find?_nil, hsh_eq d (z.stop - 1) (by omega), hsh_eq d z.stop le_rfl]
            have hdi_eq : ∀ d, z.departureIndex? d xs' = z.departureIndex? d xs := by
              intro d
              unfold Center.departureIndex? Center.thirdAt
              simp [hfs_eq d]
            rw [hdi_eq .up, hdi_eq .down, hdep]
          have hfn' : firstSeedFrom xs' (k + 1) = some n :=
            firstSeedFrom_preserved_of_extendsLastSeg hext hfn
          simp only [hwz', hdep', Option.bind_some, hfn', Option.any_some]
          by_cases hge4 : n + 4 ≤ xs.length
          · obtain ⟨nxt', hwn', hcore_eq, hst_eq, hstop_eq, hhull_sub⟩ :=
              window?_last_preserved hext hwn hge4
            have hcov_eq : nxt'.cover.length = nxt.cover.length := by
              have h1 : nxt'.start + nxt'.cover.length = nxt'.stop := rfl
              have h2 : nxt.start + nxt.cover.length = nxt.stop := rfl
              omega
            have hexp' : expandsWith z nxt' = true := by
              have hzc := zZone_core z
              have hnc := zZone_core nxt
              have hnc' := zZone_core nxt'
              unfold expandsWith relPos at hexp ⊢
              rw [hzc, hnc] at hexp
              rw [hzc, hnc', hcore_eq]
              by_cases hngU : gapUp z.zZone.hull nxt.zZone.hull
              · simp [hngU] at hexp
              · by_cases hngD : gapDown z.zZone.hull nxt.zZone.hull
                · simp [hngU, hngD] at hexp
                · simp only [hngU, hngD, ↓reduceIte] at hexp
                  have hngU' : ¬ gapUp z.zZone.hull nxt'.zZone.hull :=
                    fun hg => hngU (lt_of_lt_of_le hg hhull_sub.1)
                  have hngD' : ¬ gapDown z.zZone.hull nxt'.zZone.hull :=
                    fun hg => hngD (lt_of_le_of_lt hhull_sub.2 hg)
                  simp only [hngU', hngD', ↓reduceIte]
                  exact hexp
            simp [hwn', hcov_eq, hcov_le9, hexp']
          · have hn3 : n + 3 = xs.length := by omega
            obtain ⟨nxt', hwn', ha_eq, hb_eq, hseg_c, _, hhull_sub⟩ :=
              window3_last_preserved hext (by simpa [hn3] using hwn) hn3
            have hwn'' : Center.window? xs' n xs.length = some nxt' := by simpa [hn3] using hwn'
            have hcov_le9' : nxt'.cover.length ≤ 9 := by
              have hst := (window?_info hwn'').1
              have hsp := (window?_info hwn'').2.1
              unfold Center.stop at hsp; omega
            have hk1_eq : k + 1 = z.stop := by omega
            have hsh_dir : (∃ lv, xs[z.stop]? = some lv ∧ z.leavesUp lv) ∨
                (∃ lv, xs[z.stop]? = some lv ∧ z.leavesDown lv) := by
              rcases hdep_one with hdu | hdd
              · have hsh := thirdAt_imp_thirdShapeAt ((departureIndex?_eq_some_iff z .up xs k).mp hdu)
                rw [thirdShapeAt_up_iff] at hsh
                obtain ⟨_, _, back, _, hback, _, _, _, hup⟩ := hsh
                rw [hk1_eq] at hback
                exact Or.inl ⟨back, hback, hup⟩
              · have hsh := thirdAt_imp_thirdShapeAt ((departureIndex?_eq_some_iff z .down xs k).mp hdd)
                rw [thirdShapeAt_down_iff] at hsh
                obtain ⟨_, _, back, _, hback, _, _, _, hdn⟩ := hsh
                rw [hk1_eq] at hback
                exact Or.inr ⟨back, hback, hdn⟩
            have hgap_core' : gapUp z.core nxt'.core ∨ gapDown z.core nxt'.core := by
              rw [hk1_eq] at hfn
              rcases hsh_dir with ⟨lv, hlv, hup⟩ | ⟨lv, hlv, hdn⟩
              · left
                obtain ⟨hgap_old, _⟩ := zigzag_next_seed_after_leavesUp zz (by simpa [hzstop] using hwz) hlv hup hfn hwn
                rcases zigzag_firstSeedFrom_le_succ zz hfn with rfl | rfl
                · have hna : nxt'.a = lv := by
                    rw [ha_eq, window?_a_eq hwn]
                    have hlt_lv : z.stop < xs.length := by omega
                    rw [List.getElem?_eq_getElem hlt_lv] at hlv
                    exact Option.some.inj hlv
                  have hsub_a := (seed_contains_core nxt').1
                  rw [hna] at hsub_a
                  exact lt_of_lt_of_le hup hsub_a.1
                · have hlt_lv : z.stop < xs.length := by omega
                  have hlv_eq : xs[z.stop]'hlt_lv = lv := by
                    rw [List.getElem?_eq_getElem hlt_lv] at hlv; exact Option.some.inj hlv
                  obtain ⟨sPrev, hprev, _, hov⟩ := window?_getElem?_overlaps hwz (t := z.stop - 1) (by omega) (by omega)
                  have hsp_eq : xs[z.stop - 1]'(by omega) = sPrev := by
                    rw [List.getElem?_eq_getElem (by omega)] at hprev; exact Option.some.inj hprev
                  have hja0 : JoinedAltPair sPrev lv := by
                    rw [← hsp_eq, ← hlv_eq]
                    simpa [Nat.sub_add_cancel (by omega : 1 ≤ z.stop)] using
                      zigzag_joinedAltPair zz (i := z.stop - 1) (by change _ < xs.length; omega)
                  obtain ⟨_, hd_lv, _⟩ := leavesUp_thirdBuyEvent_of_joinedAlt hov hup hja0
                  have hja1 := zigzag_joinedAltPair zz (i := z.stop) (by change _ < xs.length; omega)
                  have hja2 := zigzag_joinedAltPair zz (i := z.stop + 1) (by change _ < xs.length; omega)
                  have hja3 := zigzag_joinedAltPair zz (i := z.stop + 2) (by change _ < xs.length; omega)
                  have hd1 : (xs[z.stop + 1]'(by omega)).dir = .up := by
                    cases h : (xs[z.stop + 1]'(by omega)).dir with
                    | up => rfl
                    | down =>
                      have := hja1.1; rw [hlv_eq, hd_lv] at this
                      exact False.elim (this h.symm)
                  have hd2 : (xs[z.stop + 2]'(by omega)).dir = .down := by
                    cases h : (xs[z.stop + 2]'(by omega)).dir with
                    | down => rfl
                    | up =>
                      have := hja2.1; rw [hd1] at this
                      exact False.elim (this h.symm)
                  have hd3 : (xs[z.stop + 3]'(by omega)).dir = .up := by
                    cases h : (xs[z.stop + 3]'(by omega)).dir with
                    | up => rfl
                    | down =>
                      have := hja3.1; rw [hd2] at this
                      exact False.elim (this h.symm)
                  have hnc_eq : nxt.c = xs[z.stop + 3]'(by omega) := by
                    have hcov := (window?_info hwn).2.2.2.2
                    have hget : nxt.cover[2]? = (xs.extract (z.stop + 1) xs.length)[2]? :=
                      congrArg (·[2]?) hcov.symm
                    rw [List.extract_eq_take_drop, List.getElem?_eq_getElem (by simp [Center.cover]),
                        List.getElem?_eq_getElem (by simp [List.length_take, List.length_drop]; omega)] at hget
                    simpa [Center.cover, List.getElem_take, List.getElem_drop,
                      show z.stop + 1 + 2 = z.stop + 3 by omega] using Option.some.inj hget
                  have hlo_c' : nxt'.c.range.lo = nxt.c.range.lo :=
                    extendsSeg_lo_eq_of_up hseg_c (by rw [hnc_eq]; exact hd3)
                  have hcore_lo_eq : nxt'.core.lo = nxt.core.lo := by
                    simp [Center.core, Center.seedBounds, ha_eq, hb_eq, hlo_c']
                  unfold gapUp at hgap_old ⊢
                  rw [hcore_lo_eq]; exact hgap_old
              · right
                obtain ⟨hgap_old, _⟩ := zigzag_next_seed_after_leavesDown zz (by simpa [hzstop] using hwz) hlv hdn hfn hwn
                rcases zigzag_firstSeedFrom_le_succ zz hfn with rfl | rfl
                · have hna : nxt'.a = lv := by
                    rw [ha_eq, window?_a_eq hwn]
                    have hlt_lv : z.stop < xs.length := by omega
                    rw [List.getElem?_eq_getElem hlt_lv] at hlv
                    exact Option.some.inj hlv
                  have hsub_a := (seed_contains_core nxt').1
                  rw [hna] at hsub_a
                  exact lt_of_le_of_lt hsub_a.2 hdn
                · have hlt_lv : z.stop < xs.length := by omega
                  have hlv_eq : xs[z.stop]'hlt_lv = lv := by
                    rw [List.getElem?_eq_getElem hlt_lv] at hlv; exact Option.some.inj hlv
                  obtain ⟨sPrev, hprev, _, hov⟩ := window?_getElem?_overlaps hwz (t := z.stop - 1) (by omega) (by omega)
                  have hsp_eq : xs[z.stop - 1]'(by omega) = sPrev := by
                    rw [List.getElem?_eq_getElem (by omega)] at hprev; exact Option.some.inj hprev
                  have hja0 : JoinedAltPair sPrev lv := by
                    rw [← hsp_eq, ← hlv_eq]
                    simpa [Nat.sub_add_cancel (by omega : 1 ≤ z.stop)] using
                      zigzag_joinedAltPair zz (i := z.stop - 1) (by change _ < xs.length; omega)
                  obtain ⟨_, hd_lv, _⟩ := leavesDown_thirdSellEvent_of_joinedAlt hov hdn hja0
                  have hja1 := zigzag_joinedAltPair zz (i := z.stop) (by change _ < xs.length; omega)
                  have hja2 := zigzag_joinedAltPair zz (i := z.stop + 1) (by change _ < xs.length; omega)
                  have hja3 := zigzag_joinedAltPair zz (i := z.stop + 2) (by change _ < xs.length; omega)
                  have hd1 : (xs[z.stop + 1]'(by omega)).dir = .down := by
                    cases h : (xs[z.stop + 1]'(by omega)).dir with
                    | down => rfl
                    | up =>
                      have := hja1.1; rw [hlv_eq, hd_lv] at this
                      exact False.elim (this h.symm)
                  have hd2 : (xs[z.stop + 2]'(by omega)).dir = .up := by
                    cases h : (xs[z.stop + 2]'(by omega)).dir with
                    | up => rfl
                    | down =>
                      have := hja2.1; rw [hd1] at this
                      exact False.elim (this h.symm)
                  have hd3 : (xs[z.stop + 3]'(by omega)).dir = .down := by
                    cases h : (xs[z.stop + 3]'(by omega)).dir with
                    | down => rfl
                    | up =>
                      have := hja3.1; rw [hd2] at this
                      exact False.elim (this h.symm)
                  have hnc_eq : nxt.c = xs[z.stop + 3]'(by omega) := by
                    have hcov := (window?_info hwn).2.2.2.2
                    have hget : nxt.cover[2]? = (xs.extract (z.stop + 1) xs.length)[2]? :=
                      congrArg (·[2]?) hcov.symm
                    rw [List.extract_eq_take_drop, List.getElem?_eq_getElem (by simp [Center.cover]),
                        List.getElem?_eq_getElem (by simp [List.length_take, List.length_drop]; omega)] at hget
                    simpa [Center.cover, List.getElem_take, List.getElem_drop,
                      show z.stop + 1 + 2 = z.stop + 3 by omega] using Option.some.inj hget
                  have hhi_c' : nxt'.c.range.hi = nxt.c.range.hi :=
                    extendsSeg_hi_eq_of_down hseg_c (by rw [hnc_eq]; exact hd3)
                  have hcore_hi_eq : nxt'.core.hi = nxt.core.hi := by
                    simp [Center.core, Center.seedBounds, ha_eq, hb_eq, hhi_c']
                  unfold gapDown gapUp at hgap_old ⊢
                  rw [hcore_hi_eq]; exact hgap_old
            have hexp' : expandsWith z nxt' = true := by
              have hzc := zZone_core z
              have hnc' := zZone_core nxt'
              unfold expandsWith relPos at hexp ⊢
              rw [hzc, hnc']
              by_cases hngU : gapUp z.zZone.hull nxt.zZone.hull
              · simp [hngU] at hexp
              · by_cases hngD : gapDown z.zZone.hull nxt.zZone.hull
                · simp [hngU, hngD] at hexp
                · have hngU' : ¬ gapUp z.zZone.hull nxt'.zZone.hull :=
                    fun hg => hngU (lt_of_lt_of_le hg hhull_sub.1)
                  have hngD' : ¬ gapDown z.zZone.hull nxt'.zZone.hull :=
                    fun hg => hngD (lt_of_le_of_lt hhull_sub.2 hg)
                  simp only [hngU', hngD', ↓reduceIte]
                  rcases hgap_core' with hcu | hcd
                  · simp [hcu]
                  · have hncu : ¬ gapUp z.core nxt'.core := fun h => gapUp_not_gapDown h hcd
                    simp [hncu, hcd]
            simp [hwn'', hcov_le9', hexp']

/-! ## 三、单步 `isLiveSafeExtra` 保持与猜想 4 (c) 主定理 -/

/-- 由默认九段规则的原确认条件 `confirmed = true` 推出唯一占优块尾 `winners = [j]`。 -/
theorem winners_eq_of_carryNine_confirmed {xs : List (Seg P)} {k i j : Nat} {past : List Nat}
    (hconf : (carryNineRule CarryNineParams.default).confirmed k xs past i j = true) :
    winners (carryNineRule CarryNineParams.default) k xs past i = [j] := by
  have hmem_ends : ∃ sc, (j, sc) ∈ (carryNineRule CarryNineParams.default).ends k xs past i := by
    have hconf' := hconf
    simp only [carryNineRule, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hconf'
    rcases hconf' with hsc2 | ⟨⟨_, hatcap⟩, _⟩
    · have hcls1 : carryClass CarryNineParams.default xs past i j = some 1 :=
        (carryScore_upgrade_iff _ _ _ _ _).mp (Or.inr hsc2)
      have hge3 : i + 3 ≤ j ∧ j ≤ xs.length := by
        unfold carryClass at hcls1
        rw [carrySeed?_default_eq] at hcls1
        cases hs : firstSeedFrom xs i with
        | none => simp [hs] at hcls1
        | some seed =>
          have hgs := (firstSeedFrom_props hs).1
          rw [hs] at hcls1
          simp only [Bind.bind, Option.bind] at hcls1
          split at hcls1
          · cases hcls1
          · rename_i hr
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hr
            omega
      refine ⟨2, ?_⟩
      unfold BlockRule.ends
      rw [List.mem_filterMap]
      exact ⟨j, List.mem_range.mpr (by omega), by simp [show i < j by omega, carryNineRule, hsc2]⟩
    · unfold atCarryCap at hatcap
      rw [carrySeed?_default_eq] at hatcap
      cases hs : firstSeedFrom xs i with
      | none => simp [hs] at hatcap
      | some seed =>
        simp only [hs, Option.any_some, Bool.and_eq_true, beq_iff_eq] at hatcap
        obtain ⟨hjcap, hw9⟩ := hatcap
        have hgs := (firstSeedFrom_props hs).1
        have hle9 : j ≤ xs.length := by
          cases h9 : Center.window? xs seed j with
          | none => simp [h9] at hw9
          | some z => exact (window?_info h9).2.2.2.1
        have hcls_some : carryClass CarryNineParams.default xs past i j = some 1 ∨
            carryClass CarryNineParams.default xs past i j = some 0 := by
          unfold carryClass
          rw [carrySeed?_default_eq, hs]
          simp only [Bind.bind, Option.bind]
          have hnr : ¬ (decide (j > xs.length) || decide (j < seed + 3)) = true := by
            simp; omega
          have hcap : (decide (seed + 9 ≤ j) && (Center.window? xs seed (seed + 9)).isSome) = true := by
            rw [hjcap] at hw9 ⊢
            simp [hw9]
          simp only [hnr, ↓reduceIte, hcap]
          have hne_f : (j != seed + 9) = false := by simp [hjcap]
          simp only [hne_f, Bool.false_eq_true, ↓reduceIte]
          by_cases hn : (nineEnd? CarryNineParams.default xs seed == some j) = true
          · left; simp only [hn, ↓reduceIte]
          · right
            have hnf : (nineEnd? CarryNineParams.default xs seed == some j) = false := Bool.eq_false_iff.mpr hn
            simp only [hnf, Bool.false_eq_true, ↓reduceIte]; rfl
        cases hsc : carryScore CarryNineParams.default xs past i j with
        | none =>
          unfold carryScore at hsc
          rcases hcls_some with h1 | h0
          · simp [h1] at hsc
          · simp [h0] at hsc
        | some sc =>
          refine ⟨sc, ?_⟩
          unfold BlockRule.ends
          rw [List.mem_filterMap]
          exact ⟨j, List.mem_range.mpr (by omega), by simp [show i < j by omega, carryNineRule, hsc]⟩
  obtain ⟨sc, hm⟩ := hmem_ends
  have hne : (carryNineRule CarryNineParams.default).ends k xs past i ≠ [] :=
    List.ne_nil_of_mem hm
  have hdet := carry_det k xs past i hne
  have hlen1 : (winners (carryNineRule CarryNineParams.default) k xs past i).length = 1 := by
    simpa [winners] using hdet
  obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp hlen1
  have hpref_j : (carryNineRule CarryNineParams.default).preferred k xs past i j = true :=
    (carryNine_stable CarryNineParams.default k xs xs past i j hconf List.prefix_rfl).2.1
  have hj_win : j ∈ winners (carryNineRule CarryNineParams.default) k xs past i := by
    unfold winners
    rw [List.mem_map]
    exact ⟨(j, sc), List.mem_filter.mpr ⟨hm, hpref_j⟩, rfl⟩
  rw [hw, List.mem_singleton] at hj_win
  subst hj_win
  exact hw

/-- 单步保持核心定理：在 `Zigzag` 上，若 `isLiveSafeExtra zz.toAltSeq.items i xs.length = true`
且 `ExtendsLastSeg zz.toAltSeq.items xs'`，则在 `xs'` 上默认九段规则仍原档确认 `(i, xs.length)`。 -/
theorem zigzag_confirmed_preserved_of_isLiveSafeExtra (zz : Zigzag P) {xs' : List (Seg P)}
    (hext : ExtendsLastSeg zz.toAltSeq.items xs') {i : Nat}
    (hsafe : isLiveSafeExtra zz.toAltSeq.items i zz.toAltSeq.items.length = true) :
    (carryNineRule CarryNineParams.default).confirmed 0 xs' [] i zz.toAltSeq.items.length = true := by
  obtain ⟨hlen, _, _, _⟩ := extendsLastSeg_props hext
  unfold isLiveSafeExtra at hsafe
  simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq] at hsafe
  obtain ⟨hconf, hguard⟩ := hsafe
  have hno_earlier_xs : (List.range zz.toAltSeq.items.length).any
      (fun t => carryClass CarryNineParams.default zz.toAltSeq.items [] i t == some 1) = false := by
    have hconf' := hconf
    simp only [carryNineRule, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true,
      Bool.not_eq_true'] at hconf'
    rcases hconf' with hsc2 | ⟨_, hno⟩
    · unfold carryScore at hsc2
      cases hc : carryClass CarryNineParams.default zz.toAltSeq.items [] i zz.toAltSeq.items.length with
      | none => simp [hc] at hsc2
      | some c =>
        cases c with
        | zero => simp [hc] at hsc2
        | succ c' =>
          cases c' with
          | zero =>
            simp only [hc] at hsc2
            by_cases ha : (List.range zz.toAltSeq.items.length).any
                (fun t => carryClass CarryNineParams.default zz.toAltSeq.items [] i t == some 1) = true
            · simp [ha] at hsc2
            · exact Bool.eq_false_iff.mpr ha
          | succ _ => simp [hc] at hsc2
    · exact hno
  have hno_earlier_xs' : (List.range zz.toAltSeq.items.length).any
      (fun t => carryClass CarryNineParams.default xs' [] i t == some 1) = false := by
    rw [List.any_eq_false]
    intro t ht
    rw [List.mem_range] at ht
    rw [carryClass_eq_one_lt_of_extendsLastSeg hext ht]
    exact List.any_eq_false.mp hno_earlier_xs t (List.mem_range.mpr ht)
  have hseed_ex : ∃ seed, firstSeedFrom zz.toAltSeq.items i = some seed := by
    have hconf' := hconf
    simp only [carryNineRule, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hconf'
    rcases hconf' with hsc2 | ⟨⟨_, hat⟩, _⟩
    · have hcls := (carryScore_upgrade_iff _ _ _ _ _).mp (Or.inr hsc2)
      unfold carryClass at hcls; rw [carrySeed?_default_eq] at hcls
      cases hs : firstSeedFrom zz.toAltSeq.items i with
      | none => simp [hs] at hcls
      | some seed => exact ⟨seed, rfl⟩
    · unfold atCarryCap at hat; rw [carrySeed?_default_eq] at hat
      cases hs : firstSeedFrom zz.toAltSeq.items i with
      | none => simp [hs] at hat
      | some seed => exact ⟨seed, rfl⟩
  obtain ⟨seed, hseed⟩ := hseed_ex
  have hseed' := firstSeedFrom_preserved_of_extendsLastSeg hext hseed
  by_cases hcap' : zz.toAltSeq.items.length = seed + 9 ∧
      (Center.window? xs' seed (seed + 9)).isSome = true
  · obtain ⟨hn9, hw9'⟩ := hcap'
    have hat' : atCarryCap CarryNineParams.default xs' i zz.toAltSeq.items.length = true := by
      unfold atCarryCap
      rw [carrySeed?_default_eq, hseed']
      simp [hn9, hw9']
    dsimp only [carryNineRule]
    rw [hat', hno_earlier_xs']
    simp [CarryNineParams.default]
  · have hnot_atcap_xs : atCarryCap CarryNineParams.default zz.toAltSeq.items i zz.toAltSeq.items.length = false := by
      cases hat : atCarryCap CarryNineParams.default zz.toAltSeq.items i zz.toAltSeq.items.length with
      | false => rfl
      | true =>
        unfold atCarryCap at hat
        rw [carrySeed?_default_eq, hseed] at hat
        simp only [Option.any_some, Bool.and_eq_true, beq_iff_eq] at hat
        obtain ⟨hn9, hw9⟩ := hat
        cases hz9 : Center.window? zz.toAltSeq.items seed (seed + 9) with
        | none => simp [hn9, hz9] at hw9
        | some z9 =>
          have hge4 : seed + 4 ≤ zz.toAltSeq.items.length := by omega
          obtain ⟨z9', hw9', _⟩ := window?_last_preserved hext (by simpa [hn9] using hz9) hge4
          have hsome9' : (Center.window? xs' seed (seed + 9)).isSome = true := by
            have : Center.window? xs' seed (seed + 9) = some z9' := by simpa [hn9] using hw9'
            simp [this]
          exact False.elim (hcap' ⟨hn9, hsome9'⟩)
    have hsc2 : carryScore CarryNineParams.default zz.toAltSeq.items [] i zz.toAltSeq.items.length = some 2 := by
      dsimp only [carryNineRule] at hconf
      rw [hnot_atcap_xs] at hconf
      simp only [Bool.and_false, Bool.false_and, Bool.or_false, beq_iff_eq] at hconf
      exact hconf
    have hcls1 : carryClass CarryNineParams.default zz.toAltSeq.items [] i zz.toAltSeq.items.length = some 1 :=
      (carryScore_upgrade_iff _ _ _ _ _).mp (Or.inr hsc2)
    have hguard_pb : zz.toAltSeq.items.length < i + 10 ∨
        (Center.window? zz.toAltSeq.items (zz.toAltSeq.items.length - 10)
          (zz.toAltSeq.items.length - 1)).isNone = true := by
      rcases hguard with (hat | hlt10) | hnone
      · rw [hnot_atcap_xs] at hat; cases hat
      · exact Or.inl hlt10
      · exact Or.inr hnone
    have hpb_xs : seed + 3 ≤ zz.toAltSeq.items.length ∧
        ¬ (seed + 9 ≤ zz.toAltSeq.items.length ∧
          (Center.window? zz.toAltSeq.items seed (seed + 9)).isSome = true) ∧
        earlyTimingPullback zz.toAltSeq.items seed zz.toAltSeq.items.length = true ∧
        blockExtWithin 9 (zz.toAltSeq.items.extract i zz.toAltSeq.items.length) = true := by
      unfold carryClass at hcls1
      rw [carrySeed?_default_eq, hseed] at hcls1
      simp only [Bind.bind, Option.bind] at hcls1
      split at hcls1
      · cases hcls1
      · rename_i hr
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hr
        split at hcls1
        · rename_i hcap_xs
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcap_xs
          split at hcls1
          · cases hcls1
          · rename_i hne_cap
            have hn9 : zz.toAltSeq.items.length = seed + 9 := by simpa using hne_cap
            have hat_t : atCarryCap CarryNineParams.default zz.toAltSeq.items i zz.toAltSeq.items.length = true := by
              unfold atCarryCap; rw [carrySeed?_default_eq, hseed]; simp [hn9, hcap_xs.2]
            rw [hnot_atcap_xs] at hat_t; cases hat_t
        · rename_i hncap_xs
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hncap_xs
          split at hcls1
          · rename_i hpb
            simp only [Bool.and_eq_true] at hpb
            exact ⟨hr.2, hncap_xs, hpb.1, hpb.2⟩
          · split at hcls1
            · cases hcls1
            · dsimp only [CarryNineParams.default] at hcls1
              split at hcls1
              · split at hcls1 <;> cases hcls1
              · cases hcls1
    obtain ⟨hge3, hncap_xs, hetp_xs, hbew_xs⟩ := hpb_xs
    have hncap_xs' : ¬ (seed + 9 ≤ zz.toAltSeq.items.length ∧
        (Center.window? xs' seed (seed + 9)).isSome = true) := by
      rintro ⟨h9le, hw9'⟩
      by_cases h9lt : seed + 9 < zz.toAltSeq.items.length
      · rw [window?_eq_of_extendsLastSeg hext h9lt] at hw9'
        exact hncap_xs ⟨h9le, hw9'⟩
      · exact hcap' ⟨by omega, hw9'⟩
    have hetp_xs' := zigzag_earlyTimingPullback_last_preserved zz hext hetp_xs
    have hbew_xs' := blockExtWithin_preserved_of_no_window9 hext hbew_xs hguard_pb
    have hcls1' : carryClass CarryNineParams.default xs' [] i zz.toAltSeq.items.length = some 1 := by
      unfold carryClass
      rw [carrySeed?_default_eq, hseed']
      simp only [Bind.bind, Option.bind, hlen]
      have hnr : ¬ (decide (zz.toAltSeq.items.length > zz.toAltSeq.items.length) ||
          decide (zz.toAltSeq.items.length < seed + 3)) = true := by simp; omega
      have hnc : ¬ (decide (seed + 9 ≤ zz.toAltSeq.items.length) &&
          (Center.window? xs' seed (seed + 9)).isSome) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hncap_xs'
      have hnrf : (decide (zz.toAltSeq.items.length > zz.toAltSeq.items.length) ||
          decide (zz.toAltSeq.items.length < seed + 3)) = false := Bool.eq_false_iff.mpr hnr
      have hncf : (decide (seed + 9 ≤ zz.toAltSeq.items.length) &&
          (Center.window? xs' seed (seed + 9)).isSome) = false := Bool.eq_false_iff.mpr hnc
      have hpb' : (earlyTimingPullback xs' seed zz.toAltSeq.items.length &&
          blockExtWithin CarryNineParams.default.carryBound (xs'.extract i zz.toAltSeq.items.length)) = true := by
        simp [CarryNineParams.default, CarryNineParams.carryBound, hetp_xs', hbew_xs']
      simp only [hnrf, hncf, Bool.false_eq_true, hpb', ↓reduceIte]
    have hsc2' : carryScore CarryNineParams.default xs' [] i zz.toAltSeq.items.length = some 2 := by
      unfold carryScore
      simp [hcls1', hno_earlier_xs']
    simp [carryNineRule, hsc2']

private theorem settledConfirmedWalk_step_eq (k : Nat) (ys : List (Seg P)) (past : List Nat)
    (i j : Nat)
    (hwin : winners (carryNineRule CarryNineParams.default) k ys past i = [j])
    (hsc : settledConfirmed k ys past i j = true) :
    settledConfirmedWalk k ys past i = j :: settledConfirmedWalk k ys (i :: past) j := by
  rw [settledConfirmedWalk]
  split
  · rename_i j' h
    rw [hwin] at h
    injection h with heq
    subst heq
    simp [hsc]
  · rename_i hne
    exact False.elim (hne j hwin)

/-- 通用前缀拼接引理：沿 `settledConfirmedWalk k xs past i` 走出的切点行，在任意延长 `ys` 上
到达终点 `endPos := (i :: row).getLast` 时给出恰好接续的 `pastEnd`。 -/
theorem settledConfirmedWalk_append_step {xs ys : List (Seg P)} (hpre : xs <+: ys)
    (k : Nat) (past : List Nat) (i : Nat) :
    ∃ pastEnd : List Nat,
      let row := settledConfirmedWalk k xs past i
      let endPos := (i :: row).getLast (List.cons_ne_nil _ _)
      walkRow (carryNineRule CarryNineParams.default) k ys past i =
        row ++ walkRow (carryNineRule CarryNineParams.default) k ys pastEnd endPos ∧
      settledConfirmedWalk k ys past i =
        row ++ settledConfirmedWalk k ys pastEnd endPos := by
  rcases settledConfirmedWalk_cases k xs past i with hnil | ⟨j, hwin, hsc, hcons⟩
  · refine ⟨past, ?_⟩
    simp [hnil]
  · obtain ⟨_, hm⟩ := winner_mem _ k xs hwin
    obtain ⟨hij, hjlen, _⟩ := mem_ends _ k xs hm
    have ⟨hwin_y, hsc_y⟩ := settledConfirmed_winners_stable k hpre hwin hsc
    obtain ⟨pastEnd, hw_tail, hs_tail⟩ :=
      settledConfirmedWalk_append_step hpre k (i :: past) j
    refine ⟨pastEnd, ?_⟩
    have hlast : (i :: settledConfirmedWalk k xs past i).getLast (List.cons_ne_nil _ _) =
        (j :: settledConfirmedWalk k xs (i :: past) j).getLast (List.cons_ne_nil _ _) := by
      rw [hcons]
      simp [List.getLast_cons]
    have hw_step := walkRow_cons (carryNineRule CarryNineParams.default) k ys hwin_y
    have hs_step := settledConfirmedWalk_step_eq k ys past i j hwin_y hsc_y
    dsimp only at hw_tail hs_tail ⊢
    rw [hlast, hcons, hw_step, hs_step, List.cons_append, List.cons_append, hw_tail, hs_tail]
    exact ⟨rfl, rfl⟩
termination_by xs.length - i

/-- 辅助引理：`(0 :: l).getLast = l.getLastD 0`。 -/
theorem getLast_cons_zero_eq_getLastD : ∀ l : List Nat,
    (0 :: l).getLast (List.cons_ne_nil _ _) = l.getLastD 0
  | [] => rfl
  | a :: t => by
    induction t generalizing a with
    | nil => rfl
    | cons b r ih =>
      simp only [List.getLast_cons (List.cons_ne_nil _ _)]
      have h1 : (a :: b :: r).getLastD 0 = (b :: r).getLastD 0 := rfl
      rw [h1]
      exact ih b

/-- `settledConfirmedRow k xs.dropLast` 恒为 `liveConfirmedRow k xs` 的前缀。 -/
theorem settledConfirmedRow_dropLast_prefix_liveConfirmedRow (k : Nat) (xs : List (Seg P)) :
    settledConfirmedRow k xs.dropLast <+: liveConfirmedRow k xs := by
  unfold liveConfirmedRow
  dsimp only
  split
  · exact List.prefix_append _ _
  · exact List.prefix_rfl

/-- `liveConfirmedRow k xs` 恒为 `settledConfirmedRow k xs` 的前缀（对任意段列与层深成立）。 -/
theorem liveConfirmedRow_prefix_settledConfirmedRow (k : Nat) (xs : List (Seg P)) :
    liveConfirmedRow k xs <+: settledConfirmedRow k xs := by
  unfold liveConfirmedRow
  dsimp only
  have hpre : xs.dropLast <+: xs := List.dropLast_prefix xs
  split
  · rename_i hsafe
    obtain ⟨pastEnd, _, hs_eq⟩ := settledConfirmedWalk_append_step hpre k [] 0
    dsimp only [settledConfirmedRow] at hs_eq ⊢
    rw [getLast_cons_zero_eq_getLastD] at hs_eq
    set base := settledConfirmedWalk k xs.dropLast [] 0
    set lastStart := base.getLastD 0
    have hconf0 : (carryNineRule CarryNineParams.default).confirmed 0 xs [] lastStart xs.length = true := by
      unfold isLiveSafeExtra at hsafe
      simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true] at hsafe
      exact hsafe.1
    have hwin0 := winners_eq_of_carryNine_confirmed hconf0
    have hwin_k : winners (carryNineRule CarryNineParams.default) k xs pastEnd lastStart = [xs.length] := by
      rw [carryNineRule_winners_indep CarryNineParams.default k 0 xs pastEnd [] lastStart]
      exact hwin0
    have hconf_k : (carryNineRule CarryNineParams.default).confirmed k xs pastEnd lastStart xs.length = true := by
      dsimp only [carryNineRule] at hconf0 ⊢
      rw [carryScore_past_indep CarryNineParams.default xs pastEnd [] lastStart xs.length]
      have hall_eq : (List.range xs.length).any (fun t => carryClass CarryNineParams.default xs pastEnd lastStart t == some 1) =
          (List.range xs.length).any (fun t => carryClass CarryNineParams.default xs [] lastStart t == some 1) :=
        congrArg (List.any (List.range xs.length))
          (funext fun t => congrArg (· == some 1) (carryClass_past_indep CarryNineParams.default xs pastEnd [] lastStart t))
      rw [hall_eq]
      exact hconf0
    have hsc_k : settledConfirmed k xs pastEnd lastStart xs.length = true :=
      settledConfirmed_of_confirmed hconf_k
    have hstep := settledConfirmedWalk_step_eq k xs pastEnd lastStart xs.length hwin_k hsc_k
    rw [hs_eq, hstep]
    exact ⟨settledConfirmedWalk k xs (lastStart :: pastEnd) xs.length, by simp⟩
  · exact (settledConfirmedRow_stable k hpre).2

/-- **猜想 4 (c) 主定理（`Zigzag`，任意层深）**：
对任意 `Zigzag` 段列 `xs := zz.toAltSeq.items`、任意末段沿方向推远 `ExtendsLastSeg xs xs'`、
任意前缀延长 `xs' <+: ys` 与任意层深 `k`：
`liveConfirmedRow k xs` 始终是 `walkRow R k ys [] 0` 与 `settledConfirmedRow k ys` 的前缀。 -/
theorem zigzag_liveConfirmedRow_stable_of_extendsLastSeg (zz : Zigzag P)
    {xs' ys : List (Seg P)}
    (hext : ExtendsLastSeg zz.toAltSeq.items xs') (hpre : xs' <+: ys) (k : Nat) :
    liveConfirmedRow k zz.toAltSeq.items <+:
      walkRow (carryNineRule CarryNineParams.default) k ys [] 0 ∧
    liveConfirmedRow k zz.toAltSeq.items <+: settledConfirmedRow k ys := by
  have hdrop_pre : zz.toAltSeq.items.dropLast <+: ys := (extendsLastSeg_dropLast_prefix hext).trans hpre
  unfold liveConfirmedRow
  dsimp only
  split
  · rename_i hsafe
    obtain ⟨pastEnd, hw_eq, hs_eq⟩ := settledConfirmedWalk_append_step hdrop_pre k [] 0
    dsimp only [settledConfirmedRow] at hw_eq hs_eq ⊢
    rw [getLast_cons_zero_eq_getLastD] at hw_eq hs_eq
    set base := settledConfirmedWalk k zz.toAltSeq.items.dropLast [] 0
    set lastStart := base.getLastD 0
    have hconf_xs' := zigzag_confirmed_preserved_of_isLiveSafeExtra zz hext hsafe
    have hwin_xs' := winners_eq_of_carryNine_confirmed hconf_xs'
    have hconf_xs'_k : (carryNineRule CarryNineParams.default).confirmed k xs' pastEnd lastStart
        zz.toAltSeq.items.length = true := by
      dsimp only [carryNineRule] at hconf_xs' ⊢
      rw [carryScore_past_indep CarryNineParams.default xs' pastEnd [] lastStart zz.toAltSeq.items.length]
      have hall_eq : (List.range zz.toAltSeq.items.length).any
            (fun t => carryClass CarryNineParams.default xs' pastEnd lastStart t == some 1) =
          (List.range zz.toAltSeq.items.length).any
            (fun t => carryClass CarryNineParams.default xs' [] lastStart t == some 1) :=
        congrArg (List.any (List.range zz.toAltSeq.items.length))
          (funext fun t => congrArg (· == some 1) (carryClass_past_indep CarryNineParams.default xs' pastEnd [] lastStart t))
      rw [hall_eq]
      exact hconf_xs'
    have hwin_xs'_k : winners (carryNineRule CarryNineParams.default) k xs' pastEnd lastStart =
        [zz.toAltSeq.items.length] := by
      rw [carryNineRule_winners_indep CarryNineParams.default k 0 xs' pastEnd [] lastStart]
      exact hwin_xs'
    have ⟨hwin_y, hsc_y⟩ := settledConfirmed_winners_stable k hpre hwin_xs'_k
      (settledConfirmed_of_confirmed hconf_xs'_k)
    have hw_step := walkRow_cons (carryNineRule CarryNineParams.default) k ys hwin_y
    have hs_step := settledConfirmedWalk_step_eq k ys pastEnd lastStart zz.toAltSeq.items.length hwin_y hsc_y
    rw [hw_eq, hs_eq, hw_step, hs_step]
    exact ⟨⟨walkRow (carryNineRule CarryNineParams.default) k ys (lastStart :: pastEnd)
        zz.toAltSeq.items.length, by simp⟩,
      ⟨settledConfirmedWalk k ys (lastStart :: pastEnd) zz.toAltSeq.items.length, by simp⟩⟩
  · exact settledConfirmedRow_dropLast_stable_of_extendsLastSeg hext hpre k

end

end ChanLab.Tower
