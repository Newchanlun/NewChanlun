module

public import Chan.Proofs.KlineBasics
public import Chan.Proofs.HistoryBasics

namespace Chan.Proofs.KlineBasics

open Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path

variable {P : Type*} [LinearOrder P]

@[expose] public section

/-- 按原始下标读覆盖该根的首个合并项下标，找不到时返回无值。 -/
def fm30DelayOwnerAt (policy : InitIncludePolicy) (h : History (Bar P)) (i : Nat) :
    Option Nat :=
  (klineNormalize policy h).findIdx? fun a =>
    decide (a.source.first ≤ i ∧ i ≤ a.source.last)

/-- 按合并输出下标读值域端点，尚无该项时返回无值。 -/
def fm30DelayRangeAt (policy : InitIncludePolicy) (h : History (Bar P)) (j : Nat) :
    Option (P × P) :=
  ((klineNormalize policy h)[j]?).map fun a => (a.range.lo, a.range.hi)

/-- 按合并输出下标读闭来源跨度，尚无该项时返回无值。 -/
def fm30DelaySpanAt (policy : InitIncludePolicy) (h : History (Bar P)) (j : Nat) :
    Option (Nat × Nat) :=
  ((klineNormalize policy h)[j]?).map fun a => (a.source.first, a.source.last)

/-- 读所给历史的整列合并项根数，观察下标不参与计数。 -/
def fm30DelayOutputCount (policy : InitIncludePolicy) (h : History (Bar P)) (_i : Nat) : Nat :=
  (klineNormalize policy h).length

end

private theorem source_last_lt_of_chain_append {pref : List (MergedBar P)} {a : MergedBar P}
    (hchain : (pref ++ [a]).IsChain (fun u v => u.source.last + 1 = v.source.first)) :
    ∀ m ∈ pref, m.source.last < a.source.first := by
  induction pref with
  | nil =>
    intro m hm
    cases hm
  | cons u rest ih =>
    intro m hm
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hm
      subst hm
      have hrel : m.source.last + 1 = a.source.first := by simpa using hchain
      omega
    | cons v vs =>
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at hchain
      rcases hchain with ⟨huv, hrest⟩
      rcases List.mem_cons.mp hm with rfl | hmem
      · have hv : v.source.last < a.source.first := ih hrest v List.mem_cons_self
        have hvo : v.source.first ≤ v.source.last := v.source.ordered
        omega
      · exact ih hrest m hmem

private theorem findIdx?_append_cons_of_all_false {α : Type*} {p : α → Bool}
    (pref tail : List α) (a : α) (hpref : ∀ m ∈ pref, p m = false) (ha : p a = true) :
    (pref ++ a :: tail).findIdx? p = some pref.length := by
  induction pref with
  | nil =>
    simp [List.findIdx?, List.findIdx?.go, ha]
  | cons x xs ih =>
    have hx : p x = false := hpref x List.mem_cons_self
    have hxs : ∀ m ∈ xs, p m = false := fun m hm => hpref m (List.mem_cons_of_mem x hm)
    simp only [List.cons_append, List.findIdx?_cons, hx, Bool.false_eq_true, ↓reduceIte,
      ih hxs, Option.map_some, List.length_cons]

private theorem exists_lt_of_nontrivial [Nontrivial P] : ∃ a b : P, a < b := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne P
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, y, h⟩
  · exact ⟨y, x, h⟩

private theorem klineNormalize_replicate_succ (policy : InitIncludePolicy) (b : Bar P) (n : Nat) :
    ∃ m : MergedBar P, klineNormalize policy (List.replicate (n + 1) b) = [m] ∧
      m.range = b ∧ m.source.first = 0 ∧ m.source.last = n := by
  induction n with
  | zero =>
    exact ⟨MergedBar.singleton b 0, klineNormalize_singleton policy b, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨m, hm, hrange, hfirst, hlast⟩ := ih
    have hrep : List.replicate (n + 1 + 1) b = List.replicate (n + 1) b ++ [b] := by
      rw [List.replicate_add]
      rfl
    have hinc : hasInclusion m.range b := by
      rw [hrange]
      exact Or.inl ⟨le_refl b.lo, le_refl b.hi⟩
    have hlast? : (klineNormalize policy (List.replicate (n + 1) b)).getLast? = some m := by
      simp [hm]
    have hsnoc :=
      klineNormalize_snoc_of_inclusion policy (List.replicate (n + 1) b) b m hlast? hinc
    rw [hm] at hsnoc
    refine ⟨mergePair policy.initial m (MergedBar.singleton b (n + 1)), ?_, ?_, ?_, ?_⟩
    · rw [hrep]
      simpa [lastDir] using hsnoc
    · cases policy.initial <;> cases b <;>
        simp [mergePair, MergedBar.singleton, hrange]
    · cases policy.initial <;>
        simp [mergePair, MergedBar.singleton, Chan.Defs.Alt.Span.join, hfirst]
    · cases policy.initial <;>
        simp [mergePair, MergedBar.singleton, Chan.Defs.Alt.Span.join, hlast]

public section

/-- 任一初始方向下，原始 K 线一到达，其所属合并项的下标即固定。 -/
theorem fm30DelayOwnerAt_causal_zero (policy : InitIncludePolicy) :
    DelayedCausal (fm30DelayOwnerAt (P := P) policy) 0 := by
  intro h i hi
  have hi' : i < h.length := by omega
  have htake_add : i + 0 + 1 = i + 1 := by omega
  rw [htake_add]
  set xs := h.take (i + 1)
  set ys := h.drop (i + 1)
  have hxy : xs ++ ys = h := List.take_append_drop (i + 1) h
  have hxs_len : xs.length = i + 1 := by
    simp only [xs, List.length_take]
    omega
  have hxs_ne : xs ≠ [] := by
    intro hnil
    simp [hnil] at hxs_len
  set L1 := klineNormalize policy xs
  have hL1_ne : L1 ≠ [] := fun hnil =>
    hxs_ne ((klineNormalize_eq_nil_iff policy xs).mp hnil)
  obtain ⟨a, ha⟩ : ∃ a, L1.getLast? = some a := Option.ne_none_iff_exists'.mp (by
    simpa [List.getLast?_eq_none_iff] using hL1_ne)
  have hL1_eq : L1 = L1.dropLast ++ [a] := by
    have hlast : L1.getLast hL1_ne = a := by
      rw [List.getLast?_eq_some_getLast hL1_ne] at ha
      exact Option.some.inj ha
    rw [← hlast]
    exact (List.dropLast_append_getLast hL1_ne).symm
  have ha_last : a.source.last = i := by
    have := klineNormalize_getLast_source policy xs a ha
    omega
  have hchain : (L1.dropLast ++ [a]).IsChain (fun u v => u.source.last + 1 = v.source.first) := by
    rw [← hL1_eq]
    exact klineNormalize_source_chain policy xs
  set p : MergedBar P → Bool := fun m => decide (m.source.first ≤ i ∧ i ≤ m.source.last)
  have hpref_false : ∀ m ∈ L1.dropLast, p m = false := by
    intro m hm
    have hlt : m.source.last < a.source.first := source_last_lt_of_chain_append hchain m hm
    have ha_ord : a.source.first ≤ a.source.last := a.source.ordered
    simp only [p, decide_eq_false_iff_not]
    omega
  have hpa : p a = true := by
    have ha_ord : a.source.first ≤ a.source.last := a.source.ordered
    simp only [p, decide_eq_true_eq]
    omega
  have hfind1 : L1.findIdx? p = some L1.dropLast.length := by
    conv_lhs => rw [hL1_eq]
    exact findIdx?_append_cons_of_all_false L1.dropLast [] a hpref_false hpa
  have hpref_L2 : L1.dropLast <+: klineNormalize policy (xs ++ ys) :=
    klineNormalize_dropLast_prefix policy xs ys
  rcases hpref_L2 with ⟨tail, hL2_eq⟩
  obtain ⟨a', ha'_at, ha'_first, ha'_last⟩ :=
    klineNormalize_append_last_source_first policy xs ys a ha
  have hdl_len : L1.dropLast.length = L1.length - 1 := List.length_dropLast
  have htail_head : tail[0]? = some a' := by
    rw [← hL2_eq, ← hdl_len, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at ha'_at
    exact ha'_at
  cases tail with
  | nil => simp at htail_head
  | cons b bs =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at htail_head
    rcases htail_head with rfl
    have hpa' : p b = true := by
      have ha_ord : a.source.first ≤ a.source.last := a.source.ordered
      simp only [p, decide_eq_true_eq]
      omega
    have hfind2 : (klineNormalize policy (xs ++ ys)).findIdx? p = some L1.dropLast.length := by
      rw [← hL2_eq]
      exact findIdx?_append_cons_of_all_false L1.dropLast bs b hpref_false hpa'
    show L1.findIdx? p = (klineNormalize policy h).findIdx? p
    rw [← hxy, hfind1, hfind2]

/-- 价格至少有两个不同值时，任一初始方向的输出值域都没有统一的有限确认延迟。 -/
theorem fm30DelayRangeAt_unbounded [Nontrivial P] (policy : InitIncludePolicy) (k : Nat) :
    ¬ DelayedCausal (fm30DelayRangeAt (P := P) policy) k := by
  intro hdc
  obtain ⟨a, b, hab⟩ := exists_lt_of_nontrivial (P := P)
  let barAB : Bar P := ⟨a, b, le_of_lt hab⟩
  let barEnd : Bar P := match policy.initial with
    | .up => ⟨b, b, le_refl b⟩
    | .down => ⟨a, a, le_refl a⟩
  let pref : History (Bar P) := List.replicate (k + 1) barAB
  let h : History (Bar P) := pref ++ [barEnd]
  have hlt : 0 + k < h.length := by
    simp only [h, pref, List.length_append, List.length_replicate, List.length_singleton]
    omega
  have htake : h.take (0 + k + 1) = pref := by simp [h, pref]
  have heq := hdc h 0 hlt
  rw [htake] at heq
  obtain ⟨m, hm, hrange, _, _⟩ := klineNormalize_replicate_succ policy barAB k
  have hm_pref : klineNormalize policy pref = [m] := hm
  have hinc : hasInclusion m.range barEnd := by
    rw [hrange]
    cases hdir : policy.initial with
    | up =>
      left
      simp only [barAB, barEnd, hdir, Bar.contains]
      exact ⟨le_of_lt hab, le_refl b⟩
    | down =>
      left
      simp only [barAB, barEnd, hdir, Bar.contains]
      exact ⟨le_refl a, le_of_lt hab⟩
  have hlast? : (klineNormalize policy pref).getLast? = some m := by simp [hm_pref]
  have hsnoc := klineNormalize_snoc_of_inclusion policy pref barEnd m hlast? hinc
  rw [hm_pref] at hsnoc
  have hnorm_h : klineNormalize policy h =
      [mergePair policy.initial m (MergedBar.singleton barEnd (k + 1))] := by
    simpa [h, pref, lastDir] using hsnoc
  simp only [fm30DelayRangeAt, hm_pref, hnorm_h, List.getElem?_cons_zero, Option.map_some,
    Option.some.injEq, Prod.mk.injEq] at heq
  cases hdir : policy.initial with
  | up =>
    simp only [hdir, barEnd, mergePair, hrange, barAB, MergedBar.singleton,
      max_eq_right (le_of_lt hab), max_self] at heq
    exact ne_of_lt hab heq.1
  | down =>
    simp only [hdir, barEnd, mergePair, hrange, barAB, MergedBar.singleton,
      min_self, min_eq_right (le_of_lt hab)] at heq
    exact ne_of_gt hab heq.2

/-- 价格类型非空时，任一初始方向的闭来源跨度都没有统一的有限确认延迟。 -/
theorem fm30DelaySpanAt_unbounded [Nonempty P] (policy : InitIncludePolicy) (k : Nat) :
    ¬ DelayedCausal (fm30DelaySpanAt (P := P) policy) k := by
  intro hdc
  obtain ⟨a⟩ := ‹Nonempty P›
  let barA : Bar P := ⟨a, a, le_refl a⟩
  let h : History (Bar P) := List.replicate (k + 2) barA
  have hlt : 0 + k < h.length := by
    simp only [h, List.length_replicate]
    omega
  have htake : h.take (0 + k + 1) = List.replicate (k + 1) barA := by
    simp [h, List.take_replicate]
  have heq := hdc h 0 hlt
  rw [htake] at heq
  obtain ⟨m1, hm1, _, hfirst1, hlast1⟩ := klineNormalize_replicate_succ policy barA k
  obtain ⟨m2, hm2, _, hfirst2, hlast2⟩ := klineNormalize_replicate_succ policy barA (k + 1)
  have hm2_h : klineNormalize policy h = [m2] := hm2
  simp only [fm30DelaySpanAt, hm1, hm2_h, List.getElem?_cons_zero, Option.map_some,
    Option.some.injEq, Prod.mk.injEq, hfirst1, hlast1, hfirst2, hlast2] at heq
  omega

/-- 价格至少有两个不同值时，任一初始方向的整列输出根数都没有统一的有限确认延迟。 -/
theorem fm30DelayOutputCount_unbounded [Nontrivial P]
    (policy : InitIncludePolicy) (k : Nat) :
    ¬ DelayedCausal (fm30DelayOutputCount (P := P) policy) k := by
  intro hdc
  obtain ⟨a, b, hab⟩ := exists_lt_of_nontrivial (P := P)
  let barA : Bar P := ⟨a, a, le_refl a⟩
  let barB : Bar P := ⟨b, b, le_refl b⟩
  let pref : History (Bar P) := List.replicate (k + 1) barA
  let h : History (Bar P) := pref ++ [barB]
  have hlt : 0 + k < h.length := by
    simp only [h, pref, List.length_append, List.length_replicate, List.length_singleton]
    omega
  have htake : h.take (0 + k + 1) = pref := by simp [h, pref]
  have heq := hdc h 0 hlt
  rw [htake] at heq
  obtain ⟨m, hm, hrange, _, _⟩ := klineNormalize_replicate_succ policy barA k
  have hm_pref : klineNormalize policy pref = [m] := hm
  have hnot : ¬ hasInclusion m.range barB := by
    rw [hrange]
    rintro (⟨_, hba⟩ | ⟨hba, _⟩)
    · exact not_le_of_gt hab hba
    · exact not_le_of_gt hab hba
  have hlast? : (klineNormalize policy pref).getLast? = some m := by simp [hm_pref]
  have hsnoc := klineNormalize_snoc_of_not_inclusion policy pref barB m hlast? hnot
  rw [hm_pref] at hsnoc
  have hnorm_h : klineNormalize policy h = [m, MergedBar.singleton barB (k + 1)] := by
    simpa [h, pref] using hsnoc
  simp [fm30DelayOutputCount, hm_pref, hnorm_h] at heq

end

end Chan.Proofs.KlineBasics
