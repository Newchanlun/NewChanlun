module

public import Chan.Proofs.KlineBasics
public import Chan.Proofs.HistoryBasics

namespace Chan.Proofs.KlineBasics

open Chan.Defs.Order Chan.Defs.Base Chan.Defs.Path

variable {P : Type*} [LinearOrder P]

@[expose] public section

/-- 去掉当前合并输出的末项，再按原始下标 `i` 查找来源末端恰为 `i` 的合并项。找到则返回低、高价，否则返回无值。 -/
def fm30SettledRangeAtEnd (policy : InitIncludePolicy) (h : History (Bar P)) (i : Nat) :
    Option (P × P) :=
  (((klineNormalize policy h).dropLast).find? fun a => a.source.last == i).map
    fun a => (a.range.lo, a.range.hi)

end

private theorem dropLast_snoc_cases (policy : InitIncludePolicy) (xs : History (Bar P)) (b : Bar P) :
    (klineNormalize policy (xs ++ [b])).dropLast = (klineNormalize policy xs).dropLast ∨
      ∃ a, (klineNormalize policy xs).getLast? = some a ∧
        a.source.last + 1 = xs.length ∧
        (klineNormalize policy (xs ++ [b])).dropLast = (klineNormalize policy xs).dropLast ++ [a] := by
  cases xs with
  | nil =>
    left
    rfl
  | cons x rest =>
    set L := klineNormalize policy (x :: rest)
    have hL_ne : L ≠ [] := fun hnil => by
      have := (klineNormalize_eq_nil_iff policy (x :: rest)).mp hnil
      cases this
    obtain ⟨a, ha⟩ : ∃ a, L.getLast? = some a := Option.ne_none_iff_exists'.mp (by
      simpa [List.getLast?_eq_none_iff] using hL_ne)
    have hL_eq : L = L.dropLast ++ [a] := by
      have hlast : L.getLast hL_ne = a := by
        rw [List.getLast?_eq_some_getLast hL_ne] at ha
        exact Option.some.inj ha
      rw [← hlast]
      exact (List.dropLast_append_getLast hL_ne).symm
    by_cases hinc : hasInclusion a.range b
    · left
      have hsnoc := klineNormalize_snoc_of_inclusion policy (x :: rest) b a ha hinc
      rw [hsnoc]
      simp [L]
    · right
      have hsnoc := klineNormalize_snoc_of_not_inclusion policy (x :: rest) b a ha hinc
      have hsrc := klineNormalize_getLast_source policy (x :: rest) a ha
      refine ⟨a, ha, hsrc, ?_⟩
      rw [hsnoc, List.dropLast_concat]
      exact hL_eq

private theorem dropLast_append_tail_ge (policy : InitIncludePolicy) (xs ys : History (Bar P)) :
    ∃ tail : List (MergedBar P),
      (klineNormalize policy (xs ++ ys)).dropLast = (klineNormalize policy xs).dropLast ++ tail ∧
      ∀ m ∈ tail, xs.length ≤ m.source.last + 1 := by
  induction ys generalizing xs with
  | nil =>
    exact ⟨[], by simp, fun m hm => by cases hm⟩
  | cons b bs ih =>
    have happ : xs ++ b :: bs = (xs ++ [b]) ++ bs := by simp [List.append_assoc]
    rw [happ]
    obtain ⟨tail, htail_eq, htail_ge⟩ := ih (xs ++ [b])
    rcases dropLast_snoc_cases policy xs b with hsame | ⟨a, _, ha_last, hpush⟩
    · refine ⟨tail, ?_, ?_⟩
      · rw [htail_eq, hsame]
      · intro m hm
        have hge := htail_ge m hm
        simp only [List.length_append, List.length_singleton] at hge
        omega
    · refine ⟨a :: tail, ?_, ?_⟩
      · rw [htail_eq, hpush, List.append_assoc]
        rfl
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · omega
        · have hge := htail_ge m hm'
          simp only [List.length_append, List.length_singleton] at hge
          omega

private theorem exists_lt_of_nontrivial [Nontrivial P] : ∃ a b : P, a < b := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne P
  rcases lt_or_gt_of_ne hxy with h | h
  · exact ⟨x, y, h⟩
  · exact ⟨y, x, h⟩

private theorem dropLast_mem_source_last_lt (policy : InitIncludePolicy) (xs : History (Bar P)) :
    ∀ m ∈ (klineNormalize policy xs).dropLast, m.source.last + 1 < xs.length := by
  refine List.reverseRecOn xs ?_ ?_
  · intro m hm
    simp [klineNormalize] at hm
  · intro init b ih m hm
    rcases dropLast_snoc_cases policy init b with hsame | ⟨a, _, ha_last, hpush⟩
    · rw [hsame] at hm
      have hlt := ih m hm
      simp only [List.length_append, List.length_singleton]
      omega
    · rw [hpush] at hm
      simp only [List.mem_append, List.mem_singleton] at hm
      simp only [List.length_append, List.length_singleton]
      rcases hm with hm' | rfl
      · have hlt := ih m hm'
        omega
      · omega

public section

/-- 任一初始方向下，若原始下标 `i` 后已有一根，则按 `i` 读取恰在该处结束的已落定合并项值域，截到 `i+1` 的前缀与全历史读数相同，包含两者都无值的情形。 -/
theorem fm30SettledRangeAtEnd_causal_one (policy : InitIncludePolicy) :
    DelayedCausal (fm30SettledRangeAtEnd (P := P) policy) 1 := by
  intro h i hi
  set xs := h.take (i + 1 + 1)
  set ys := h.drop (i + 1 + 1)
  have hxy : xs ++ ys = h := List.take_append_drop (i + 1 + 1) h
  have hxs_len : xs.length = i + 2 := by
    simp only [xs, List.length_take]
    omega
  obtain ⟨tail, htail_eq, htail_ge⟩ := dropLast_append_tail_ge policy xs ys
  have htail_none : tail.find? (fun a => a.source.last == i) = none := by
    rw [List.find?_eq_none]
    intro m hm
    have hge := htail_ge m hm
    simp only [beq_iff_eq]
    omega
  have hfind : ((klineNormalize policy h).dropLast).find? (fun a => a.source.last == i) =
      ((klineNormalize policy xs).dropLast).find? (fun a => a.source.last == i) := by
    rw [← hxy, htail_eq, List.find?_append, htail_none, Option.or_none]
  simp only [fm30SettledRangeAtEnd, hfind]

/-- 价格至少有两个不同值时，任一初始方向下，都存在历史和原始下标 `i`，使截到 `i` 与用全历史读取恰在 `i` 结束的已落定合并项值域时，结果不同。 -/
theorem fm30SettledRangeAtEnd_not_causal_zero [Nontrivial P] (policy : InitIncludePolicy) :
    ¬ DelayedCausal (fm30SettledRangeAtEnd (P := P) policy) 0 := by
  intro hdc
  obtain ⟨a, b, hab⟩ := exists_lt_of_nontrivial (P := P)
  let barA : Bar P := ⟨a, a, le_refl a⟩
  let barB : Bar P := ⟨b, b, le_refl b⟩
  let h : History (Bar P) := [barA, barB]
  have hlt : 0 + 0 < h.length := by simp [h]
  have heq := hdc h 0 hlt
  have htake : h.take (0 + 0 + 1) = [barA] := rfl
  rw [htake] at heq
  have h1 : klineNormalize policy [barA] = [MergedBar.singleton barA 0] :=
    klineNormalize_singleton policy barA
  have hnot : ¬ hasInclusion (MergedBar.singleton barA 0).range barB := by
    rintro (⟨_, hba⟩ | ⟨hba, _⟩)
    · exact not_le_of_gt hab hba
    · exact not_le_of_gt hab hba
  have hlast? : (klineNormalize policy [barA]).getLast? = some (MergedBar.singleton barA 0) := by
    simp [h1]
  have h2 : klineNormalize policy h =
      [MergedBar.singleton barA 0, MergedBar.singleton barB 1] := by
    have hsnoc := klineNormalize_snoc_of_not_inclusion policy [barA] barB
      (MergedBar.singleton barA 0) hlast? hnot
    simpa [h, h1] using hsnoc
  simp [fm30SettledRangeAtEnd, h1, h2, MergedBar.singleton] at heq

/-- 已落定项在任意延拓中保持同一输出下标与全部字段。 -/
theorem fm30Settled_getElem_append (policy : InitIncludePolicy) (xs ys : History (Bar P))
    (j : Nat) (a : MergedBar P)
    (ha : (klineNormalize policy xs).dropLast[j]? = some a) :
    (klineNormalize policy (xs ++ ys)).dropLast[j]? = some a := by
  obtain ⟨tail, htail_eq, _⟩ := dropLast_append_tail_ge policy xs ys
  have hj : j < (klineNormalize policy xs).dropLast.length := by
    by_contra h
    rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at ha
    cases ha
  rw [htail_eq, List.getElem?_append_left hj, ha]

/-- 已落定项在读到来源末端时尚未落定，下一根到来时在同一输出下标落定。 -/
theorem fm30Settled_getElem_end_window (policy : InitIncludePolicy) (h : History (Bar P))
    (j : Nat) (a : MergedBar P)
    (ha : (klineNormalize policy h).dropLast[j]? = some a) :
    a.source.last + 1 < h.length ∧
      (klineNormalize policy (h.take (a.source.last + 1))).dropLast[j]? = none ∧
      (klineNormalize policy (h.take (a.source.last + 2))).dropLast[j]? = some a := by
  have ha_mem : a ∈ (klineNormalize policy h).dropLast := List.mem_of_getElem? ha
  have hlt : a.source.last + 1 < h.length := dropLast_mem_source_last_lt policy h a ha_mem
  refine ⟨hlt, ?_, ?_⟩
  · cases hprev : (klineNormalize policy (h.take (a.source.last + 1))).dropLast[j]? with
    | none => rfl
    | some b =>
      have happ := fm30Settled_getElem_append policy (h.take (a.source.last + 1))
        (h.drop (a.source.last + 1)) j b hprev
      rw [List.take_append_drop, ha] at happ
      cases happ
      have hb_lt := dropLast_mem_source_last_lt policy (h.take (a.source.last + 1)) a
        (List.mem_of_getElem? hprev)
      have hlen : (h.take (a.source.last + 1)).length ≤ a.source.last + 1 := List.length_take_le _ _
      omega
  · set xs := h.take (a.source.last + 2)
    set ys := h.drop (a.source.last + 2)
    have hxy : xs ++ ys = h := List.take_append_drop (a.source.last + 2) h
    have hxs_len : xs.length = a.source.last + 2 := by
      simp only [xs, List.length_take]
      omega
    obtain ⟨tail, htail_eq, htail_ge⟩ := dropLast_append_tail_ge policy xs ys
    rw [← hxy, htail_eq] at ha
    by_cases hj : j < (klineNormalize policy xs).dropLast.length
    · rwa [List.getElem?_append_left hj] at ha
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hj)] at ha
      have ha_tail : a ∈ tail := List.mem_of_getElem? ha
      have hge := htail_ge a ha_tail
      omega

end

end Chan.Proofs.KlineBasics
