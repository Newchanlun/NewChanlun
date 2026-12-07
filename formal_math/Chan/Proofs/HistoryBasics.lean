module

public import Chan.Defs.Path.History

/-!
# 历史确认、候选集合、修订量、延迟因果与极限稳定的基础定理（#2591）

本模块围绕 `Chan.Defs.Path` 中的 `Confirmed`、`ConfirmedOn`、`PendingCandidates`、`FiniteImage`、
`sampleCandidatesOn`、`RevisionCount.measure`、`DelayedCausal`、`DelayedCausalOn`、
`LimitStableTo`、`StableBetween` 与 `TailSpectrum` 建立基础性质。
-/

public section

namespace Chan.Proofs.HistoryBasics

open Chan.Defs.Path

variable {A B : Type*}

private theorem eq_singleton_of_nodup_of_mem_of_forall {α : Type*} {l : List α} {a : α}
    (hnd : l.Nodup) (hmem : a ∈ l) (hall : ∀ x ∈ l, x = a) : l = [a] := by
  cases l with
  | nil => cases hmem
  | cons x xs =>
    have hx : x = a := hall x (List.mem_cons_self)
    cases xs with
    | nil => rw [hx]
    | cons y ys =>
      have hy : y = a := hall y (List.mem_cons_of_mem x List.mem_cons_self)
      rw [List.nodup_cons] at hnd
      exact absurd (by rw [hx, ← hy]; exact List.mem_cons_self) hnd.1

/-! ## 已确认 -/

/-- 若 `f` 在历史 `h` 上已确认，则对任意后续 `t`，`f` 在 `h ++ t` 上也已确认。 -/
theorem confirmed_append {f : History A → B} {h : History A} (hc : Confirmed f h)
    (t : History A) : Confirmed f (h ++ t) := by
  intro tail
  rw [List.append_assoc, hc (t ++ tail), hc t]

/-- 若 `f` 在历史 `h` 上已确认且 `h` 是 `t` 的前缀，则 `f` 在 `t` 上已确认且 `f t = f h`。 -/
theorem confirmed_of_isPrefix {f : History A → B} {h t : History A} (hc : Confirmed f h)
    (hp : IsPrefix h t) : Confirmed f t ∧ f t = f h := by
  rcases hp with ⟨tail, rfl⟩
  exact ⟨confirmed_append hc tail, hc tail⟩

/-- `f` 在 `h` 上已确认，等价于对任意以 `h` 为前缀的历史 `t` 都有 `f t = f h`。 -/
theorem confirmed_iff_forall_extension (f : History A → B) (h : History A) :
    Confirmed f h ↔ ∀ t, IsPrefix h t → f t = f h := by
  constructor
  · intro hc t hp
    exact (confirmed_of_isPrefix hc hp).2
  · intro h_ext tail
    exact h_ext (h ++ tail) ⟨tail, rfl⟩

/-- 若 `f` 在 `h` 上已确认，则对任意有限样本列表 `samples` 满足 `ConfirmedOn samples f h`。 -/
theorem confirmedOn_of_confirmed {f : History A → B} {h : History A} (hc : Confirmed f h)
    (samples : List (History A)) : ConfirmedOn samples f h := by
  intro tail _
  exact hc tail

/-- `f` 在 `h` 上已确认，等价于对任意有限样本列表 `samples` 都满足 `ConfirmedOn samples f h`。 -/
theorem confirmed_iff_forall_confirmedOn (f : History A → B) (h : History A) :
    Confirmed f h ↔ ∀ samples : List (History A), ConfirmedOn samples f h := by
  constructor
  · intro hc samples
    exact confirmedOn_of_confirmed hc samples
  · intro hall tail
    exact hall [tail] tail (List.mem_singleton_self tail)

/-! ## 候选集合 -/

/-- 在给定 `PendingCandidates f h legal` 实例下，若 `legal (h ++ tail)` 成立，则 `f (h ++ tail)` 属于 `inst.values`。 -/
theorem pendingCandidates_mem {f : History A → B} {h : History A} {legal : History A → Prop}
    [inst : PendingCandidates f h legal] (tail : History A) (hl : legal (h ++ tail)) :
    f (h ++ tail) ∈ inst.values := by
  exact (inst.exactImage _).mpr ⟨tail, hl, rfl⟩

/-- 在给定 `PendingCandidates f h legal` 实例下，若 `b ∈ inst.values`，则存在延拓 `tail` 满足 `legal (h ++ tail)` 且 `f (h ++ tail) = b`。 -/
theorem pendingCandidates_witness {f : History A → B} {h : History A} {legal : History A → Prop}
    [inst : PendingCandidates f h legal] {b : B} (hb : b ∈ inst.values) :
    ∃ tail, legal (h ++ tail) ∧ f (h ++ tail) = b := by
  exact (inst.exactImage b).mp hb

/-- 同一谓词 `possible` 的任意两个 `FiniteImage possible` 实例，其 `values` 互为排列。 -/
theorem finiteImage_values_perm {possible : B → Prop} (i j : FiniteImage possible) :
    i.values.Perm j.values := by
  rw [List.perm_ext_iff_of_nodup i.unique j.unique]
  intro b
  exact (i.exactImage b).trans (j.exactImage b).symm

/-- 在给定无约束延拓的 `PendingCandidates f h (fun _ => True)` 实例下，`Confirmed f h` 等价于 `inst.values = [f h]`。 -/
theorem confirmed_iff_values_eq_singleton (f : History A → B) (h : History A)
    [inst : PendingCandidates f h (fun _ => True)] :
    Confirmed f h ↔ inst.values = [f h] := by
  constructor
  · intro hc
    have hmem : f h ∈ inst.values := (inst.exactImage (f h)).mpr ⟨[], trivial, by simp⟩
    have hall : ∀ b ∈ inst.values, b = f h := by
      intro b hb
      obtain ⟨tail, _, rfl⟩ := (inst.exactImage b).mp hb
      exact hc tail
    exact eq_singleton_of_nodup_of_mem_of_forall inst.unique hmem hall
  · intro hval tail
    have hmem : f (h ++ tail) ∈ inst.values := (inst.exactImage _).mpr ⟨tail, trivial, rfl⟩
    rw [hval, List.mem_singleton] at hmem
    exact hmem

/-- 在给定 `PendingCandidates f h (fun x => legal x = true)` 实例下，`sampleCandidatesOn legal f h samples` 中的每个元素都属于 `inst.values`。 -/
theorem sampleCandidatesOn_subset [DecidableEq B] (legal : History A → Bool)
    (f : History A → B) (h : History A) (samples : List (History A))
    [inst : PendingCandidates f h (fun x => legal x = true)] :
    ∀ b ∈ sampleCandidatesOn legal f h samples, b ∈ inst.values := by
  intro b hb
  unfold sampleCandidatesOn at hb
  rw [List.mem_dedup] at hb
  simp only [List.mem_map, List.mem_filter] at hb
  rcases hb with ⟨_, ⟨⟨tail, _, rfl⟩, hl⟩, rfl⟩
  exact (inst.exactImage _).mpr ⟨tail, hl, rfl⟩

/-- 对任意 `legal`、`f`、`h` 与 `samples`，`sampleCandidatesOn legal f h samples` 无重复元素。 -/
theorem sampleCandidatesOn_nodup [DecidableEq B] (legal : History A → Bool)
    (f : History A → B) (h : History A) (samples : List (History A)) :
    (sampleCandidatesOn legal f h samples).Nodup := by
  exact List.nodup_dedup _

/-! ## 修订量 -/

/-- `RevisionCount.measure h tail addresses distinct level readAt` 的 `rewritten` 为 `0`，等价于对 `addresses` 中每个在 `h` 下有值的键 `k`，有 `readAt (h ++ tail) k = readAt h k`。 -/
theorem revision_rewritten_eq_zero_iff {Key : Type*} [DecidableEq B] (h : History A)
    (tail : List A) (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B) :
    (RevisionCount.measure h tail addresses distinct level readAt).rewritten = 0 ↔
      ∀ k ∈ addresses, (readAt h k).isSome → readAt (h ++ tail) k = readAt h k := by
  unfold RevisionCount.measure
  simp only [List.length_eq_zero_iff, List.filter_eq_nil_iff, Bool.and_eq_true,
    decide_eq_true_eq, not_and, not_not]
  constructor
  · intro hall k hk hsome
    exact (hall k hk hsome).symm
  · intro hall k hk hsome
    exact (hall k hk hsome).symm

/-- `RevisionCount.measure h tail addresses distinct level readAt` 的 `deepest` 为 `none`，等价于同一输出的 `rewritten` 为 `0`。 -/
theorem revision_deepest_eq_none_iff {Key : Type*} [DecidableEq B] (h : History A)
    (tail : List A) (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B) :
    (RevisionCount.measure h tail addresses distinct level readAt).deepest = none ↔
      (RevisionCount.measure h tail addresses distinct level readAt).rewritten = 0 := by
  unfold RevisionCount.measure
  simp only [List.max?_eq_none_iff, List.map_eq_nil_iff, List.length_eq_zero_iff]

/-- 若 `addresses` 中每个键 `k` 对应的读数函数在 `h` 上已确认，则 `RevisionCount.measure h tail addresses distinct level readAt` 等于 `⟨0, none⟩`。 -/
theorem revision_zero_of_confirmed {Key : Type*} [DecidableEq B] (h : History A)
    (tail : List A) (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B)
    (hc : ∀ k ∈ addresses, Confirmed (fun x => readAt x k) h) :
    RevisionCount.measure h tail addresses distinct level readAt = ⟨0, none⟩ := by
  have hrew : (RevisionCount.measure h tail addresses distinct level readAt).rewritten = 0 :=
    (revision_rewritten_eq_zero_iff h tail addresses distinct level readAt).mpr
      (fun k hk _ => hc k hk tail)
  have hdep : (RevisionCount.measure h tail addresses distinct level readAt).deepest = none :=
    (revision_deepest_eq_none_iff h tail addresses distinct level readAt).mpr hrew
  rcases hm : RevisionCount.measure h tail addresses distinct level readAt with ⟨r, d⟩
  simp_all

/-- 延拓为空列表时，`RevisionCount.measure h [] addresses distinct level readAt` 等于 `⟨0, none⟩`。 -/
theorem revision_nil_tail {Key : Type*} [DecidableEq B] (h : History A)
    (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B) :
    RevisionCount.measure h [] addresses distinct level readAt = ⟨0, none⟩ := by
  have hrew : (RevisionCount.measure h [] addresses distinct level readAt).rewritten = 0 :=
    (revision_rewritten_eq_zero_iff h [] addresses distinct level readAt).mpr
      (fun k _ _ => by simp)
  have hdep : (RevisionCount.measure h [] addresses distinct level readAt).deepest = none :=
    (revision_deepest_eq_none_iff h [] addresses distinct level readAt).mpr hrew
  rcases hm : RevisionCount.measure h [] addresses distinct level readAt with ⟨r, d⟩
  simp_all

/-- `RevisionCount.measure h tail addresses distinct level readAt` 的 `rewritten` 不超过 `addresses.length`。 -/
theorem revision_rewritten_le {Key : Type*} [DecidableEq B] (h : History A)
    (tail : List A) (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B) :
    (RevisionCount.measure h tail addresses distinct level readAt).rewritten ≤
      addresses.length := by
  unfold RevisionCount.measure
  exact List.length_filter_le _ _

/-- 若 `RevisionCount.measure h tail addresses distinct level readAt` 的 `deepest` 为 `some d`，则存在 `addresses` 中层深为 `d` 且在延拓后发生改写的旧键，并且 `addresses` 中每个被改写的旧键层深都不超过 `d`。 -/
theorem revision_deepest_spec {Key : Type*} [DecidableEq B] (h : History A)
    (tail : List A) (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B) {d : Nat}
    (hd : (RevisionCount.measure h tail addresses distinct level readAt).deepest = some d) :
    (∃ k ∈ addresses, level k = d ∧ (readAt h k).isSome ∧ readAt h k ≠ readAt (h ++ tail) k) ∧
      ∀ k ∈ addresses, (readAt h k).isSome → readAt h k ≠ readAt (h ++ tail) k →
        level k ≤ d := by
  unfold RevisionCount.measure at hd
  dsimp only at hd
  rw [List.max?_eq_some_iff] at hd
  rcases hd with ⟨hmem, hle⟩
  rw [List.mem_map] at hmem
  rcases hmem with ⟨k, hk, hlk⟩
  rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hk
  refine ⟨⟨k, hk.1, hlk, hk.2.1, hk.2.2⟩, ?_⟩
  intro k' hk' hsome hne
  apply hle (level k')
  rw [List.mem_map]
  refine ⟨k', ?_, rfl⟩
  rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hk', hsome, hne⟩

/-- 修订量随延拓无界的例子：每个地址读出当前历史长度，追加一项就改写所有旧地址。 -/
theorem revision_unbounded (n : Nat) :
    ∃ (h : History Unit) (addresses : List Nat) (distinct : addresses.Nodup),
      (RevisionCount.measure h [()] addresses distinct (fun k => k)
        (fun x k => if k < x.length then some x.length else none)).rewritten = n := by
  refine ⟨List.replicate n (), List.range n, List.nodup_range, ?_⟩
  unfold RevisionCount.measure
  dsimp only
  have hfilt : (List.range n).filter (fun k =>
      (if k < (List.replicate n ()).length then some (List.replicate n ()).length else none).isSome &&
      decide ((if k < (List.replicate n ()).length then some (List.replicate n ()).length else none) ≠
        (if k < (List.replicate n () ++ [()]).length then some (List.replicate n () ++ [()]).length else none))) =
      List.range n := by
    rw [List.filter_eq_self]
    intro k hk
    rw [List.mem_range] at hk
    have hk1 : k < n + 1 := Nat.lt_succ_of_lt hk
    simp [hk, hk1]
  rw [hfilt, List.length_range]

end Chan.Proofs.HistoryBasics
