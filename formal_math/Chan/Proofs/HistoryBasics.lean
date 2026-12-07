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

/-- 对任意 `n`，可取长度为 `n` 的历史和地址表 `List.range n`。每个旧地址原读数为 `n`，追加一个 `()` 后变为 `n + 1`，恰好改写 `n` 个地址。 -/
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

/-! ## 延迟因果 -/

/-- 若 `f` 满足延迟为 `k` 的 `DelayedCausal`，则 `f` 也满足延迟为 `k + 1` 的 `DelayedCausal`。 -/
theorem delayedCausal_succ {f : History A → Nat → B} {k : Nat} (hk : DelayedCausal f k) :
    DelayedCausal f (k + 1) := by
  intro h i hi
  have h1 : i + k < (h.take (i + (k + 1) + 1)).length := by
    rw [List.length_take]
    omega
  have htake : (h.take (i + (k + 1) + 1)).take (i + k + 1) = h.take (i + k + 1) := by
    rw [List.take_take]
    congr 1
    omega
  have hleft := hk (h.take (i + (k + 1) + 1)) i h1
  rw [htake] at hleft
  exact hleft.symm.trans (hk h i (by omega))

/-- 若 `f` 满足延迟为 `k` 的 `DelayedCausal` 且 `k ≤ k'`，则 `f` 也满足延迟为 `k'` 的 `DelayedCausal`。 -/
theorem delayedCausal_of_le {f : History A → Nat → B} {k k' : Nat} (hk : DelayedCausal f k)
    (hle : k ≤ k') : DelayedCausal f k' := by
  induction hle with
  | refl => exact hk
  | step _ ih => exact delayedCausal_succ ih

/-- `DelayedCausal f k` 等价于：对任意历史 `h` 与满足 `i + k < h.length` 的下标 `i`，函数 `fun x => f x i` 在 `h` 上已确认。 -/
theorem delayedCausal_iff_confirmed (f : History A → Nat → B) (k : Nat) :
    DelayedCausal f k ↔
      ∀ (h : History A) (i : Nat), i + k < h.length → Confirmed (fun x => f x i) h := by
  constructor
  · intro hdk h i hi tail
    have hlt : i + k < (h ++ tail).length := by
      rw [List.length_append]
      omega
    have htake : (h ++ tail).take (i + k + 1) = h.take (i + k + 1) :=
      List.take_append_of_le_length (by omega)
    have h1 := hdk (h ++ tail) i hlt
    rw [htake] at h1
    exact h1.symm.trans (hdk h i hi)
  · intro hc h i hi
    have hlen : i + k < (h.take (i + k + 1)).length := by
      rw [List.length_take]
      omega
    have h1 := hc (h.take (i + k + 1)) i hlen (h.drop (i + k + 1))
    rw [List.take_append_drop] at h1
    exact h1.symm

/-- 若 `DelayedCausal f k` 成立，则对任意有限样本列表 `samples` 满足 `DelayedCausalOn samples f k`。 -/
theorem delayedCausalOn_of_delayedCausal {f : History A → Nat → B} {k : Nat}
    (hk : DelayedCausal f k) (samples : List (History A)) :
    DelayedCausalOn samples f k := by
  intro h _ i hi
  rw [List.mem_range] at hi
  exact hk h i (by omega)

/-- 非因果分析函数的反例：读数取整条历史的长度，对任何延迟都不满足延迟因果。 -/
theorem not_delayedCausal_length (k : Nat) :
    ¬ DelayedCausal (fun (h : History Unit) (_ : Nat) => h.length) k := by
  intro hk
  have h1 := hk (List.replicate (k + 2) ()) 0 (by simp)
  simp at h1

/-! ## 极限稳定 -/

/-- 若 `f` 沿 `stream` 同时极限稳定于 `v` 与 `w`，则 `v = w`。 -/
theorem limitStableTo_unique {f : History A → B} {stream : Nat → A} {v w : B}
    (hv : LimitStableTo f stream v) (hw : LimitStableTo f stream w) : v = w := by
  rcases hv with ⟨n₁, hn₁⟩
  rcases hw with ⟨n₂, hn₂⟩
  exact (hn₁ (max n₁ n₂) (Nat.le_max_left n₁ n₂)).symm.trans
    (hn₂ (max n₁ n₂) (Nat.le_max_right n₁ n₂))

/-- 若 `f` 在 `stream` 的前 `n` 项构成的前缀上已确认，则 `f` 沿 `stream` 极限稳定于该前缀上的值。 -/
theorem limitStableTo_of_confirmed_prefix {f : History A → B} {stream : Nat → A} {n : Nat}
    (hc : Confirmed f (List.ofFn (fun i : Fin n => stream i.val))) :
    LimitStableTo f stream (f (List.ofFn (fun i : Fin n => stream i.val))) := by
  refine ⟨n, fun m hnm => ?_⟩
  have hsplit : List.ofFn (fun i : Fin m => stream i.val) =
      List.ofFn (fun i : Fin n => stream i.val) ++
        List.ofFn (fun i : Fin (m - n) => stream (n + i.val)) := by
    apply List.ext_getElem
    · simp; omega
    · intro j hj1 hj2
      rw [List.getElem_ofFn, List.getElem_append]
      split
      · rw [List.getElem_ofFn]
      · rename_i hge
        have hlen : (List.ofFn (fun i : Fin n => stream i.val)).length = n := List.length_ofFn
        rw [List.getElem_ofFn]
        dsimp only
        rw [hlen] at hge ⊢
        congr 1
        omega
  rw [hsplit]
  exact hc _

/-- `LimitStableTo f stream v` 等价于存在 `n` 使第 `n` 个前缀取值为 `v` 且对任意 `m` 满足 `StableBetween f stream n m`。 -/
theorem limitStableTo_iff_stableBetween (f : History A → B) (stream : Nat → A) (v : B) :
    LimitStableTo f stream v ↔
      ∃ n, f (List.ofFn (fun i : Fin n => stream i.val)) = v ∧
        ∀ m, StableBetween f stream n m := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, hn n (Nat.le_refl n), fun m i _ hni => ?_⟩
    rw [hn i hni, hn n (Nat.le_refl n)]
  · rintro ⟨n, hnv, hstab⟩
    refine ⟨n, fun m hnm => ?_⟩
    rw [← hnv]
    exact hstab (m + 1) m (List.mem_range.mpr (Nat.lt_succ_self m)) hnm

/-- 在给定 `TailSpectrum` 实例下，`LimitStableTo f stream v` 等价于 `s.recurrent.values = [v]`。 -/
theorem limitStableTo_iff_spectrum_singleton (f : History A → B) (stream : Nat → A) (v : B)
    [s : TailSpectrum (fun n => f (List.ofFn (fun i : Fin n => stream i.val)))] :
    LimitStableTo f stream v ↔ s.recurrent.values = [v] := by
  constructor
  · rintro ⟨n, hn⟩
    have hmem : v ∈ s.recurrent.values := by
      rw [s.recurrent.exactImage]
      intro k
      exact ⟨max n k, Nat.le_max_right n k, hn (max n k) (Nat.le_max_left n k)⟩
    have hall : ∀ b ∈ s.recurrent.values, b = v := by
      intro b hb
      obtain ⟨m, hm, heq⟩ := (s.recurrent.exactImage b).mp hb n
      exact heq.symm.trans (hn m hm)
    exact eq_singleton_of_nodup_of_mem_of_forall s.recurrent.unique hmem hall
  · intro hval
    obtain ⟨n, hconf⟩ := s.confined
    refine ⟨n, fun m hm => ?_⟩
    have hmem := hconf m hm
    rw [hval, List.mem_singleton] at hmem
    exact hmem

end Chan.Proofs.HistoryBasics
