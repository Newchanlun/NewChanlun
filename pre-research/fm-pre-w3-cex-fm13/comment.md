## 立项草稿：Lean 陈述清单（未冻结）

主控（Claude Fable 5.2）按本票「做法」第 1 步写的陈述草稿，27 条 `theorem`，证明体都是 `sorry` 占位。文件 `Fm13Stmts.lean`，6989 字节，SHA-256 `bced83915632d4e25dd1d94a6dfde84a182b3214dfdb50ca9e7c71dbbe7ccdec`。

- 已做：在主干 `e9407b8b70974cb5e9b40e0d1be002ce0ba07cb4` 的 `formal_math` 源码上，本机断网用 `lake env lean` 过了类型检查（Lean 4.36.0，只读包缓存），除 `sorry` 警告外没有其他输出。
- 未做：非作者的反例先行与平凡战术探针。过了那一步才冻结；冻结版另发评论并附摘要。
- 命名空间、文件名与辅助定义是草稿，冻结前可以改。入库时证明进 `formal_math/Chan/Proofs/`。

```lean
module

public import Chan.Defs.Path.History

public section

namespace Chan.Proofs.HistoryBasics

open Chan.Defs.Path

variable {A B : Type*}

/-! ## 已确认 -/

theorem confirmed_append {f : History A → B} {h : History A} (hc : Confirmed f h)
    (t : History A) : Confirmed f (h ++ t) := by sorry

theorem confirmed_of_isPrefix {f : History A → B} {h t : History A} (hc : Confirmed f h)
    (hp : IsPrefix h t) : Confirmed f t ∧ f t = f h := by sorry

theorem confirmed_iff_forall_extension (f : History A → B) (h : History A) :
    Confirmed f h ↔ ∀ t, IsPrefix h t → f t = f h := by sorry

theorem confirmedOn_of_confirmed {f : History A → B} {h : History A} (hc : Confirmed f h)
    (samples : List (History A)) : ConfirmedOn samples f h := by sorry

theorem confirmed_iff_forall_confirmedOn (f : History A → B) (h : History A) :
    Confirmed f h ↔ ∀ samples : List (History A), ConfirmedOn samples f h := by sorry

/-! ## 候选集合 -/

theorem pendingCandidates_mem {f : History A → B} {h : History A} {legal : History A → Prop}
    [inst : PendingCandidates f h legal] (tail : History A) (hl : legal (h ++ tail)) :
    f (h ++ tail) ∈ inst.values := by sorry

theorem pendingCandidates_witness {f : History A → B} {h : History A} {legal : History A → Prop}
    [inst : PendingCandidates f h legal] {b : B} (hb : b ∈ inst.values) :
    ∃ tail, legal (h ++ tail) ∧ f (h ++ tail) = b := by sorry

theorem finiteImage_values_perm {possible : B → Prop} (i j : FiniteImage possible) :
    i.values.Perm j.values := by sorry

theorem confirmed_iff_values_eq_singleton (f : History A → B) (h : History A)
    [inst : PendingCandidates f h (fun _ => True)] :
    Confirmed f h ↔ inst.values = [f h] := by sorry

theorem sampleCandidatesOn_subset [DecidableEq B] (legal : History A → Bool)
    (f : History A → B) (h : History A) (samples : List (History A))
    [inst : PendingCandidates f h (fun x => legal x = true)] :
    ∀ b ∈ sampleCandidatesOn legal f h samples, b ∈ inst.values := by sorry

theorem sampleCandidatesOn_nodup [DecidableEq B] (legal : History A → Bool)
    (f : History A → B) (h : History A) (samples : List (History A)) :
    (sampleCandidatesOn legal f h samples).Nodup := by sorry

/-! ## 修订量 -/

theorem revision_rewritten_eq_zero_iff {Key : Type*} [DecidableEq B] (h : History A)
    (tail : List A) (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B) :
    (RevisionCount.measure h tail addresses distinct level readAt).rewritten = 0 ↔
      ∀ k ∈ addresses, (readAt h k).isSome → readAt (h ++ tail) k = readAt h k := by sorry

theorem revision_deepest_eq_none_iff {Key : Type*} [DecidableEq B] (h : History A)
    (tail : List A) (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B) :
    (RevisionCount.measure h tail addresses distinct level readAt).deepest = none ↔
      (RevisionCount.measure h tail addresses distinct level readAt).rewritten = 0 := by sorry

theorem revision_zero_of_confirmed {Key : Type*} [DecidableEq B] (h : History A)
    (tail : List A) (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B)
    (hc : ∀ k ∈ addresses, Confirmed (fun x => readAt x k) h) :
    RevisionCount.measure h tail addresses distinct level readAt = ⟨0, none⟩ := by sorry

theorem revision_nil_tail {Key : Type*} [DecidableEq B] (h : History A)
    (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B) :
    RevisionCount.measure h [] addresses distinct level readAt = ⟨0, none⟩ := by sorry

theorem revision_rewritten_le {Key : Type*} [DecidableEq B] (h : History A)
    (tail : List A) (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B) :
    (RevisionCount.measure h tail addresses distinct level readAt).rewritten ≤
      addresses.length := by sorry

theorem revision_deepest_spec {Key : Type*} [DecidableEq B] (h : History A)
    (tail : List A) (addresses : List Key) (distinct : addresses.Nodup) (level : Key → Nat)
    (readAt : History A → Key → Option B) {d : Nat}
    (hd : (RevisionCount.measure h tail addresses distinct level readAt).deepest = some d) :
    (∃ k ∈ addresses, level k = d ∧ (readAt h k).isSome ∧ readAt h k ≠ readAt (h ++ tail) k) ∧
      ∀ k ∈ addresses, (readAt h k).isSome → readAt h k ≠ readAt (h ++ tail) k →
        level k ≤ d := by sorry

/-- 修订量随延拓无界的例子：每个地址读出当前历史长度，追加一项就改写所有旧地址。 -/
theorem revision_unbounded (n : Nat) :
    ∃ (h : History Unit) (addresses : List Nat) (distinct : addresses.Nodup),
      (RevisionCount.measure h [()] addresses distinct (fun k => k)
        (fun x k => if k < x.length then some x.length else none)).rewritten = n := by sorry

/-! ## 延迟因果 -/

theorem delayedCausal_succ {f : History A → Nat → B} {k : Nat} (hk : DelayedCausal f k) :
    DelayedCausal f (k + 1) := by sorry

theorem delayedCausal_of_le {f : History A → Nat → B} {k k' : Nat} (hk : DelayedCausal f k)
    (hle : k ≤ k') : DelayedCausal f k' := by sorry

theorem delayedCausal_iff_confirmed (f : History A → Nat → B) (k : Nat) :
    DelayedCausal f k ↔
      ∀ (h : History A) (i : Nat), i + k < h.length → Confirmed (fun x => f x i) h := by sorry

theorem delayedCausalOn_of_delayedCausal {f : History A → Nat → B} {k : Nat}
    (hk : DelayedCausal f k) (samples : List (History A)) :
    DelayedCausalOn samples f k := by sorry

/-- 非因果分析函数的反例：读数取整条历史的长度，对任何延迟都不满足延迟因果。 -/
theorem not_delayedCausal_length (k : Nat) :
    ¬ DelayedCausal (fun (h : History Unit) (_ : Nat) => h.length) k := by sorry

/-! ## 极限稳定 -/

theorem limitStableTo_unique {f : History A → B} {stream : Nat → A} {v w : B}
    (hv : LimitStableTo f stream v) (hw : LimitStableTo f stream w) : v = w := by sorry

theorem limitStableTo_of_confirmed_prefix {f : History A → B} {stream : Nat → A} {n : Nat}
    (hc : Confirmed f (List.ofFn (fun i : Fin n => stream i.val))) :
    LimitStableTo f stream (f (List.ofFn (fun i : Fin n => stream i.val))) := by sorry

theorem limitStableTo_iff_stableBetween (f : History A → B) (stream : Nat → A) (v : B) :
    LimitStableTo f stream v ↔
      ∃ n, f (List.ofFn (fun i : Fin n => stream i.val)) = v ∧
        ∀ m, StableBetween f stream n m := by sorry

theorem limitStableTo_iff_spectrum_singleton (f : History A → B) (stream : Nat → A) (v : B)
    [s : TailSpectrum (fun n => f (List.ofFn (fun i : Fin n => stream i.val)))] :
    LimitStableTo f stream v ↔ s.recurrent.values = [v] := by sorry

end Chan.Proofs.HistoryBasics
```

