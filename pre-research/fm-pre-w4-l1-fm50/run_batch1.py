#!/usr/bin/env python3
import subprocess, sys
from pathlib import Path

TARGET = Path("/var/tmp/fm-pre-w4-l1-fm50/formal_math/Chan/Proofs/LivenessBasics.lean")
END_LINE = "\nend Chan.Proofs.LivenessBasics\n"

ITEMS = [
    ("prefixOf_eq_iff", """
/-- 两条无限路径的前 `n` 项前缀相等，当且仅当它们在所有小于 `n` 的下标处取值相同。 -/
theorem prefixOf_eq_iff {P : Type*} (x y : InfPath P) (n : Nat) :
    prefixOf x n = prefixOf y n ↔ ∀ i, i < n → x i = y i := by
  constructor
  · intro h i hi
    have hget := congrArg (fun l : List P => l[i]?) h
    simpa [prefixOf, hi] using hget
  · intro h
    apply List.ext_getElem
    · simp [prefixOf]
    · intro i hi _
      have hin : i < n := by simpa [prefixOf] using hi
      simpa [prefixOf] using h i hin
"""),
    ("prefixOf_isPrefix_of_le", """
/-- 当 `m ≤ n` 时，无限路径 `x` 的前 `m` 项前缀是前 `n` 项前缀的列表前缀。 -/
theorem prefixOf_isPrefix_of_le {P : Type*} (x : InfPath P) {m n : Nat} (h : m ≤ n) :
    IsPrefix (prefixOf x m) (prefixOf x n) := by
  refine ⟨List.ofFn (fun i : Fin (n - m) => x (m + i.val)), ?_⟩
  apply List.ext_getElem
  · simp [prefixOf]
    omega
  · intro i hi _
    rw [List.getElem_append]
    split
    · simp [prefixOf]
    · rename_i hge
      have hlen : (prefixOf x m).length = m := prefixOf_length x m
      simp only [prefixOf, List.getElem_ofFn, List.length_ofFn]
      congr 1
      omega
"""),
    ("prefixOf_eq_of_le", """
/-- 若两条无限路径在较长前缀 `n` 上相等且 `m ≤ n`，则它们在较短前缀 `m` 上也相等。 -/
theorem prefixOf_eq_of_le {P : Type*} {x y : InfPath P} {m n : Nat}
    (hmn : m ≤ n) (h : prefixOf x n = prefixOf y n) :
    prefixOf x m = prefixOf y m := by
  rw [prefixOf_eq_iff] at h ⊢
  intro i hi
  exact h i (Nat.lt_of_lt_of_le hi hmn)
"""),
    ("prefixObservable_true", """
/-- 恒真路径性质满足柱集可观测 `PrefixObservable`。 -/
theorem prefixObservable_true {P : Type*} :
    PrefixObservable (fun _ : InfPath P => True) := by
  intro _ _
  exact ⟨0, fun _ _ => trivial⟩
"""),
    ("prefixObservable_false", """
/-- 恒假路径性质满足柱集可观测 `PrefixObservable`。 -/
theorem prefixObservable_false {P : Type*} :
    PrefixObservable (fun _ : InfPath P => False) := by
  intro _ hf
  exact False.elim hf
"""),
    ("prefixObservable_and", """
/-- 若两个路径性质都满足 `PrefixObservable`，则它们的合取也满足 `PrefixObservable`。 -/
theorem prefixObservable_and {P : Type*} {Q₁ Q₂ : InfPath P → Prop}
    (h₁ : PrefixObservable Q₁) (h₂ : PrefixObservable Q₂) :
    PrefixObservable (fun x => Q₁ x ∧ Q₂ x) := by
  intro x ⟨hx₁, hx₂⟩
  obtain ⟨n₁, hn₁⟩ := h₁ x hx₁
  obtain ⟨n₂, hn₂⟩ := h₂ x hx₂
  refine ⟨max n₁ n₂, fun y hpre => ⟨?_, ?_⟩⟩
  · exact hn₁ y (prefixOf_eq_of_le (Nat.le_max_left n₁ n₂) hpre)
  · exact hn₂ y (prefixOf_eq_of_le (Nat.le_max_right n₁ n₂) hpre)
"""),
    ("prefixObservable_or", """
/-- 若两个路径性质都满足 `PrefixObservable`，则它们的析取也满足 `PrefixObservable`。 -/
theorem prefixObservable_or {P : Type*} {Q₁ Q₂ : InfPath P → Prop}
    (h₁ : PrefixObservable Q₁) (h₂ : PrefixObservable Q₂) :
    PrefixObservable (fun x => Q₁ x ∨ Q₂ x) := by
  intro x hx
  rcases hx with hx₁ | hx₂
  · obtain ⟨n, hn⟩ := h₁ x hx₁
    exact ⟨n, fun y hpre => Or.inl (hn y hpre)⟩
  · obtain ⟨n, hn⟩ := h₂ x hx₂
    exact ⟨n, fun y hpre => Or.inr (hn y hpre)⟩
"""),
    ("prefixObservable_iExists", """
/-- 若指标族中的每个路径性质 `Q i` 都满足 `PrefixObservable`，则其存在并 `∃ i, Q i x` 也满足 `PrefixObservable`。 -/
theorem prefixObservable_iExists {P : Type*} {ι : Type*} {Q : ι → InfPath P → Prop}
    (h : ∀ i, PrefixObservable (Q i)) :
    PrefixObservable (fun x => ∃ i, Q i x) := by
  intro x ⟨i, hxi⟩
  obtain ⟨n, hn⟩ := h i x hxi
  exact ⟨n, fun y hpre => ⟨i, hn y hpre⟩⟩
"""),
    ("prefixObservable_exists_prefixPred", """
/-- 对任意有限历史谓词 `pred`，性质「存在某有限前缀满足 `pred`」必满足 `PrefixObservable`。 -/
theorem prefixObservable_exists_prefixPred {P : Type*} (pred : History P → Prop) :
    PrefixObservable (fun x => ∃ n, pred (prefixOf x n)) := by
  intro x ⟨n, hn⟩
  refine ⟨n, fun y hpre => ⟨n, ?_⟩⟩
  rw [hpre]
  exact hn
"""),
    ("prefixObservable_iff_exists_prefixPred", """
/-- 路径性质 `Q` 满足 `PrefixObservable`，当且仅当存在有限历史谓词 `pred` 使得对一切路径 `x`，`Q x` 等价于存在有限前缀满足 `pred`。 -/
theorem prefixObservable_iff_exists_prefixPred {P : Type*} (Q : InfPath P → Prop) :
    PrefixObservable Q ↔ ∃ pred : History P → Prop, ∀ x, Q x ↔ ∃ n, pred (prefixOf x n) := by
  constructor
  · intro hQ
    refine ⟨fun h => ∀ y, prefixOf y h.length = h → Q y, fun x => ⟨?_, ?_⟩⟩
    · intro hx
      obtain ⟨n, hn⟩ := hQ x hx
      refine ⟨n, fun y hpre => hn y ?_⟩
      simpa [prefixOf_length] using hpre
    · rintro ⟨n, hn⟩
      exact hn x (by simp [prefixOf_length])
  · rintro ⟨pred, hiff⟩
    intro x hx
    obtain ⟨n, hn⟩ := (hiff x).mp hx
    refine ⟨n, fun y hpre => (hiff y).mpr ⟨n, ?_⟩⟩
    rw [hpre]
    exact hn
"""),
    ("prefixObservable_confirmed_value", """
/-- 对任意读数器 `readout` 与目标值 `v`，性质「存在有限前缀使 `readout` 已确认且取值等于 `v`」满足 `PrefixObservable`。 -/
theorem prefixObservable_confirmed_value {P V : Type*} (readout : History P → V) (v : V) :
    PrefixObservable (fun x => ∃ n, Confirmed readout (prefixOf x n) ∧ readout (prefixOf x n) = v) := by
  exact prefixObservable_exists_prefixPred (fun h => Confirmed readout h ∧ readout h = v)
"""),
    ("eventuallyStable_iff_exists_tail", """
/-! ## 第 1 项（b）：`EventuallyStable` 基本引理与 `History` 桥接 -/

/-- `readout` 沿无限路径 `x` 最终稳定，当且仅当存在起始长度 `n` 使所有不短于 `n` 的前缀都给出与 `prefixOf x n` 相同的读数。 -/
theorem eventuallyStable_iff_exists_tail {P V : Type*} (readout : History P → V) (x : InfPath P) :
    EventuallyStable readout x ↔
      ∃ n, ∀ m, n ≤ m → readout (prefixOf x m) = readout (prefixOf x n) := by
  unfold EventuallyStable
  rw [Filter.HasBasis.eventuallyConst_iff' Filter.atTop_basis (fun _ _ => le_rfl)]
  simp
"""),
    ("eventuallyStable_iff_limitStable", """
/-- `Chan.Defs.Limits.EventuallyStable` 与 `Chan.Defs.Path.LimitStable` 对任意读数器与无限路径逐点等价。 -/
theorem eventuallyStable_iff_limitStable {P V : Type*} (readout : History P → V) (x : InfPath P) :
    EventuallyStable readout x ↔ LimitStable readout x := by
  rw [eventuallyStable_iff_exists_tail]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨readout (prefixOf x n), n, hn⟩
  · rintro ⟨v, n, hn⟩
    refine ⟨n, fun m hnm => ?_⟩
    exact (hn m hnm).trans (hn n le_rfl).symm
"""),
    ("eventuallyStable_of_confirmed_prefix", """
/-- 若读数器 `readout` 在无限路径 `x` 的某有限前缀 `prefixOf x n` 上已确认，则 `readout` 沿 `x` 最终稳定。 -/
theorem eventuallyStable_of_confirmed_prefix {P V : Type*} {readout : History P → V}
    {x : InfPath P} {n : Nat} (hc : Confirmed readout (prefixOf x n)) :
    EventuallyStable readout x := by
  rw [eventuallyStable_iff_exists_tail]
  refine ⟨n, fun m hnm => ?_⟩
  rcases prefixOf_isPrefix_of_le x hnm with ⟨tail, htail⟩
  rw [← htail]
  exact hc tail
"""),
    ("eventuallyStable_of_delayedCausal", """
private theorem prefixOf_take {P : Type*} (x : InfPath P) {m n : Nat} (h : m ≤ n) :
    (prefixOf x n).take m = prefixOf x m := by
  rcases prefixOf_isPrefix_of_le x h with ⟨tail, htail⟩
  rw [← htail, List.take_left' (prefixOf_length x m)]

/-- 若按位置读数器 `f` 满足延迟 `k` 的延迟因果性 `DelayedCausal f k`，则对任意路径 `x` 与位置 `i`，读数 `fun h => f h i` 沿 `x` 最终稳定。 -/
theorem eventuallyStable_of_delayedCausal {P V : Type*} {f : History P → Nat → V} {k : Nat}
    (hd : DelayedCausal f k) (x : InfPath P) (i : Nat) :
    EventuallyStable (fun h => f h i) x := by
  rw [eventuallyStable_iff_exists_tail]
  refine ⟨i + k + 1, fun m hm => ?_⟩
  have hlt : i + k < (prefixOf x m).length := by
    rw [prefixOf_length]
    omega
  have h1 := hd (prefixOf x m) i hlt
  rw [prefixOf_take x hm] at h1
  exact h1.symm
"""),
    ("eventuallyStable_comp", """
/-- 若 `readout` 沿无限路径 `x` 最终稳定，则对任意后复合函数 `g`，复合读数 `fun h => g (readout h)` 也沿 `x` 最终稳定。 -/
theorem eventuallyStable_comp {P V W : Type*} {readout : History P → V} (g : V → W)
    {x : InfPath P} (hs : EventuallyStable readout x) :
    EventuallyStable (fun h => g (readout h)) x := by
  rw [eventuallyStable_iff_exists_tail] at hs ⊢
  obtain ⟨n, hn⟩ := hs
  exact ⟨n, fun m hnm => congrArg g (hn m hnm)⟩
"""),
    ("eventuallyStable_const", """
/-- 常值读数器沿任意无限路径 `x` 均最终稳定。 -/
theorem eventuallyStable_const {P V : Type*} (v : V) (x : InfPath P) :
    EventuallyStable (fun _ : History P => v) x := by
  rw [eventuallyStable_iff_exists_tail]
  exact ⟨0, fun _ _ => rfl⟩
"""),
]

for name, snippet in ITEMS:
    orig = TARGET.read_text()
    assert orig.endswith(END_LINE), f"Unexpected ending before {name}"
    if f"theorem {name} " in orig:
        print(f"SKIP {name}")
        continue
    updated = orig[:-len(END_LINE)] + "\n" + snippet.lstrip("\n") + END_LINE
    TARGET.write_text(updated)
    r = subprocess.run(["bash", "/mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm50/build_one.sh"], capture_output=True, text=True)
    if r.returncode != 0:
        TARGET.write_text(orig)
        print(f"FAIL {name}")
        print(r.stdout)
        print(r.stderr)
        sys.exit(1)
    c = subprocess.run(["bash", "/mnt/mac/Volumes/AgentStorage/fm/tmp/fm-pre-w4-l1-fm50/commit_one.sh", f"proof(formal_math): #2669 证明 {name}"], capture_output=True, text=True)
    if c.returncode != 0:
        print(f"COMMIT_FAIL {name}")
        print(c.stdout, c.stderr)
        sys.exit(1)
    sha = c.stdout.strip().splitlines()[-1]
    print(f"OK {name} {sha}", flush=True)
