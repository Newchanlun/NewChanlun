module
public import Reference
@[expose] public section
namespace Technical.Kernel
open Chan.Defs Chan.Defs.Base
set_option maxRecDepth 10000
private theorem findSome_none {α β : Type} {p : α → Option β} {l : List α}
    (h : ∀ x ∈ l, p x = none) : l.findSome? p = none := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp [List.findSome?, h a (by simp), ih (fun x hx => h x (by simp [hx]))]

variable {e : LocalFractal ℚ → LocalFractal ℚ → Bool} {all : List (LocalFractal ℚ)}
private theorem repair_step {a : LocalFractal ℚ} {rest : List (LocalFractal ℚ)}
    {prev : Option (LocalFractal ℚ)}
    (ha : a ∈ all)
    (slot : ∀ x ∈ all, prev.all (e · x) = true → rest.head?.all (e x ·) = true → x = a)
    (start : prev = none → ∀ y ∈ all, e y a ≠ true)
    (finish : rest.head? = none → ∀ y ∈ all, e a y ≠ true)
    (adj : ∀ b, rest.head? = some b → ∀ x ∈ all, ¬ (a.first < x.first ∧ x.first < b.first))
    (ih : penPivots.penRepair .preferEarlier e all (some a) rest = none) :
    penPivots.penRepair .preferEarlier e all prev (a :: rest) = none := by
  have left : (if prev.isNone then (a :: all).findSome? (fun x =>
      if penPivots.equalExtreme x a && rest.head?.all (e x ·) then
        (all.find? (e · x)).map (·, x) else none) else none) = none := by
    split
    · rename_i h
      have h0 : prev = none := by simpa using h
      apply findSome_none
      intro x hx
      have hm : x ∈ all := (List.mem_cons.mp hx).elim (· ▸ ha) id
      split
      · rename_i ht
        have he := slot x hm (by simp [h0]) (Bool.and_eq_true_iff.mp ht).2
        subst x
        rw [List.find?_eq_none.mpr (start h0)]
        rfl
      · rfl
    · rfl
  have right : (if rest.head?.isNone then (a :: all).findSome? (fun x =>
      if penPivots.equalExtreme x a && prev.all (e · x) then
        (all.find? (e x ·)).map (x, ·) else none) else none) = none := by
    split
    · rename_i h
      have h0 : rest.head? = none := by simpa using h
      apply findSome_none
      intro x hx
      have hm : x ∈ all := (List.mem_cons.mp hx).elim (· ▸ ha) id
      split
      · rename_i ht
        have he := slot x hm (Bool.and_eq_true_iff.mp ht).2 (by simp [h0])
        subst x
        rw [List.find?_eq_none.mpr (finish h0)]
        rfl
      · rfl
    · rfl
  have best : all.find? (fun x => penPivots.preferPivot .preferEarlier x a &&
      prev.all (e · x) && rest.head?.all (e x ·)) = none := by
    apply List.find?_eq_none.mpr
    intro x hx h
    obtain ⟨⟨hp,hl⟩,hr⟩ := by simpa only [Bool.and_eq_true_iff] using h
    have hh := slot x hx hl hr
    subst x
    simp [penPivots.preferPivot, penPivots.betterExtreme, penPivots.equalExtreme] at hp
  rw [penPivots.penRepair]
  simp only [left,right,best]
  cases hh : rest.head? with
  | none => simp [ih]
  | some b =>
    have hb : all.filter (fun x => decide (a.first < x.first) && decide (x.first < b.first)) = [] :=
      List.filter_eq_nil_iff.mpr (fun x hx h => adj b hh x hx (by simpa using h))
    simp [hb,ih]

/-- 按时间严格排序且已占满全部候选的链不留空位；等价替身也必须严格落在原来的两邻之间。 -/
private def prevAt (v : Nat → LocalFractal ℚ) : Nat → Option (LocalFractal ℚ)
  | 0 => none
  | i+1 => some (v i)
private theorem repair_suffix (v : Nat → LocalFractal ℚ) (n : Nat)
    (cover : ∀ x, x ∈ all ↔ ∃ j < n, v j = x)
    (incr : ∀ i < n, ∀ j < n, (v i).first < (v j).first → i < j)
    (edgeLt : ∀ i < n, ∀ j < n, e (v i) (v j) = true → i < j)
    (k i : Nat) (len : i+k=n) :
    penPivots.penRepair .preferEarlier e all (prevAt v i) ((List.range' i k).map v) = none := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    have hi : i < n := by omega
    have hmem := (cover (v i)).mpr ⟨i,hi,rfl⟩
    rw [List.range'_succ,List.map_cons]
    let r := (List.range' (i+1) k).map v
    change penPivots.penRepair _ _ _ _ (v i :: r) = none
    have headNil (hk : k = 0) : r.head? = none := by simp [r,hk]
    have headSome (hk : k ≠ 0) : r.head? = some (v (i+1)) := by
      obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp [r,ht,List.range'_succ]
    apply repair_step hmem
    · intro x hx hp hn
      obtain ⟨j,hj,rfl⟩ := (cover x).mp hx
      have lo : i ≤ j := by
        cases i with
        | zero => omega
        | succ p =>
          have h := edgeLt p (by omega) j hj (by simpa [prevAt] using hp)
          omega
      have up : j ≤ i := by
        by_cases hk : k = 0
        · omega
        · have h := edgeLt j hj (i+1) (by omega) (by simpa [headSome hk] using hn)
          omega
      exact congrArg v (by omega)
    · intro hp y hy he
      obtain ⟨j,hj,rfl⟩ := (cover y).mp hy
      have hh := edgeLt j hj i hi he
      cases i with
      | zero => omega
      | succ p => simp [prevAt] at hp
    · intro hn y hy he
      obtain ⟨j,hj,rfl⟩ := (cover y).mp hy
      have hh := edgeLt i hi j hj he
      by_cases hk : k = 0
      · omega
      · simp [headSome hk] at hn
    · intro b hb x hx ⟨hl,hr⟩
      obtain ⟨j,hj,rfl⟩ := (cover x).mp hx
      by_cases hk : k = 0
      · simp [headNil hk] at hb
      · have beq : v (i+1) = b := by simpa [headSome hk] using hb
        subst b
        have h1 := incr i hi j hj hl
        have h2 := incr j hj (i+1) (by omega) hr
        omega
    · exact ih (i+1) (by omega)
theorem repair_full (v : Nat → LocalFractal ℚ) (n : Nat)
    (hall : (List.range n).map v = all)
    (incr : ∀ i < n, ∀ j < n, (v i).first < (v j).first → i < j)
    (edgeLt : ∀ i < n, ∀ j < n, e (v i) (v j) = true → i < j) :
    penPivots.penRepair .preferEarlier e all none all = none := by
  have cover (x) : x ∈ all ↔ ∃ j < n, v j = x := by
    rw [← hall]; simp only [List.mem_map,List.mem_range]
  have h := repair_suffix v n cover incr edgeLt n 0 (by omega)
  simpa only [← List.range_eq_range',hall,prevAt] using h
end Technical.Kernel
