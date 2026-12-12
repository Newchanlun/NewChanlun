module

public import Mathlib.Data.List.Count

/-! 删除带内点后，低侧记为 true，高侧记为 false。交替字 LHLHL 的两次穿越共用中间的 L。 -/

@[expose] public section

namespace ChanLab.PathH0.Word

/-- 压缩连续的相同字母。分块调用时可传入已经读过的最后一个字母。 -/
def squeeze (prev : Option Bool) : List Bool → List Bool
  | [] => []
  | x::xs =>
    if some x = prev then squeeze (some x) xs else x :: squeeze (some x) xs

def runs (w : List Bool) := (squeeze none w).count true

theorem join (prev : Option Bool) (a b : List Bool) :
    squeeze prev (a ++ b) =
      squeeze prev a ++ squeeze (a.getLast?.or prev) b := by
  induction a generalizing prev with
  | nil => simp [squeeze]
  | cons x xs ih =>
    rw [List.cons_append, squeeze, squeeze, ih]
    cases xs <;> simp <;> split <;> rfl

theorem separated (a b : List Bool) (h : a.getLast? = some false ∨ b.head? = some false) :
    runs (a ++ b) = runs a + runs b := by
  have he (p : Option Bool) (v : List Bool) :
      (squeeze p (false::v)).count true = (squeeze none (false::v)).count true := by
    cases p with
    | none => rfl
    | some p => cases p <;> simp [squeeze]
  unfold runs
  rw [join, List.count_append]
  rcases h with h|h
  · rw [h]
    cases b with
    | nil => rfl
    | cons x xs =>
      cases x
      · rw [he]
      · rfl
  · obtain ⟨w, rfl⟩ := List.head?_eq_some_iff.mp h
    rw [he]

theorem one (w : List Bool) (h : false ∉ w) :
    runs w = if true ∈ w then 1 else 0 := by
  have aux (u : List Bool) (hu : false ∉ u) : squeeze (some true) u = [] := by
    induction u with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.mem_cons, not_or] at hu
      cases x
      · exact (hu.1 rfl).elim
      · exact ih hu.2
  cases w with
  | nil => simp [runs,squeeze]
  | cons x xs =>
    simp only [List.mem_cons, not_or] at h
    cases x
    · exact (h.1 rfl).elim
    · simp [runs,squeeze,aux xs h.2]

def alt : List Bool → Prop
  | [] | [_] => True
  | x::y::ys => x ≠ y ∧ alt (y::ys)

theorem reduced (prev : Option Bool) (xs : List Bool) :
    alt (squeeze prev xs) ∧ (∀ y, (squeeze prev xs).head? = some y → some y ≠ prev) := by
  induction xs generalizing prev with
  | nil => simp [squeeze,alt]
  | cons x xs ih =>
    rw [squeeze]
    split
    · rename_i h; rw [← h]; exact ih _
    · rename_i h
      refine ⟨?_, fun y hy => ?_⟩
      · have e := ih (some x)
        cases hw : squeeze (some x) xs with
        | nil => trivial
        | cons b bs =>
          rw [hw] at e
          exact ⟨fun hxb => e.2 b rfl (congrArg some hxb.symm), e.1⟩
      · have hx : x = y := Option.some.inj hy
        exact hx ▸ h

/-- 按起始字母数相邻的异向对。 -/
def pairs (z : Bool) : List Bool → Nat
  | a::b::xs => (if a = z ∧ b ≠ z then 1 else 0) + pairs z (b::xs)
  | _ => 0

/-- 滑动一位，数完整的低、高、低三连。 -/
def lhl : List Bool → Nat
  | a::b::c::xs => (if a ∧ !b ∧ c then 1 else 0) + lhl (b::c::xs)
  | _ => 0

theorem read (w : List Bool) (hw : alt w) :
    lhl w = w.count true - 1 ∧
    pairs true w = w.count true - (if w.getLast? = some true then 1 else 0) ∧
    pairs false w = w.count true - (if w.head? = some true then 1 else 0) := by
  induction w with
  | nil => simp [lhl,pairs]
  | cons a v ih =>
    cases v with
    | nil => cases a <;> simp [lhl,pairs]
    | cons b w =>
      have v := ih hw.2
      have h := hw.1
      cases w with
      | nil => cases a <;> cases b <;> simp_all [pairs,lhl]
      | cons c xs =>
        have g := hw.2.1
        cases a <;> cases b <;> cases c <;> simp_all only [ne_eq, not_true_eq_false,
          Bool.false_eq_true, Bool.true_eq_false, not_false_eq_true]
        all_goals
          rw [lhl, pairs, v.1, v.2.1, pairs, v.2.2]
          simp
          (try split_ifs) <;> omega

def correction (w : List Bool) : Nat :=
  if w.head? = some false ∧ w.getLast? = some false ∧ true ∈ w then 1 else 0

theorem undirected (w : List Bool) (h : alt w) :
    min (pairs true w) (pairs false w) = lhl w + correction w := by
  obtain ⟨e,f,g⟩ := read w h
  rw [e,f,g]
  unfold correction
  cases w with
  | nil => simp
  | cons x xs =>
    obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp (by simp : (x::xs).getLast? ≠ none)
    have hk : true ∈ x::xs ↔ 0 < (x::xs).count true := List.count_pos_iff.symm
    simp only [hk,hy,List.head?_cons]
    cases x <;> cases y <;> simp only [Option.some.injEq,Bool.true_eq_false,
      Bool.false_eq_true,true_and,false_and,ite_true,ite_false] <;> (try split_ifs) <;> omega

end ChanLab.PathH0.Word
