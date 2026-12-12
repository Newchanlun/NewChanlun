module

public import ChanLab.Proved.PathH0.Elder
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! 实值路径沿接缝拆开时，接缝的跳幅、两侧最低点和死亡条寿命满足同一记账等式。 -/

@[expose] public section

noncomputable section
namespace ChanLab.PathH0

def variation : List ℝ → ℝ
  | a::b::xs => |a-b| + variation (b::xs)
  | _ => 0

theorem jump {u v : List ℝ} {a b : ℝ}
    (hu : u.getLast? = some a) (hv : v.head? = some b) :
    variation (u ++ v) = variation u + |a-b| + variation v := by
  induction u with
  | nil => simp at hu
  | cons x xs ih =>
    cases xs with
    | nil =>
      cases v with
      | nil => simp at hv
      | cons y ys =>
        simp at hu hv
        simp [variation,hu,hv]
    | cons y ys =>
      have ht : (y :: ys).getLast? = some a := by simpa using hu
      have i := ih ht
      rw [List.cons_append] at i
      rw [List.cons_append, List.cons_append, variation, i, variation]
      simp only [add_assoc]

def lifetime (s : List (ℝ × ℝ)) : ℝ := (s.map fun q => q.2 - q.1).sum

theorem charge (l r : Tree ℝ) :
    lifetime (l.link r).bars = max l.hi r.hi - max l.lo r.lo + lifetime l.bars + lifetime r.bars := by
  have bound : max l.lo r.lo ≤ max l.hi r.hi :=
    max_le_max (l.extrema.2.2 _ l.extrema.1).2 (r.extrema.2.2 _ r.extrema.1).2
  rw [Tree.bars]
  rcases bound.eq_or_lt with h|h
  · simp [lifetime,h]
  · simp [lifetime,h,add_assoc]

theorem abs_edge (a b : ℝ) : |a-b| = 2 * max a b - a - b := by
  rcases le_total b a with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h]; linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_right h]; linarith

/-- 边变化的未封顶恒等式。拼接时一次只收一条短条的寿命。 -/
theorem balance (t : Tree ℝ) (ht : t.Valid) :
    variation t.path = 2 * lifetime t.bars + t.first + t.last - 2 * t.lo := by
  induction t with
  | pt => simp [variation, Tree.path, Tree.bars, lifetime, Tree.lo, Tree.first, Tree.last]; linarith
  | link l r hl hr =>
    obtain ⟨a,b,c⟩ := ht
    rw [Tree.path, jump l.endpoints.2 r.endpoints.1, hl a, hr b, abs_edge, charge, c,
        Tree.first, Tree.last, Tree.lo]
    linarith [min_add_max l.lo r.lo]

/-- 任意非空路径。最低价来自全路，首末较低价不是全路最低价的代名词。 -/
theorem foldback (x : ℝ) (xs : List ℝ) :
    let t := Tree.build x xs
    (variation (x::xs) - |x - xs.getLastD x|) / 2 =
      lifetime t.bars + min x (xs.getLastD x) - t.lo := by
  intro t
  have hz := Tree.spans x xs
  have h := balance t hz.1
  have he := t.endpoints
  rw [show t.path = _ from hz.2] at he h
  have hf : x = t.first := Option.some.inj he.1
  have hb : xs.getLastD x = t.last := by
    have e := congrArg (fun p => p.getD x) he.2
    cases xs <;> simpa using e
  rw [h, ← hf, ← hb, abs_edge]
  linarith [min_add_max x (xs.getLastD x)]

end ChanLab.PathH0
