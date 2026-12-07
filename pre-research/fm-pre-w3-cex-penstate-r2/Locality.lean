import Chan.Defs.Base.Pen
namespace R2
open Chan.Defs.Base Chan.Defs.Order Chan.Defs.Alt
variable {P : Type _} [LinearOrder P]
private def ahead (f : LocalFractal P) := if f.kind = .bottom then Dir.up else Dir.down
private def beyond (d : Dir) (p : P) (b : MergedBar P) :=
  if d = .up then decide (p < b.range.hi) else decide (b.range.lo < p)
private def tip (d : Dir) (b : MergedBar P) := if d = .up then b.range.hi else b.range.lo
private def going (f : LocalFractal P) (xs : List (MergedBar P)) :=
  if xs.any (beyond (ahead f).flip f.extreme) then (ahead f).flip else ahead f
private def phase (d : Dir) (xs : List (MergedBar P)) : PenPhase :=
  match xs.reverse with
  | [] => .extending
  | b::ys => if ys.all (fun a => beyond d (tip d a) b) then .extending else .forming
private def readTail (f : LocalFractal P) (xs : List (MergedBar P)) : PenOnlineState :=
  ⟨going f xs,phase (going f xs) xs⟩
private theorem read_eq (r : PenRule) (tie : PenTiePolicy) (bs : List (MergedBar P)) (f : LocalFractal P)
    (h : (penPivots r bs tie).getLast? = some f) :
    penOnlineState r bs tie = some (readTail f (bs.drop (f.center+1))) := by
  rw [penOnlineState,h]
  cases hr : (bs.drop (f.center+1)).reverse <;> simp [readTail,phase,going,ahead,beyond,tip,hr]

private theorem firstCross (d : Dir) (p : P) (xs : List (MergedBar P)) (b : MergedBar P)
    (h : xs.any (beyond d p) = false) (hb : beyond d p b = true) :
    phase d (xs++[b]) = .extending := by
  simp only [phase,List.reverse_append,List.reverse_singleton,List.singleton_append]
  have hh : xs.reverse.all (fun a => beyond d (tip d a) b) = true := by
    simp only [List.all_eq_true,List.mem_reverse]
    intro a ha
    have hx : beyond d p a = false := Bool.eq_false_iff.mpr ((List.any_eq_false.mp h) a ha)
    cases d <;> simp [beyond,tip] at hb hx ⊢ <;> grind
  simp [hh]

private theorem noFlipForm (f : LocalFractal P) (xs : List (MergedBar P)) (b : MergedBar P)
    (h : (readTail f (xs++[b])).phase = .forming) :
    going f xs = going f (xs++[b]) := by
  by_cases old : xs.any (beyond (ahead f).flip f.extreme) = true
  · simp [going,List.any_append,old]
  · by_cases fresh : beyond (ahead f).flip f.extreme b = true
    · have hc := firstCross _ _ _ _ (Bool.eq_false_iff.mpr old) fresh
      simp [readTail,going,List.any_append,old,fresh,hc] at h
    · simp [going,List.any_append,old,fresh]

theorem local_no_flip_to_forming (r : PenRule) (tie : PenTiePolicy)
    (bs : List (MergedBar P)) (b : MergedBar P) (f g : LocalFractal P)
    (hf : (penPivots r bs tie).getLast? = some f)
    (hg : (penPivots r (bs++[b]) tie).getLast? = some g)
    (loc : g = f ∨ g.center+1 = bs.length)
    {s t : PenOnlineState} (hs : penOnlineState r bs tie = some s)
    (ht : penOnlineState r (bs++[b]) tie = some t) (form : t.phase = .forming) :
    s.dir = t.dir := by
  rw [read_eq _ _ _ _ hf] at hs
  rw [read_eq _ _ _ _ hg] at ht
  cases Option.some.inj hs
  cases Option.some.inj ht
  rcases loc with rfl | hnew
  · by_cases hle : g.center+1 ≤ bs.length
    · rw [List.drop_append_of_le_length hle] at form ⊢
      exact noFlipForm _ _ _ form
    · have h1 : bs.drop (g.center+1) = [] := List.drop_eq_nil_of_le (by omega)
      have h2 : (bs++[b]).drop (g.center+1) = [] := List.drop_eq_nil_of_le (by simp; omega)
      rw [h1,h2]
  · rw [hnew,List.drop_left] at form
    simp [readTail,phase] at form
end R2
