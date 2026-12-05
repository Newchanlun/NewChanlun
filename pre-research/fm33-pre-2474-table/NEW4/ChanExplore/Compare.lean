import ChanExplore.Closed
namespace FM33
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {P : Type _} [LinearOrder P]

theorem mainIdx_spec (d : Dir) (t b : P) (i : Nat) (xs : List (Pen P)) :
    (mainIdx d t b i xs).map (fun _ => SegTermKind.noGap) = scanMain d t b xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons p ps ih => simp only [mainIdx,scanMain]; split_ifs <;> simp [ih]
#print axioms mainIdx_spec

theorem fracIdx_spec (d : Dir) (t L : P) (i : Nat) (xs : List (Pen P)) :
    (fracIdx d t L i xs).map (fun _ => SegTermKind.noGap) = scanFractal d t L xs := by
  induction xs generalizing i L with
  | nil => rfl
  | cons p ps ih => simp only [fracIdx,scanFractal]; split_ifs <;> simp [ih]
#print axioms fracIdx_spec

theorem mainIdx_lower (d : Dir) (t b : P) (i k : Nat) (xs : List (Pen P))
    (h : mainIdx d t b i xs = some k) : i ≤ k := by
  induction xs generalizing i with
  | nil => contradiction
  | cons p ps ih =>
    simp only [mainIdx] at h
    split at h <;> try contradiction
    split at h
    · simp_all
    · exact (Nat.le_succ _).trans (ih _ h)
#print axioms mainIdx_lower

def noTie (d : Dir) (t : P) (xs : List (Pen P)) : Prop :=
  ∀ p ∈ xs, p.dir ≠ d → p.start.pivot.extreme ≠ t

private theorem earlier (d : Dir) (t b L : P) (i k : Nat) (xs : List (Pen P))
    (hL : advances d.flip b L = false) (nt : noTie d t xs) (h : mainIdx d t b i xs = some k) :
    ∃ j ≤ k, fracIdx d t L i xs = some j := by
  induction xs generalizing L i with
  | nil => contradiction
  | cons p ps ih =>
    have nt' : noTie d t ps := fun q hq => nt q (List.mem_cons_of_mem _ hq)
    have lower := mainIdx_lower _ _ _ _ _ _ h
    simp only [mainIdx] at h
    simp only [fracIdx]
    split at h <;> rename_i abort
    · contradiction
    rw [ite_eq_right abort]
    by_cases rev : p.dir ≠ d
    · simp only [ite_eq_left rev]
      have ne := nt p (by simp) rev
      split
      · exact ⟨i,lower,rfl⟩
      · rename_i missed
        have no : ¬(p.dir ≠ d ∧ advances d.flip b p.stop.pivot.extreme = true) := by
          intro hh
          apply missed
          refine ⟨ne,?_⟩
          cases d <;> simp_all [Dir.flip, advances] <;> grind
        rw [ite_eq_right no] at h
        apply ih _ _ _ nt' h
        cases d <;> simp_all [Dir.flip, advances] <;> grind
    · simp only [ite_eq_right rev]
      simp [rev] at h
      exact ih L _ hL nt' h
#print axioms earlier

theorem T3 (d : Dir) (tip base : P) (xs : List (Pen P)) (k : Nat)
    (nt : noTie d tip xs) (h : mainIdx d tip base 0 xs = some k) :
    ∃ j ≤ k, fracIdx d tip base 0 xs = some j :=
  earlier d tip base base 0 k xs (by cases d <;> simp [advances,Dir.flip]) nt h
#print axioms T3

-- 命中本身不在 take 内；完全未命中时检查整列。
def beforeHit (d : Dir) (t b : P) (i : Nat) (xs : List (Pen P)) :=
  xs.take (((mainIdx d t b i xs).getD (i + xs.length)) - i)
def noInner (d : Dir) (b : P) (ys : List (Pen P)) :=
  ∀ p ∈ ys, p.dir ≠ d → advances d b p.stop.pivot.extreme = false

private theorem agree (d : Dir) (t b : P) (i : Nat) (xs : List (Pen P))
    (nt : noTie d t xs) (ni : noInner d b (beforeHit d t b i xs)) :
    mainIdx d t b i xs = fracIdx d t b i xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons p ps ih =>
    have nt' : noTie d t ps := fun q hq => nt q (List.mem_cons_of_mem _ hq)
    by_cases abort : advances d t p.stop.pivot.extreme = true
    · simp [mainIdx,fracIdx,abort]
    by_cases hit : p.dir ≠ d ∧ advances d.flip b p.stop.pivot.extreme = true
    · simp [mainIdx,fracIdx,abort,hit.1,hit.2,nt p (by simp) hit.1]
    have before : beforeHit d t b i (p::ps) = p :: beforeHit d t b (i+1) ps := by
      simp only [beforeHit, mainIdx, ite_eq_right abort, ite_eq_right hit, List.length_cons]
      cases hh : mainIdx d t b (i+1) ps with
      | none => simp only [Option.getD_none]; rw [show i + (ps.length+1)-i = ps.length+1 by omega, show i+1+ps.length-(i+1) = ps.length by omega]; simp
      | some k =>
        have := mainIdx_lower d t b (i+1) k ps hh
        simp only [Option.getD_some]
        rw [show k-i = (k-(i+1))+1 by omega,List.take_succ_cons]
    rw [before] at ni
    have tail := ih (i+1) nt' (fun q hq => ni q (List.mem_cons_of_mem _ hq))
    by_cases rev : p.dir ≠ d
    · have inside := ni p (by simp) rev
      have miss : advances d.flip b p.stop.pivot.extreme ≠ true := fun h => hit ⟨rev,h⟩
      simp [mainIdx,fracIdx,abort,rev,inside,miss,tail]
    · simp [mainIdx,fracIdx,abort,rev,tail]
#print axioms agree

theorem T4 (d : Dir) (tip base : P) (xs : List (Pen P))
    (nt : noTie d tip xs) (ni : noInner d base (beforeHit d tip base 0 xs)) :
    mainIdx d tip base 0 xs = fracIdx d tip base 0 xs ∧
    scanMain d tip base xs = scanFractal d tip base xs := by
  have h := agree d tip base 0 xs nt ni
  exact ⟨h, by rw [← mainIdx_spec _ _ _ 0, ← fracIdx_spec _ _ _ 0,h]⟩
#print axioms T4
end FM33

namespace FM33
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {P : Type _} [LinearOrder P]
private theorem no_opposite (d : Dir) (t b L : P) (i : Nat) (xs : List (Pen P))
    (h : ∀ p ∈ xs, p.dir = d) :
    mainIdx d t b i xs = none ∧ fracIdx d t L i xs = none := by
  induction xs generalizing i with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    have eq := h p (by simp)
    have rr := ih (i+1) (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp [mainIdx,fracIdx,eq,rr]
#print axioms no_opposite

theorem one_opposite (d : Dir) (t b : P) (i : Nat) (xs : List (Pen P))
    (nt : noTie d t xs) (one : (xs.filter (fun p => p.dir ≠ d)).length ≤ 1) :
    mainIdx d t b i xs = fracIdx d t b i xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons p ps ih =>
    by_cases rev : p.dir ≠ d
    · have allEq : ∀ q ∈ ps, q.dir = d := by
        simpa [rev] using one
      have same := no_opposite d t b (if advances d b p.stop.pivot.extreme then p.stop.pivot.extreme else b)
        (i+1) ps allEq
      simp [mainIdx,fracIdx,rev,nt p (by simp) rev,same]
    · have eq := not_not.mp rev
      have next := ih (i+1) (fun q hq => nt q (List.mem_cons_of_mem _ hq)) (by simpa [eq] using one)
      simp [mainIdx,fracIdx,eq,next]
#print axioms one_opposite
end FM33
