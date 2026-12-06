import ChanExplore.Nine
import ChanExplore.TopZero
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
open ChanExplore.Nine PreTower PreTower.TopZero
namespace AuditRestricted
def good {P : Type} [LinearOrder P] (xs : List (Seg P)) (i j : Nat) : Bool :=
  match xs[i]?, xs[j-1]?, BlockRule.coarsen xs i j .firstSegment with
  | some a, some b, some u => decide (u.zigStart = a.zigStart ∧ u.zigEnd = b.zigEnd)
  | _,_,_ => false
def allowed {P : Type} [LinearOrder P] (k : Nat) (xs : List (Seg P)) (i j : Nat) :=
  k == 0 && j == i+3 && (window? xs i j).isSome && good xs i j
def restricted : BlockRule.{0} where
  rank k xs _ i j := if allowed k xs i j then some 0 else none
  confirmed k xs _ i j := allowed k xs i j
theorem length_eq {P : Type} [LinearOrder P] {k i j n : Nat} {xs : List (Seg P)} {p : List Nat}
    (h : restricted.rank k xs p i j = some n) : j = i+3 := by
  change (if allowed k xs i j then some 0 else none) = some n at h
  split at h
  · rename_i yes
    simp [allowed] at yes
    exact yes.1.1.2
  · contradiction
theorem det : DeterministicRule restricted := by
  intro P inst k xs p i
  apply det_at
  intro j l hj hl
  obtain ⟨_,rj,_⟩ := pref_info _ hj
  obtain ⟨_,rl,_⟩ := pref_info _ hl
  exact (length_eq rj).trans (length_eq rl).symm
theorem topZeroExists {P : Type} [LinearOrder P] (b : AltSeq P) :
    TopZeroUnique restricted .firstSegment b :=
  z3 det (fun _ _ _ _ _ _ h => Nat.le_of_eq (length_eq h).symm)
def b : Zigzag Nat := ⟨⟨segsOfPrices [1,3,0,2,0], by decide⟩, by decide⟩
example : restricted.ends 0 b.val.items [] 0 = [] ∧
    restricted.ends 0 b.val.items [] 1 = [(4,0)] := by decide +kernel
theorem noOriginalCanonical : ¬ Nonempty (LocalCanonicalDecomp restricted .firstSegment b.val) :=
  badTop_empty (i:=1) (by unfold BadTop; decide +kernel) .firstSegment
#print axioms topZeroExists
#print axioms noOriginalCanonical
end AuditRestricted
