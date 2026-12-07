module
import Applications
import EmbTargets
import Mathlib.Order.ULift
open Chan.Defs.Path Chan.Defs.Order Chan.Defs.Alt Chan.Defs
open Chan.Proofs.SymmetryBasics
namespace Fm14Witness

def a : Bar (Fin 4) := ⟨0,1,by decide⟩
def b : Bar (Fin 4) := ⟨2,3,by decide⟩
def c : Bar (Fin 4) := ⟨0,3,by decide⟩
example : gapUp a b ∧ ¬gapUp b a ∧ gapDown b a ∧ a.strictDown b = False := by decide
example : c.contains a ∧ ¬a.contains c ∧ a.strictUp b ∧ ¬b.strictUp a := by decide
example : strictAbove b 1 ∧ ¬strictAbove b 2 ∧ strictBelow a 2 ∧ ¬strictBelow a 1 := by decide

def shift : OrderEmb (Fin 3) (Fin 4) :=
  ⟨fun i => ⟨i.val + 1, by omega⟩, fun i j => by change i.val+1 ≤ j.val+1 ↔ i.val ≤ j.val; omega⟩

private theorem reflS {P : Type _} [LinearOrder P] (xs : List (Bar P)) : SameOrderType xs xs := by
  refine ⟨rfl, ?_⟩
  intro i j a b c d ha hb hc hd
  rw [ha] at hc; rw [hb] at hd
  simp only [Option.some.injEq] at hc hd
  subst c; subst d
  simp

example : SameOrderType [a,b] [a,b] := reflS _
example : overlapsList? [a,c] ∧ ¬overlapsList? [a,b] := by decide

example {P : Type _} [LinearOrder P] (xs : List (Bar P)) :
    ∃ m ≤ 2 * xs.length, ∃ cs : List (Bar (Fin m)), Fm14Review.BarImage cs xs := by
  obtain ⟨m,hm,cs,hx,_⟩ := Fm14Review.common_bar_model.mp (reflS xs)
  exact ⟨m,hm,cs,hx⟩

def lenOne (T : Type) [LinearOrder T] (xs : List (Bar T)) := xs.length = 1
theorem oldConclusion : ∀ (T : Type) [LinearOrder T] (xs : List (Bar T)),
    xs.length = 1 → lenOne T xs := Chan.Proofs.SymmetryBasics.small_model_reduction (n := 1) lenOne
  (fun _ _ _ _ xs ys h => by change xs.length = 1 ↔ ys.length = 1; rw [h.1])
  (fun _ h => h)
#check oldConclusion (Fin 4)
def liftFin4 : OrderEmb (Fin 4) (ULift.{1} (Fin 4)) :=
  ⟨ULift.up, fun _ _ => Iff.rfl⟩
#check_failure Chan.Proofs.SymmetryBasics.mapBarEmb_contains liftFin4
#check Fm14Review.mapBarEmb_contains liftFin4
#check_failure Chan.Proofs.SymmetryBasics.mapBarEmb_gapUp liftFin4
#check Fm14Review.mapBarEmb_gapUp liftFin4
#check_failure Chan.Proofs.SymmetryBasics.mapBarEmb_gapDown liftFin4
#check Fm14Review.mapBarEmb_gapDown liftFin4
#check_failure Chan.Proofs.SymmetryBasics.mapBarEmb_strictUp liftFin4
#check Fm14Review.mapBarEmb_strictUp liftFin4
#check_failure Chan.Proofs.SymmetryBasics.mapBarEmb_strictDown liftFin4
#check Fm14Review.mapBarEmb_strictDown liftFin4
#check Chan.Proofs.InterfaceLaws.mapBarEmb_overlaps liftFin4
#check_failure oldConclusion (ULift.{1} (Fin 4))

example (xs : List (Bar (ULift.{1} (Fin 4)))) (h : xs.length = 1) : overlapsList? xs := by
  apply Fm14Review.small_model_reduction (n := 1) overlapsList? overlapsList? _ _ xs h
  · intro a b _ hs
    exact Fm14Review.overlap_trial hs
  · intro ys hlen
    match ys with
    | [] => simp at hlen
    | [x] => exact x.ordered
    | x::y::rest => simp at hlen

def four : Seg (Fin 4) :=
  ⟨.up,c,⟨0,0,by decide⟩,1,2,by decide,by decide⟩
example : four.range.lo < four.entry ∧ four.entry < four.exit ∧ four.exit < four.range.hi := by decide
example : ¬∃ a b c d : Fin 3, a < b ∧ b < c ∧ c < d := by decide

example : Fm14Review.expansion [a,c,b,c] := by simp [Fm14Review.expansion,a,b,c,Bar.contains,relPos,gapDown,gapUp]
example : ¬ Fm14Review.expansion [a,a,b,b] := by simp [Fm14Review.expansion,a,b,Bar.contains,relPos,gapUp]
example : Center.CanSeedCenter [four,four,four] 0 = true ∧
    Center.CanSeedCenter [four,four,four] 1 = false := by decide

def pointTwo : OrderEmb (Fin 1) (Fin 4) :=
  ⟨fun _ => 2, fun a b => by rw [Subsingleton.elim a b]; simp⟩
def originOne : List (Bar (Fin 1)) := [⟨0,0,by decide⟩]
example : ¬Fm14Review.HasBelow originOne ∧
    Fm14Review.HasBelow (originOne.map (mapBarEmb pointTwo)) := by decide
example (i : Fin 1) : i = 0 := Subsingleton.elim _ _
example : ¬∃ f : Fin 3 → Fin 1, StrictMono f := by
  rintro ⟨f,hf⟩
  have h := hf (show (0 : Fin 3) < 1 by decide)
  rw [Subsingleton.elim (f 0) (f 1)] at h
  exact lt_irrefl _ h
end Fm14Witness

