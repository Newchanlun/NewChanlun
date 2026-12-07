namespace Collision
open Chan.Defs Chan.Defs.Signal Chan.Defs.Alt Chan.Defs.Center Chan.Defs.Level
universe u
variable {P : Type u} [LinearOrder P]

private theorem shapeOf {z : Center P} {xs : List (Seg P)} {s : Dir} {i : Nat}
    (h : z.thirdAt s xs i = true) : z.thirdShapeAt s xs i = true := by
  unfold Center.thirdAt Center.firstShapeIndex? at h
  exact List.find?_some (beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2)

private theorem thirdAtDisjoint {z : Center P} {xs : List (Seg P)} {i : Nat}
    (hu : z.thirdAt .up xs i = true) (hd : z.thirdAt .down xs i = true) : False := by
  have a := shapeOf hu
  have b := shapeOf hd
  unfold Center.thirdShapeAt at a b
  cases he : xs[i]? <;> cases hb : xs[i+1]? <;>
    simp [he, hb, Center.thirdBuyEvent, Center.thirdSellEvent] at a b
  grind

private theorem thirdDisjoint (d : Decomposition P) (k : Nat)
    (hu : thirdPoint d .up k = true) (hd : thirdPoint d .down k = true) : False := by
  have a := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hu).1).1
  have b := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hd).1).1
  unfold thirdGeometry at a b
  split at a
  · contradiction
  · rename_i h
    simp only [h, ite_false] at b
    cases hz : d.recent d.origin k <;> cases hp : d.prices? (k-2) <;>
      simp only [hz, hp, Bool.false_eq_true, Bool.and_eq_true] at a b
    exact thirdAtDisjoint a.1 b.1

private theorem recentOrigin (d : Decomposition P) : d.recent d.origin d.origin = none := by
  unfold Decomposition.recent
  suffices h : (d.ledger.centers.filter fun z => decide (d.origin ≤ z.start ∧ z.start+3 ≤ d.origin)) = [] by
    rw [h]; rfl
  apply List.filter_eq_nil_iff.mpr
  intro z _
  simp; omega

private theorem rawOr (d : Decomposition P) (s : Dir) (k : Nat) :
    (match s with
    | .up => isThirdBuy d k || isPseudoThirdBuy d k
    | .down => isThirdSell d k || isPseudoThirdSell d k) = thirdPoint d s k := by
  cases s <;> cases h : d.depth <;>
    simp [isThirdBuy, isThirdSell, isPseudoThirdBuy, isPseudoThirdSell, h]

private theorem rawIf (d : Decomposition P) (s : Dir) (k : Nat) :
    (if 0 < d.depth then
      match s with | .up => isThirdBuy d k | .down => isThirdSell d k
    else match s with | .up => isPseudoThirdBuy d k | .down => isPseudoThirdSell d k)
    = thirdPoint d s k := by
  cases s <;> cases h : d.depth <;>
    simp [isThirdBuy, isThirdSell, isPseudoThirdBuy, isPseudoThirdSell, h]

private def event (d : Decomposition P) (s : Dir) (k : Nat) : Option N.ConstructionOutcome :=
  if F.inducedThird d s k then some .completed
  else if F.inducedThird d s.flip k then some .failed else none

private theorem eventOrigin (d : Decomposition P) (s : Dir) : event d s d.origin = none := by
  cases hz : F.Decomposition.inducedCenter? d <;>
    simp [event, F.inducedThird, hz, recentOrigin]

private theorem nEvent (d : Decomposition P) (s : Dir) (z : Center P)
    (hz : F.Decomposition.inducedCenter? d = some z) (k : Nat) :
    (if decide (d.recent d.origin k = some z) then
      match thirdPoint d s k, thirdPoint d s.flip k with
      | true, false => some N.ConstructionOutcome.completed
      | false, true => some N.ConstructionOutcome.failed
      | _, _ => none
    else none) = event d s k := by
  unfold event F.inducedThird
  simp only [rawOr, hz]
  by_cases hr : d.recent d.origin k = some z
  · cases s <;> cases hu : thirdPoint d .up k <;> cases hd : thirdPoint d .down k <;>
      simp [hr, Dir.flip, hu, hd] <;> exact False.elim (thirdDisjoint d k hu hd)
  · simp [hr]

private theorem scanF (d : Decomposition P) (s : Dir) (xs : List Nat) :
    Option.map outF (match xs.find? (fun k => F.inducedThird d .up k || F.inducedThird d .down k) with
    | none => some F.ConstructionOutcome.constructing
    | some k => if F.inducedThird d s k then some .completed else some .failed) =
    some ((xs.findSome? (event d s)).getD .forming) := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    cases s <;> cases hu : F.inducedThird d .up k <;> cases hd : F.inducedThird d .down k <;>
      simp [event, Dir.flip, hu, hd, outF] at ih ⊢ <;>
      exact ih
end Collision

