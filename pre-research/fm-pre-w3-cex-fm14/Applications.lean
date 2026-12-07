module
public import Design
@[expose] public section
namespace Fm14Review
open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Path Chan.Proofs.InterfaceLaws
open Chan.Proofs.SymmetryBasics
universe u v
variable {P : Type u} {Q : Type v} [LinearOrder P] [LinearOrder Q]

private theorem ov_map (f : OrderEmb P Q) (xs : List (Bar P)) :
    overlapsList? (xs.map (mapBarEmb f)) ↔ overlapsList? xs := by
  cases xs with
  | nil => rfl
  | cons a bs => exact mapBarEmb_overlapsList f a bs

theorem overlap_trial {xs : List (Bar P)} {ys : List (Bar Q)}
    (h : SameOrderType xs ys) : overlapsList? xs ↔ overlapsList? ys := by
  exact bar_natural_invariant overlapsList? overlapsList? (fun _ => overlapsList?)
    (fun _ cs f => ov_map f cs) (fun _ cs g => ov_map g cs) h

def expansion : List (Bar P) → Prop
  | [a,b,c,d] =>
    if p : b.contains a then
      if q : d.contains c then relPos ⟨a,b,p⟩ ⟨c,d,q⟩ = .expansionUp else False
    else False
  | _ => False

private theorem exp_map (f : OrderEmb P Q) (xs : List (Bar P)) :
    expansion (xs.map (mapBarEmb f)) ↔ expansion xs := by
  match xs with
  | [a,b,c,d] =>
    simp [expansion, relPos, gapDown, gapUp, Bar.contains, mapBarEmb, f.le_iff,
      emb_lt_iff f]; grind
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => rfl

theorem relPos_trial {xs : List (Bar P)} {ys : List (Bar Q)}
    (h : SameOrderType xs ys) : expansion xs ↔ expansion ys := by
  exact bar_natural_invariant expansion expansion (fun _ => expansion)
    (fun _ cs f => exp_map f cs) (fun _ cs g => exp_map g cs) h

def tag (b : Bar P) : Seg P :=
  ⟨.up, b, ⟨0,0,by decide⟩, b.lo, b.hi, ⟨le_rfl,b.ordered⟩,⟨b.ordered,le_rfl⟩⟩

private theorem seed_map (f : OrderEmb P Q) (xs : List (Seg P)) (i : Nat) :
    Center.CanSeedCenter (xs.map (Seg.mapEmb f)) i = Center.CanSeedCenter xs i := by
  simp only [Center.CanSeedCenter, List.getElem?_map]
  cases a : xs[i]? <;> cases b : xs[i+1]? <;> cases c : xs[i+2]? <;>
    simp [mapSeg_seedBounds, f.le_iff]

private theorem seed_range (xs : List (Seg P)) (i : Nat) :
    Center.CanSeedCenter ((xs.map Seg.range).map tag) i = Center.CanSeedCenter xs i := by
  simp only [Center.CanSeedCenter, List.getElem?_map]
  cases a : xs[i]? <;> cases b : xs[i+1]? <;> cases c : xs[i+2]? <;> rfl

def seedRead (i : Nat) (xs : List (Bar P)) : Prop := Center.CanSeedCenter (xs.map tag) i = true

private theorem seedRead_map (f : OrderEmb P Q) (xs : List (Bar P)) (i : Nat) :
    seedRead i (xs.map (mapBarEmb f)) ↔ seedRead i xs := by
  have he : (xs.map (mapBarEmb f)).map tag = (xs.map tag).map (Seg.mapEmb f) := by
    simp only [List.map_map]; rfl
  unfold seedRead
  rw [he, seed_map]

theorem center_trial {xs : List (Seg P)} {ys : List (Seg Q)} (i : Nat)
    (h : SameOrderType (xs.map Seg.range) (ys.map Seg.range)) :
    Center.CanSeedCenter xs i = true ↔ Center.CanSeedCenter ys i = true := by
  rw [← seed_range xs i, ← seed_range ys i]
  exact bar_natural_invariant (seedRead i) (seedRead i) (fun _ => seedRead i)
    (fun _ cs f => seedRead_map f cs i) (fun _ cs g => seedRead_map g cs i) h

theorem center_seg_trial {xs : List (Seg P)} {ys : List (Seg Q)} (i : Nat)
    (h : SameSegOrderType xs ys) :
    Center.CanSeedCenter xs i = Center.CanSeedCenter ys i := by
  obtain ⟨m,_,cs,⟨f,rfl⟩,⟨g,rfl⟩⟩ := common_seg_model.mp h
  rw [seed_map, seed_map]

abbrev HasBelow (xs : List (Bar P)) : Prop := ∃ p : P, ∀ b ∈ xs, p < b.lo
def single : List (Bar (Fin 4)) := [⟨2,2,by decide⟩]
theorem nonnatural_witness :
    HasBelow single ∧ ¬ HasBelow (SmallModel.compress single).cells := by decide

example (a b : Bar P) : overlapsList? [a,b] ↔ overlaps a b := Iff.rfl

#print axioms overlap_trial
#print axioms relPos_trial
#print axioms center_trial
#print axioms center_seg_trial
#print axioms nonnatural_witness
#print axioms seg_model_reduction
#print axioms Fm14Review.small_model_reduction
end Fm14Review

