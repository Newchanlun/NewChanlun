import ChanExplore.Scans
namespace FM33
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {P : Type _} [LinearOrder P]

private def persists {α : Type _} (a b : Option α) := ∀ k, a = some k → b = some k
private theorem same {α : Type _} (x : Option α) : persists x x := fun _ h => h
#print axioms same
private theorem branch {α : Type _} (c : Prop) [Decidable c] {x y x' y' : Option α}
    (h : persists x x') (g : persists y y') : persists (if c then x else y) (if c then x' else y') := by
  split <;> assumption
#print axioms branch

theorem observe_append (d : Dir) (kind k : SegTermKind) (tip base : P) (i : Nat)
    (u v : List (FeatureElem P)) (a b : Bool) (xs ys : List (Pen P))
    (h : observeBreak d kind tip base i u v a b xs = some k) :
    observeBreak d kind tip base i u v a b (xs ++ ys) = some k := by
  revert h
  revert k
  change persists _ _
  induction xs generalizing i u v a b with
  | nil => intro k h; contradiction
  | cons p ps ih =>
    rw [List.cons_append,observeBreak,observeBreak]
    apply branch _ (same _)
    cases kind <;> dsimp only <;> apply branch _ (same _) <;> exact ih _ _ _ _ _
#print axioms observe_append

theorem segmentBreak_append (cfg : SegRuleConfig) (d : Dir) (before xs ys : List (Pen P))
    (k : SegTermKind) (h : segmentBreak cfg d before xs = some k) :
    segmentBreak cfg d before (xs++ys) = some k := by
  cases xs with
  | nil => simp [segmentBreak] at h
  | cons p ps =>
    cases ps with
    | nil => simp [segmentBreak] at h
    | cons q qs =>
      cases qs with
      | nil => simp [segmentBreak] at h
      | cons r rs =>
        cases hh : (stdFeatureSeq d (featureSeq d before)).getLast? with
        | none => simp [segmentBreak,hh] at h
        | some l =>
          revert h; revert k
          change persists _ _
          simp only [List.cons_append,segmentBreak,hh]
          apply branch _ (same _)
          apply branch _ (same _)
          apply branch _ (same _)
          exact fun k h => observe_append _ _ k _ _ _ _ _ _ _ (q::r::rs) ys h
#print axioms segmentBreak_append
end FM33
