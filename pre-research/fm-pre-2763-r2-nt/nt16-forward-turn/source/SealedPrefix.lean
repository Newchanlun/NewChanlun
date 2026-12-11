import TowerCover
namespace Forward
open Chan.Defs Chan.Defs.Alt Chan.Defs.Base Chan.Defs.Order RawCover
variable {P : Type} [LinearOrder P]
abbrev al (d : Dir) (xs : List (Cell P)) := (alternateRanges d xs).val.items
theorem alPre {xs ys : List (Cell P)} (h : xs <+: ys) (d : Dir) : al d xs <+: al d ys := by
  obtain ⟨zs,rfl⟩ := h
  induction xs generalizing d with
  | nil => exact List.nil_prefix
  | cons a xs ih =>
    rcases a with ⟨r,s⟩
    exact List.cons_prefix_cons.mpr ⟨rfl,ih d.flip⟩
theorem alDrop (xs : List (Cell P)) (last : Cell P) (d : Dir) :
    (al d (xs ++ [last])).dropLast = al d xs := by
  induction xs generalizing d with
  | nil => cases last; rfl
  | cons a xs ih =>
    rcases a with ⟨r,s⟩
    have hn : al d.flip (xs ++ [last]) ≠ [] := by
      cases xs with
      | nil => cases last; simp [al,alternateRanges]
      | cons b => cases b; simp [al,alternateRanges]
    simp only [List.cons_append,al,alternateRanges,List.dropLast_cons_of_ne_nil hn]
    exact congrArg _ (ih d.flip)
def finished (z : Option Dir × List (Cell P)) : List (Seg P) :=
  match z.1 with
  | none => []
  | some d => (al d z.2.reverse).dropLast
theorem moreWalk (d : Dir) (p c : Cell P) (dir : Option Dir) (rev xs : List (Cell P)) :
    al d rev.reverse <+: finished (priceRuns.walk p c (some d) dir rev xs) := by
  induction xs generalizing p c dir rev with
  | nil => simp [finished,priceRuns.walk,alDrop]
  | cons x xs ih =>
    simp only [priceRuns.walk]
    split
    · apply ih
    · split
      · exact (alPre (by simp) d).trans (ih _ _ _ (c::rev))
      · apply ih
theorem appendWalk (p c : Cell P) (first dir : Option Dir) (rev xs ys : List (Cell P)) :
    finished (priceRuns.walk p c first dir rev xs) <+:
      finished (priceRuns.walk p c first dir rev (xs ++ ys)) := by
  induction xs generalizing p c first dir rev with
  | nil =>
    cases first with
    | none => exact List.nil_prefix
    | some d => simpa [priceRuns.walk,finished,alDrop] using moreWalk d p c dir rev ys
  | cons x xs ih =>
    simp only [List.cons_append,priceRuns.walk]
    split
    · apply ih
    · split <;> apply ih
theorem runsPre {xs ys : List (Cell P)} (hp : xs <+: ys) :
    (priceRuns xs).items.dropLast <+: (priceRuns ys).items.dropLast := by
  obtain ⟨zs,rfl⟩ := hp
  cases xs with
  | nil => exact List.nil_prefix
  | cons a xs =>
    have go (s : List (Cell P)) :
        (priceRuns (a::s)).items.dropLast = finished (priceRuns.walk a a none none [] s) := by
      simp only [priceRuns]
      cases h : priceRuns.walk a a none none [] s with
      | mk f list => cases f <;> rfl
    simpa only [List.cons_append,go] using appendWalk a a none none [] xs zs
theorem closedPre {ts us : List (Tick P)} (h : ts <+: us) (ht : Increasing ts) (hu : Increasing us) :
    (closedBase ts ht).items <+: (closedBase us hu).items :=
  runsPre (h.map cell)
end Forward
