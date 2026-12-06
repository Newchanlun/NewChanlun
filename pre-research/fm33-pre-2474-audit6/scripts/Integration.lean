import Chan.Defs.Base.Segment
namespace Audit6
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {P : Type _} [LinearOrder P]
def fields (x : Seg P) := (x.entry,x.exit,x.range,x.source)
theorem keep_fields (d : Dir) (xs : List (Seg P)) :
    (parseSegments.go d xs).val.items.map fields = xs.map fields := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    change fields {x with dir := d} :: _ = fields x :: _
    exact congrArg (List.cons (fields x)) (ih d.flip)
theorem equal_of_chain (xs : List (Seg P)) (d : Dir)
    (ha : xs.IsChain (fun a b => a.dir ≠ b.dir))
    (hh : ∀ a ∈ xs.head?, a.dir = d) :
    (parseSegments.go d xs).val.items = xs := by
  induction xs generalizing d with
  | nil => rfl
  | cons a rest ih =>
    have had := hh a (by simp)
    have hn : ∀ b ∈ rest.head?, b.dir = d.flip := by
      cases rest with
      | nil => simp
      | cons b bs =>
        simp only [List.head?_cons, Option.mem_some_iff]
        have hne := (List.isChain_cons_cons.mp ha).1
        rw [had] at hne
        cases hd : d <;> cases hb : b.dir <;> simp_all [Dir.flip]
    have tail := ih d.flip ha.tail hn
    change { a with dir := d } :: (parseSegments.go d.flip rest).val.items = a :: rest
    rw [tail]
    cases a
    dsimp only at had
    subst had
    rfl
end Audit6
