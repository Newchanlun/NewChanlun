import Chan.Defs.Base.Segment
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
variable {P : Type u} [LinearOrder P]
namespace Independent2500
def keep (s : Seg P) := (s.entry,s.exit,s.range,s.source)
example (s : Segment P) : s.toSeg.entry = s.a.start.pivot.extreme ∧
    s.toSeg.exit = ((s.c::s.more).getLast (by simp)).stop.pivot.extreme := ⟨rfl,rfl⟩
theorem go_keep (d : Dir) (xs : List (Seg P)) :
    ((parseSegments.go d xs).1.items.map keep) = xs.map keep := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih =>
    change keep {x with dir := d} :: ((parseSegments.go d.flip xs).1.items.map keep) = keep x :: xs.map keep
    rw [ih]; rfl
theorem parse_keep (cfg : SegRuleConfig) (xs : List (Pen P)) (i : Nat) :
    (parseSegments cfg xs i).items.map keep = ((segmentTrace cfg xs i).map Segment.toSeg).map keep := by
  unfold parseSegments
  cases hs : (segmentTrace cfg xs i).map Segment.toSeg with
  | nil => rfl
  | cons s ss => exact go_keep s.dir (s::ss)
end Independent2500
