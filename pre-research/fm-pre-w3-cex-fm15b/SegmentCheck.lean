import AuditBase
open Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Proofs.SymmetryBasics FM
namespace FM
def fixed : Counts := Id.run do
  let mut c := init
  for a in dirs do
    c := put c 1 (decide (a.flip.flip = a))
    c := put c 2 (decide (a.flip ≠ a))
    for b in dirs do c := put c 3 (decide (a ≠ b ↔ a = b.flip))
  for a in spans do
    c := put c 5 (decide (a.join a = a))
    for b in spans do
      c := put c 4 (decide (a.join b = b.join a))
      c := put c 6 (decide ((a.join b).first ≤ a.first ∧ a.last ≤ (a.join b).last ∧
        (a.join b).first ≤ b.first ∧ b.last ≤ (a.join b).last))
  return c
def segment (k : Nat) : Counts := Id.run do
  let mut c := init
  for d in dirs do
    for s in segs k d true do
      c := put c 7 (decide (Seg.mapEmb embUndual (dualSeg (dualSeg s)) = s))
      c := put c 8 (decide ((dualSeg s).priceDir? = s.priceDir?.map Dir.flip))
      c := put c 10 (decide (Seg.mapEmb embId s = s))
      c := put c 13 (decide ((dualSeg s).zigStart = OrderDual.toDual s.zigStart))
      c := put c 14 (decide ((dualSeg s).zigEnd = OrderDual.toDual s.zigEnd))
      for sp in spans do
        let t := withSource s sp
        c := put c 24 (decide (t.dir = s.dir))
        c := put c 25 (decide (t.range = s.range))
        c := put c 26 (decide (t.priceDir? = s.priceDir?))
        c := put c 27 (decide (t.zigStart = s.zigStart ∧ t.zigEnd = s.zigEnd))
      c := put c 30 (decide (s.range.lo ≤ s.zigStart ∧ s.zigStart ≤ s.range.hi))
      c := put c 31 (decide (s.range.lo ≤ s.zigEnd ∧ s.zigEnd ≤ s.range.hi))
  return c
def maps {k l : Nat} (fs : List (OrderEmb (Fin k) (Fin l))) : Counts := Id.run do
  let mut c := init
  for d in dirs do
    for s in segs k d true do
      for f in fs do
        let v := Seg.mapEmb f s
        c := put c 9 (decide (v.priceDir? = s.priceDir?))
        c := put c 12 (decide (dualSeg v = Seg.mapEmb (embDual f) (dualSeg s)))
        c := put c 15 (decide (v.zigStart = f.apply s.zigStart))
        c := put c 16 (decide (v.zigEnd = f.apply s.zigEnd))
  return c
def comps {k l m : Nat} (fs : List (OrderEmb (Fin k) (Fin l))) (gs : List (OrderEmb (Fin l) (Fin m))) : Counts := Id.run do
  let mut c := init
  for d in dirs do
    for s in segs k d true do
      for f in fs do
        for g in gs do
          c := put c 11 (decide (Seg.mapEmb (embComp g f) s = Seg.mapEmb g (Seg.mapEmb f s)))
  return c
end FM

