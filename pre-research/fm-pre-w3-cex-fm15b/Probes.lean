module

public import Chan.Defs.Alt.Zigzag
public import Chan.Defs.Order.IntervalAlg
public import Chan.Proofs.SymmetryBasics

@[expose] public section

namespace Chan.Proofs.AltBasics

open Chan.Defs.Order Chan.Defs.Path Chan.Defs.Alt Chan.Proofs.SymmetryBasics

universe u v w
variable {P : Type u} {Q : Type v} {R : Type w} [LinearOrder P] [LinearOrder Q] [LinearOrder R]

/-! ## 辅助定义 -/

/-- 只改来源跨度，其余字段不动。 -/
def Seg.withSource (s : Seg P) (sp : Span) : Seg P :=
  ⟨s.dir, s.range, sp, s.entry, s.exit, s.entryInside, s.exitInside⟩

/-! ## 方向与来源跨度 -/

set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

example  (d : Dir) : d.flip.flip = d  := by
  first
  | (rfl; done)
  | trace "未关 1 rfl"; sorry

example  (d : Dir) : d.flip.flip = d  := by
  first
  | (decide; done)
  | trace "未关 1 decide"; sorry

example  (d : Dir) : d.flip.flip = d  := by
  first
  | (simp; done)
  | trace "未关 1 simp"; sorry

example  (d : Dir) : d.flip.flip = d  := by
  first
  | (omega; done)
  | trace "未关 1 omega"; sorry

example  (d : Dir) : d.flip.flip = d  := by
  first
  | (grind; done)
  | trace "未关 1 grind"; sorry

example  (d : Dir) : d.flip.flip = d  := by
  first
  | (aesop; done)
  | trace "未关 1 aesop"; sorry

example  (d : Dir) : d.flip ≠ d  := by
  first
  | (rfl; done)
  | trace "未关 2 rfl"; sorry

example  (d : Dir) : d.flip ≠ d  := by
  first
  | (decide; done)
  | trace "未关 2 decide"; sorry

example  (d : Dir) : d.flip ≠ d  := by
  first
  | (simp; done)
  | trace "未关 2 simp"; sorry

example  (d : Dir) : d.flip ≠ d  := by
  first
  | (omega; done)
  | trace "未关 2 omega"; sorry

example  (d : Dir) : d.flip ≠ d  := by
  first
  | (grind; done)
  | trace "未关 2 grind"; sorry

example  (d : Dir) : d.flip ≠ d  := by
  first
  | (aesop; done)
  | trace "未关 2 aesop"; sorry

example  (a b : Dir) : a ≠ b ↔ a = b.flip  := by
  first
  | (rfl; done)
  | trace "未关 3 rfl"; sorry

example  (a b : Dir) : a ≠ b ↔ a = b.flip  := by
  first
  | (decide; done)
  | trace "未关 3 decide"; sorry

example  (a b : Dir) : a ≠ b ↔ a = b.flip  := by
  first
  | (simp; done)
  | trace "未关 3 simp"; sorry

example  (a b : Dir) : a ≠ b ↔ a = b.flip  := by
  first
  | (omega; done)
  | trace "未关 3 omega"; sorry

example  (a b : Dir) : a ≠ b ↔ a = b.flip  := by
  first
  | (grind; done)
  | trace "未关 3 grind"; sorry

example  (a b : Dir) : a ≠ b ↔ a = b.flip  := by
  first
  | (aesop; done)
  | trace "未关 3 aesop"; sorry

example  (a b : Span) : a.join b = b.join a  := by
  first
  | (rfl; done)
  | trace "未关 4 rfl"; sorry

example  (a b : Span) : a.join b = b.join a  := by
  first
  | (decide; done)
  | trace "未关 4 decide"; sorry

example  (a b : Span) : a.join b = b.join a  := by
  first
  | (simp; done)
  | trace "未关 4 simp"; sorry

example  (a b : Span) : a.join b = b.join a  := by
  first
  | (omega; done)
  | trace "未关 4 omega"; sorry

example  (a b : Span) : a.join b = b.join a  := by
  first
  | (grind; done)
  | trace "未关 4 grind"; sorry

example  (a b : Span) : a.join b = b.join a  := by
  first
  | (aesop; done)
  | trace "未关 4 aesop"; sorry

example  (a : Span) : a.join a = a  := by
  first
  | (rfl; done)
  | trace "未关 5 rfl"; sorry

example  (a : Span) : a.join a = a  := by
  first
  | (decide; done)
  | trace "未关 5 decide"; sorry

example  (a : Span) : a.join a = a  := by
  first
  | (simp; done)
  | trace "未关 5 simp"; sorry

example  (a : Span) : a.join a = a  := by
  first
  | (omega; done)
  | trace "未关 5 omega"; sorry

example  (a : Span) : a.join a = a  := by
  first
  | (grind; done)
  | trace "未关 5 grind"; sorry

example  (a : Span) : a.join a = a  := by
  first
  | (aesop; done)
  | trace "未关 5 aesop"; sorry

example  (a b : Span) :
    (a.join b).first ≤ a.first ∧ a.last ≤ (a.join b).last ∧
      (a.join b).first ≤ b.first ∧ b.last ≤ (a.join b).last  := by
  first
  | (rfl; done)
  | trace "未关 6 rfl"; sorry

example  (a b : Span) :
    (a.join b).first ≤ a.first ∧ a.last ≤ (a.join b).last ∧
      (a.join b).first ≤ b.first ∧ b.last ≤ (a.join b).last  := by
  first
  | (decide; done)
  | trace "未关 6 decide"; sorry

example  (a b : Span) :
    (a.join b).first ≤ a.first ∧ a.last ≤ (a.join b).last ∧
      (a.join b).first ≤ b.first ∧ b.last ≤ (a.join b).last  := by
  first
  | (simp; done)
  | trace "未关 6 simp"; sorry

example  (a b : Span) :
    (a.join b).first ≤ a.first ∧ a.last ≤ (a.join b).last ∧
      (a.join b).first ≤ b.first ∧ b.last ≤ (a.join b).last  := by
  first
  | (omega; done)
  | trace "未关 6 omega"; sorry

example  (a b : Span) :
    (a.join b).first ≤ a.first ∧ a.last ≤ (a.join b).last ∧
      (a.join b).first ≤ b.first ∧ b.last ≤ (a.join b).last  := by
  first
  | (grind; done)
  | trace "未关 6 grind"; sorry

example  (a b : Span) :
    (a.join b).first ≤ a.first ∧ a.last ≤ (a.join b).last ∧
      (a.join b).first ≤ b.first ∧ b.last ≤ (a.join b).last  := by
  first
  | (aesop; done)
  | trace "未关 6 aesop"; sorry

example  (s : Seg P) : Seg.mapEmb embUndual (dualSeg (dualSeg s)) = s  := by
  first
  | (rfl; done)
  | trace "未关 7 rfl"; sorry

example  (s : Seg P) : Seg.mapEmb embUndual (dualSeg (dualSeg s)) = s  := by
  first
  | (decide; done)
  | trace "未关 7 decide"; sorry

example  (s : Seg P) : Seg.mapEmb embUndual (dualSeg (dualSeg s)) = s  := by
  first
  | (simp; done)
  | trace "未关 7 simp"; sorry

example  (s : Seg P) : Seg.mapEmb embUndual (dualSeg (dualSeg s)) = s  := by
  first
  | (omega; done)
  | trace "未关 7 omega"; sorry

example  (s : Seg P) : Seg.mapEmb embUndual (dualSeg (dualSeg s)) = s  := by
  first
  | (grind; done)
  | trace "未关 7 grind"; sorry

example  (s : Seg P) : Seg.mapEmb embUndual (dualSeg (dualSeg s)) = s  := by
  first
  | (aesop; done)
  | trace "未关 7 aesop"; sorry

example  (s : Seg P) :
    (dualSeg s).priceDir? = s.priceDir?.map Dir.flip  := by
  first
  | (rfl; done)
  | trace "未关 8 rfl"; sorry

example  (s : Seg P) :
    (dualSeg s).priceDir? = s.priceDir?.map Dir.flip  := by
  first
  | (decide; done)
  | trace "未关 8 decide"; sorry

example  (s : Seg P) :
    (dualSeg s).priceDir? = s.priceDir?.map Dir.flip  := by
  first
  | (simp; done)
  | trace "未关 8 simp"; sorry

example  (s : Seg P) :
    (dualSeg s).priceDir? = s.priceDir?.map Dir.flip  := by
  first
  | (omega; done)
  | trace "未关 8 omega"; sorry

example  (s : Seg P) :
    (dualSeg s).priceDir? = s.priceDir?.map Dir.flip  := by
  first
  | (grind; done)
  | trace "未关 8 grind"; sorry

example  (s : Seg P) :
    (dualSeg s).priceDir? = s.priceDir?.map Dir.flip  := by
  first
  | (aesop; done)
  | trace "未关 8 aesop"; sorry

example  (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).priceDir? = s.priceDir?  := by
  first
  | (rfl; done)
  | trace "未关 9 rfl"; sorry

example  (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).priceDir? = s.priceDir?  := by
  first
  | (decide; done)
  | trace "未关 9 decide"; sorry

example  (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).priceDir? = s.priceDir?  := by
  first
  | (simp; done)
  | trace "未关 9 simp"; sorry

example  (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).priceDir? = s.priceDir?  := by
  first
  | (omega; done)
  | trace "未关 9 omega"; sorry

example  (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).priceDir? = s.priceDir?  := by
  first
  | (grind; done)
  | trace "未关 9 grind"; sorry

example  (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).priceDir? = s.priceDir?  := by
  first
  | (aesop; done)
  | trace "未关 9 aesop"; sorry

example  (s : Seg P) : Seg.mapEmb embId s = s  := by
  first
  | (rfl; done)
  | trace "未关 10 rfl"; sorry

example  (s : Seg P) : Seg.mapEmb embId s = s  := by
  first
  | (decide; done)
  | trace "未关 10 decide"; sorry

example  (s : Seg P) : Seg.mapEmb embId s = s  := by
  first
  | (simp; done)
  | trace "未关 10 simp"; sorry

example  (s : Seg P) : Seg.mapEmb embId s = s  := by
  first
  | (omega; done)
  | trace "未关 10 omega"; sorry

example  (s : Seg P) : Seg.mapEmb embId s = s  := by
  first
  | (grind; done)
  | trace "未关 10 grind"; sorry

example  (s : Seg P) : Seg.mapEmb embId s = s  := by
  first
  | (aesop; done)
  | trace "未关 10 aesop"; sorry

example  (g : OrderEmb Q R) (f : OrderEmb P Q) (s : Seg P) :
    Seg.mapEmb (embComp g f) s = Seg.mapEmb g (Seg.mapEmb f s)  := by
  first
  | (rfl; done)
  | trace "未关 11 rfl"; sorry

example  (g : OrderEmb Q R) (f : OrderEmb P Q) (s : Seg P) :
    Seg.mapEmb (embComp g f) s = Seg.mapEmb g (Seg.mapEmb f s)  := by
  first
  | (decide; done)
  | trace "未关 11 decide"; sorry

example  (g : OrderEmb Q R) (f : OrderEmb P Q) (s : Seg P) :
    Seg.mapEmb (embComp g f) s = Seg.mapEmb g (Seg.mapEmb f s)  := by
  first
  | (simp; done)
  | trace "未关 11 simp"; sorry

example  (g : OrderEmb Q R) (f : OrderEmb P Q) (s : Seg P) :
    Seg.mapEmb (embComp g f) s = Seg.mapEmb g (Seg.mapEmb f s)  := by
  first
  | (omega; done)
  | trace "未关 11 omega"; sorry

example  (g : OrderEmb Q R) (f : OrderEmb P Q) (s : Seg P) :
    Seg.mapEmb (embComp g f) s = Seg.mapEmb g (Seg.mapEmb f s)  := by
  first
  | (grind; done)
  | trace "未关 11 grind"; sorry

example  (g : OrderEmb Q R) (f : OrderEmb P Q) (s : Seg P) :
    Seg.mapEmb (embComp g f) s = Seg.mapEmb g (Seg.mapEmb f s)  := by
  first
  | (aesop; done)
  | trace "未关 11 aesop"; sorry

example  (f : OrderEmb P Q) (s : Seg P) :
    dualSeg (Seg.mapEmb f s) = Seg.mapEmb (embDual f) (dualSeg s)  := by
  first
  | (rfl; done)
  | trace "未关 12 rfl"; sorry

example  (f : OrderEmb P Q) (s : Seg P) :
    dualSeg (Seg.mapEmb f s) = Seg.mapEmb (embDual f) (dualSeg s)  := by
  first
  | (decide; done)
  | trace "未关 12 decide"; sorry

example  (f : OrderEmb P Q) (s : Seg P) :
    dualSeg (Seg.mapEmb f s) = Seg.mapEmb (embDual f) (dualSeg s)  := by
  first
  | (simp; done)
  | trace "未关 12 simp"; sorry

example  (f : OrderEmb P Q) (s : Seg P) :
    dualSeg (Seg.mapEmb f s) = Seg.mapEmb (embDual f) (dualSeg s)  := by
  first
  | (omega; done)
  | trace "未关 12 omega"; sorry

example  (f : OrderEmb P Q) (s : Seg P) :
    dualSeg (Seg.mapEmb f s) = Seg.mapEmb (embDual f) (dualSeg s)  := by
  first
  | (grind; done)
  | trace "未关 12 grind"; sorry

example  (f : OrderEmb P Q) (s : Seg P) :
    dualSeg (Seg.mapEmb f s) = Seg.mapEmb (embDual f) (dualSeg s)  := by
  first
  | (aesop; done)
  | trace "未关 12 aesop"; sorry

example  (s : Seg P) :
    (dualSeg s).zigStart = OrderDual.toDual s.zigStart  := by
  first
  | (rfl; done)
  | trace "未关 13 rfl"; sorry

example  (s : Seg P) :
    (dualSeg s).zigStart = OrderDual.toDual s.zigStart  := by
  first
  | (decide; done)
  | trace "未关 13 decide"; sorry

example  (s : Seg P) :
    (dualSeg s).zigStart = OrderDual.toDual s.zigStart  := by
  first
  | (simp; done)
  | trace "未关 13 simp"; sorry

example  (s : Seg P) :
    (dualSeg s).zigStart = OrderDual.toDual s.zigStart  := by
  first
  | (omega; done)
  | trace "未关 13 omega"; sorry

example  (s : Seg P) :
    (dualSeg s).zigStart = OrderDual.toDual s.zigStart  := by
  first
  | (grind; done)
  | trace "未关 13 grind"; sorry

example  (s : Seg P) :
    (dualSeg s).zigStart = OrderDual.toDual s.zigStart  := by
  first
  | (aesop; done)
  | trace "未关 13 aesop"; sorry

example  (s : Seg P) :
    (dualSeg s).zigEnd = OrderDual.toDual s.zigEnd  := by
  first
  | (rfl; done)
  | trace "未关 14 rfl"; sorry

example  (s : Seg P) :
    (dualSeg s).zigEnd = OrderDual.toDual s.zigEnd  := by
  first
  | (decide; done)
  | trace "未关 14 decide"; sorry

example  (s : Seg P) :
    (dualSeg s).zigEnd = OrderDual.toDual s.zigEnd  := by
  first
  | (simp; done)
  | trace "未关 14 simp"; sorry

example  (s : Seg P) :
    (dualSeg s).zigEnd = OrderDual.toDual s.zigEnd  := by
  first
  | (omega; done)
  | trace "未关 14 omega"; sorry

example  (s : Seg P) :
    (dualSeg s).zigEnd = OrderDual.toDual s.zigEnd  := by
  first
  | (grind; done)
  | trace "未关 14 grind"; sorry

example  (s : Seg P) :
    (dualSeg s).zigEnd = OrderDual.toDual s.zigEnd  := by
  first
  | (aesop; done)
  | trace "未关 14 aesop"; sorry

example  (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).zigStart = f.apply s.zigStart  := by
  first
  | (rfl; done)
  | trace "未关 15 rfl"; sorry

example  (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).zigStart = f.apply s.zigStart  := by
  first
  | (decide; done)
  | trace "未关 15 decide"; sorry

example  (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).zigStart = f.apply s.zigStart  := by
  first
  | (simp; done)
  | trace "未关 15 simp"; sorry

example  (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).zigStart = f.apply s.zigStart  := by
  first
  | (omega; done)
  | trace "未关 15 omega"; sorry

example  (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).zigStart = f.apply s.zigStart  := by
  first
  | (grind; done)
  | trace "未关 15 grind"; sorry

example  (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).zigStart = f.apply s.zigStart  := by
  first
  | (aesop; done)
  | trace "未关 15 aesop"; sorry

example  (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).zigEnd = f.apply s.zigEnd  := by
  first
  | (rfl; done)
  | trace "未关 16 rfl"; sorry

example  (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).zigEnd = f.apply s.zigEnd  := by
  first
  | (decide; done)
  | trace "未关 16 decide"; sorry

example  (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).zigEnd = f.apply s.zigEnd  := by
  first
  | (simp; done)
  | trace "未关 16 simp"; sorry

example  (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).zigEnd = f.apply s.zigEnd  := by
  first
  | (omega; done)
  | trace "未关 16 omega"; sorry

example  (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).zigEnd = f.apply s.zigEnd  := by
  first
  | (grind; done)
  | trace "未关 16 grind"; sorry

example  (f : OrderEmb P Q) (s : Seg P) :
    (Seg.mapEmb f s).zigEnd = f.apply s.zigEnd  := by
  first
  | (aesop; done)
  | trace "未关 16 aesop"; sorry

example  {a b : AltSeq P} (h : a.items = b.items) : a = b  := by
  first
  | (rfl; done)
  | trace "未关 17 rfl"; sorry

example  {a b : AltSeq P} (h : a.items = b.items) : a = b  := by
  first
  | (decide; done)
  | trace "未关 17 decide"; sorry

example  {a b : AltSeq P} (h : a.items = b.items) : a = b  := by
  first
  | (simp; done)
  | trace "未关 17 simp"; sorry

example  {a b : AltSeq P} (h : a.items = b.items) : a = b  := by
  first
  | (omega; done)
  | trace "未关 17 omega"; sorry

example  {a b : AltSeq P} (h : a.items = b.items) : a = b  := by
  first
  | (grind; done)
  | trace "未关 17 grind"; sorry

example  {a b : AltSeq P} (h : a.items = b.items) : a = b  := by
  first
  | (aesop; done)
  | trace "未关 17 aesop"; sorry

example  (s : AltSeq P) :
    (dualAltSeq s).items.length = s.items.length  := by
  first
  | (rfl; done)
  | trace "未关 18 rfl"; sorry

example  (s : AltSeq P) :
    (dualAltSeq s).items.length = s.items.length  := by
  first
  | (decide; done)
  | trace "未关 18 decide"; sorry

example  (s : AltSeq P) :
    (dualAltSeq s).items.length = s.items.length  := by
  first
  | (simp; done)
  | trace "未关 18 simp"; sorry

example  (s : AltSeq P) :
    (dualAltSeq s).items.length = s.items.length  := by
  first
  | (omega; done)
  | trace "未关 18 omega"; sorry

example  (s : AltSeq P) :
    (dualAltSeq s).items.length = s.items.length  := by
  first
  | (grind; done)
  | trace "未关 18 grind"; sorry

example  (s : AltSeq P) :
    (dualAltSeq s).items.length = s.items.length  := by
  first
  | (aesop; done)
  | trace "未关 18 aesop"; sorry

example  (f : OrderEmb P Q) (s : AltSeq P) :
    (AltSeq.mapEmb f s).items.length = s.items.length  := by
  first
  | (rfl; done)
  | trace "未关 19 rfl"; sorry

example  (f : OrderEmb P Q) (s : AltSeq P) :
    (AltSeq.mapEmb f s).items.length = s.items.length  := by
  first
  | (decide; done)
  | trace "未关 19 decide"; sorry

example  (f : OrderEmb P Q) (s : AltSeq P) :
    (AltSeq.mapEmb f s).items.length = s.items.length  := by
  first
  | (simp; done)
  | trace "未关 19 simp"; sorry

example  (f : OrderEmb P Q) (s : AltSeq P) :
    (AltSeq.mapEmb f s).items.length = s.items.length  := by
  first
  | (omega; done)
  | trace "未关 19 omega"; sorry

example  (f : OrderEmb P Q) (s : AltSeq P) :
    (AltSeq.mapEmb f s).items.length = s.items.length  := by
  first
  | (grind; done)
  | trace "未关 19 grind"; sorry

example  (f : OrderEmb P Q) (s : AltSeq P) :
    (AltSeq.mapEmb f s).items.length = s.items.length  := by
  first
  | (aesop; done)
  | trace "未关 19 aesop"; sorry

example  (s : AltSeq P) :
    AltSeq.mapEmb embUndual (dualAltSeq (dualAltSeq s)) = s  := by
  first
  | (rfl; done)
  | trace "未关 20 rfl"; sorry

example  (s : AltSeq P) :
    AltSeq.mapEmb embUndual (dualAltSeq (dualAltSeq s)) = s  := by
  first
  | (decide; done)
  | trace "未关 20 decide"; sorry

example  (s : AltSeq P) :
    AltSeq.mapEmb embUndual (dualAltSeq (dualAltSeq s)) = s  := by
  first
  | (simp; done)
  | trace "未关 20 simp"; sorry

example  (s : AltSeq P) :
    AltSeq.mapEmb embUndual (dualAltSeq (dualAltSeq s)) = s  := by
  first
  | (omega; done)
  | trace "未关 20 omega"; sorry

example  (s : AltSeq P) :
    AltSeq.mapEmb embUndual (dualAltSeq (dualAltSeq s)) = s  := by
  first
  | (grind; done)
  | trace "未关 20 grind"; sorry

example  (s : AltSeq P) :
    AltSeq.mapEmb embUndual (dualAltSeq (dualAltSeq s)) = s  := by
  first
  | (aesop; done)
  | trace "未关 20 aesop"; sorry

example  (f : OrderEmb P Q) (s : AltSeq P) :
    dualAltSeq (AltSeq.mapEmb f s) = AltSeq.mapEmb (embDual f) (dualAltSeq s)  := by
  first
  | (rfl; done)
  | trace "未关 21 rfl"; sorry

example  (f : OrderEmb P Q) (s : AltSeq P) :
    dualAltSeq (AltSeq.mapEmb f s) = AltSeq.mapEmb (embDual f) (dualAltSeq s)  := by
  first
  | (decide; done)
  | trace "未关 21 decide"; sorry

example  (f : OrderEmb P Q) (s : AltSeq P) :
    dualAltSeq (AltSeq.mapEmb f s) = AltSeq.mapEmb (embDual f) (dualAltSeq s)  := by
  first
  | (simp; done)
  | trace "未关 21 simp"; sorry

example  (f : OrderEmb P Q) (s : AltSeq P) :
    dualAltSeq (AltSeq.mapEmb f s) = AltSeq.mapEmb (embDual f) (dualAltSeq s)  := by
  first
  | (omega; done)
  | trace "未关 21 omega"; sorry

example  (f : OrderEmb P Q) (s : AltSeq P) :
    dualAltSeq (AltSeq.mapEmb f s) = AltSeq.mapEmb (embDual f) (dualAltSeq s)  := by
  first
  | (grind; done)
  | trace "未关 21 grind"; sorry

example  (f : OrderEmb P Q) (s : AltSeq P) :
    dualAltSeq (AltSeq.mapEmb f s) = AltSeq.mapEmb (embDual f) (dualAltSeq s)  := by
  first
  | (aesop; done)
  | trace "未关 21 aesop"; sorry

example  (s : AltSeq P) {i : Nat} {a b : Seg P}
    (ha : s.items[i]? = some a) (hb : s.items[i + 1]? = some b) : b.dir = a.dir.flip  := by
  first
  | (rfl; done)
  | trace "未关 22 rfl"; sorry

example  (s : AltSeq P) {i : Nat} {a b : Seg P}
    (ha : s.items[i]? = some a) (hb : s.items[i + 1]? = some b) : b.dir = a.dir.flip  := by
  first
  | (decide; done)
  | trace "未关 22 decide"; sorry

example  (s : AltSeq P) {i : Nat} {a b : Seg P}
    (ha : s.items[i]? = some a) (hb : s.items[i + 1]? = some b) : b.dir = a.dir.flip  := by
  first
  | (simp; done)
  | trace "未关 22 simp"; sorry

example  (s : AltSeq P) {i : Nat} {a b : Seg P}
    (ha : s.items[i]? = some a) (hb : s.items[i + 1]? = some b) : b.dir = a.dir.flip  := by
  first
  | (omega; done)
  | trace "未关 22 omega"; sorry

example  (s : AltSeq P) {i : Nat} {a b : Seg P}
    (ha : s.items[i]? = some a) (hb : s.items[i + 1]? = some b) : b.dir = a.dir.flip  := by
  first
  | (grind; done)
  | trace "未关 22 grind"; sorry

example  (s : AltSeq P) {i : Nat} {a b : Seg P}
    (ha : s.items[i]? = some a) (hb : s.items[i + 1]? = some b) : b.dir = a.dir.flip  := by
  first
  | (aesop; done)
  | trace "未关 22 aesop"; sorry

example  (s : AltSeq P) {i j : Nat} {a b : Seg P}
    (ha : s.items[i]? = some a) (hb : s.items[j]? = some b) :
    a.dir = b.dir ↔ i % 2 = j % 2  := by
  first
  | (rfl; done)
  | trace "未关 23 rfl"; sorry

example  (s : AltSeq P) {i j : Nat} {a b : Seg P}
    (ha : s.items[i]? = some a) (hb : s.items[j]? = some b) :
    a.dir = b.dir ↔ i % 2 = j % 2  := by
  first
  | (decide; done)
  | trace "未关 23 decide"; sorry

example  (s : AltSeq P) {i j : Nat} {a b : Seg P}
    (ha : s.items[i]? = some a) (hb : s.items[j]? = some b) :
    a.dir = b.dir ↔ i % 2 = j % 2  := by
  first
  | (simp; done)
  | trace "未关 23 simp"; sorry

example  (s : AltSeq P) {i j : Nat} {a b : Seg P}
    (ha : s.items[i]? = some a) (hb : s.items[j]? = some b) :
    a.dir = b.dir ↔ i % 2 = j % 2  := by
  first
  | (omega; done)
  | trace "未关 23 omega"; sorry

example  (s : AltSeq P) {i j : Nat} {a b : Seg P}
    (ha : s.items[i]? = some a) (hb : s.items[j]? = some b) :
    a.dir = b.dir ↔ i % 2 = j % 2  := by
  first
  | (grind; done)
  | trace "未关 23 grind"; sorry

example  (s : AltSeq P) {i j : Nat} {a b : Seg P}
    (ha : s.items[i]? = some a) (hb : s.items[j]? = some b) :
    a.dir = b.dir ↔ i % 2 = j % 2  := by
  first
  | (aesop; done)
  | trace "未关 23 aesop"; sorry

example  (s : Seg P) (sp : Span) : (Seg.withSource s sp).dir = s.dir  := by
  first
  | (rfl; done)
  | trace "未关 24 rfl"; sorry

example  (s : Seg P) (sp : Span) : (Seg.withSource s sp).dir = s.dir  := by
  first
  | (decide; done)
  | trace "未关 24 decide"; sorry

example  (s : Seg P) (sp : Span) : (Seg.withSource s sp).dir = s.dir  := by
  first
  | (simp; done)
  | trace "未关 24 simp"; sorry

example  (s : Seg P) (sp : Span) : (Seg.withSource s sp).dir = s.dir  := by
  first
  | (omega; done)
  | trace "未关 24 omega"; sorry

example  (s : Seg P) (sp : Span) : (Seg.withSource s sp).dir = s.dir  := by
  first
  | (grind; done)
  | trace "未关 24 grind"; sorry

example  (s : Seg P) (sp : Span) : (Seg.withSource s sp).dir = s.dir  := by
  first
  | (aesop; done)
  | trace "未关 24 aesop"; sorry

example  (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).range = s.range  := by
  first
  | (rfl; done)
  | trace "未关 25 rfl"; sorry

example  (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).range = s.range  := by
  first
  | (decide; done)
  | trace "未关 25 decide"; sorry

example  (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).range = s.range  := by
  first
  | (simp; done)
  | trace "未关 25 simp"; sorry

example  (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).range = s.range  := by
  first
  | (omega; done)
  | trace "未关 25 omega"; sorry

example  (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).range = s.range  := by
  first
  | (grind; done)
  | trace "未关 25 grind"; sorry

example  (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).range = s.range  := by
  first
  | (aesop; done)
  | trace "未关 25 aesop"; sorry

example  (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).priceDir? = s.priceDir?  := by
  first
  | (rfl; done)
  | trace "未关 26 rfl"; sorry

example  (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).priceDir? = s.priceDir?  := by
  first
  | (decide; done)
  | trace "未关 26 decide"; sorry

example  (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).priceDir? = s.priceDir?  := by
  first
  | (simp; done)
  | trace "未关 26 simp"; sorry

example  (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).priceDir? = s.priceDir?  := by
  first
  | (omega; done)
  | trace "未关 26 omega"; sorry

example  (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).priceDir? = s.priceDir?  := by
  first
  | (grind; done)
  | trace "未关 26 grind"; sorry

example  (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).priceDir? = s.priceDir?  := by
  first
  | (aesop; done)
  | trace "未关 26 aesop"; sorry

example  (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).zigStart = s.zigStart ∧ (Seg.withSource s sp).zigEnd = s.zigEnd  := by
  first
  | (rfl; done)
  | trace "未关 27 rfl"; sorry

example  (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).zigStart = s.zigStart ∧ (Seg.withSource s sp).zigEnd = s.zigEnd  := by
  first
  | (decide; done)
  | trace "未关 27 decide"; sorry

example  (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).zigStart = s.zigStart ∧ (Seg.withSource s sp).zigEnd = s.zigEnd  := by
  first
  | (simp; done)
  | trace "未关 27 simp"; sorry

example  (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).zigStart = s.zigStart ∧ (Seg.withSource s sp).zigEnd = s.zigEnd  := by
  first
  | (omega; done)
  | trace "未关 27 omega"; sorry

example  (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).zigStart = s.zigStart ∧ (Seg.withSource s sp).zigEnd = s.zigEnd  := by
  first
  | (grind; done)
  | trace "未关 27 grind"; sorry

example  (s : Seg P) (sp : Span) :
    (Seg.withSource s sp).zigStart = s.zigStart ∧ (Seg.withSource s sp).zigEnd = s.zigEnd  := by
  first
  | (aesop; done)
  | trace "未关 27 aesop"; sorry

example  (xs : List (Seg P)) (f : Seg P → Span)
    (h : xs.IsChain (fun a b => a.dir ≠ b.dir)) :
    (xs.map fun s => Seg.withSource s (f s)).IsChain (fun a b => a.dir ≠ b.dir)  := by
  first
  | (rfl; done)
  | trace "未关 28 rfl"; sorry

example  (xs : List (Seg P)) (f : Seg P → Span)
    (h : xs.IsChain (fun a b => a.dir ≠ b.dir)) :
    (xs.map fun s => Seg.withSource s (f s)).IsChain (fun a b => a.dir ≠ b.dir)  := by
  first
  | (decide; done)
  | trace "未关 28 decide"; sorry

example  (xs : List (Seg P)) (f : Seg P → Span)
    (h : xs.IsChain (fun a b => a.dir ≠ b.dir)) :
    (xs.map fun s => Seg.withSource s (f s)).IsChain (fun a b => a.dir ≠ b.dir)  := by
  first
  | (simp; done)
  | trace "未关 28 simp"; sorry

example  (xs : List (Seg P)) (f : Seg P → Span)
    (h : xs.IsChain (fun a b => a.dir ≠ b.dir)) :
    (xs.map fun s => Seg.withSource s (f s)).IsChain (fun a b => a.dir ≠ b.dir)  := by
  first
  | (omega; done)
  | trace "未关 28 omega"; sorry

example  (xs : List (Seg P)) (f : Seg P → Span)
    (h : xs.IsChain (fun a b => a.dir ≠ b.dir)) :
    (xs.map fun s => Seg.withSource s (f s)).IsChain (fun a b => a.dir ≠ b.dir)  := by
  first
  | (grind; done)
  | trace "未关 28 grind"; sorry

example  (xs : List (Seg P)) (f : Seg P → Span)
    (h : xs.IsChain (fun a b => a.dir ≠ b.dir)) :
    (xs.map fun s => Seg.withSource s (f s)).IsChain (fun a b => a.dir ≠ b.dir)  := by
  first
  | (aesop; done)
  | trace "未关 28 aesop"; sorry

example  (xs : List (Seg P)) (f : Seg P → Span)
    (h : ∀ p ∈ xs.zip xs.tail, p.1.zigEnd = p.2.zigStart) :
    ∀ p ∈ (xs.map fun s => Seg.withSource s (f s)).zip
        (xs.map fun s => Seg.withSource s (f s)).tail, p.1.zigEnd = p.2.zigStart  := by
  first
  | (rfl; done)
  | trace "未关 29 rfl"; sorry

example  (xs : List (Seg P)) (f : Seg P → Span)
    (h : ∀ p ∈ xs.zip xs.tail, p.1.zigEnd = p.2.zigStart) :
    ∀ p ∈ (xs.map fun s => Seg.withSource s (f s)).zip
        (xs.map fun s => Seg.withSource s (f s)).tail, p.1.zigEnd = p.2.zigStart  := by
  first
  | (decide; done)
  | trace "未关 29 decide"; sorry

example  (xs : List (Seg P)) (f : Seg P → Span)
    (h : ∀ p ∈ xs.zip xs.tail, p.1.zigEnd = p.2.zigStart) :
    ∀ p ∈ (xs.map fun s => Seg.withSource s (f s)).zip
        (xs.map fun s => Seg.withSource s (f s)).tail, p.1.zigEnd = p.2.zigStart  := by
  first
  | (simp; done)
  | trace "未关 29 simp"; sorry

example  (xs : List (Seg P)) (f : Seg P → Span)
    (h : ∀ p ∈ xs.zip xs.tail, p.1.zigEnd = p.2.zigStart) :
    ∀ p ∈ (xs.map fun s => Seg.withSource s (f s)).zip
        (xs.map fun s => Seg.withSource s (f s)).tail, p.1.zigEnd = p.2.zigStart  := by
  first
  | (omega; done)
  | trace "未关 29 omega"; sorry

example  (xs : List (Seg P)) (f : Seg P → Span)
    (h : ∀ p ∈ xs.zip xs.tail, p.1.zigEnd = p.2.zigStart) :
    ∀ p ∈ (xs.map fun s => Seg.withSource s (f s)).zip
        (xs.map fun s => Seg.withSource s (f s)).tail, p.1.zigEnd = p.2.zigStart  := by
  first
  | (grind; done)
  | trace "未关 29 grind"; sorry

example  (xs : List (Seg P)) (f : Seg P → Span)
    (h : ∀ p ∈ xs.zip xs.tail, p.1.zigEnd = p.2.zigStart) :
    ∀ p ∈ (xs.map fun s => Seg.withSource s (f s)).zip
        (xs.map fun s => Seg.withSource s (f s)).tail, p.1.zigEnd = p.2.zigStart  := by
  first
  | (aesop; done)
  | trace "未关 29 aesop"; sorry

example  (s : Seg P) :
    s.range.lo ≤ s.zigStart ∧ s.zigStart ≤ s.range.hi  := by
  first
  | (rfl; done)
  | trace "未关 30 rfl"; sorry

example  (s : Seg P) :
    s.range.lo ≤ s.zigStart ∧ s.zigStart ≤ s.range.hi  := by
  first
  | (decide; done)
  | trace "未关 30 decide"; sorry

example  (s : Seg P) :
    s.range.lo ≤ s.zigStart ∧ s.zigStart ≤ s.range.hi  := by
  first
  | (simp; done)
  | trace "未关 30 simp"; sorry

example  (s : Seg P) :
    s.range.lo ≤ s.zigStart ∧ s.zigStart ≤ s.range.hi  := by
  first
  | (omega; done)
  | trace "未关 30 omega"; sorry

example  (s : Seg P) :
    s.range.lo ≤ s.zigStart ∧ s.zigStart ≤ s.range.hi  := by
  first
  | (grind; done)
  | trace "未关 30 grind"; sorry

example  (s : Seg P) :
    s.range.lo ≤ s.zigStart ∧ s.zigStart ≤ s.range.hi  := by
  first
  | (aesop; done)
  | trace "未关 30 aesop"; sorry

example  (s : Seg P) :
    s.range.lo ≤ s.zigEnd ∧ s.zigEnd ≤ s.range.hi  := by
  first
  | (rfl; done)
  | trace "未关 31 rfl"; sorry

example  (s : Seg P) :
    s.range.lo ≤ s.zigEnd ∧ s.zigEnd ≤ s.range.hi  := by
  first
  | (decide; done)
  | trace "未关 31 decide"; sorry

example  (s : Seg P) :
    s.range.lo ≤ s.zigEnd ∧ s.zigEnd ≤ s.range.hi  := by
  first
  | (simp; done)
  | trace "未关 31 simp"; sorry

example  (s : Seg P) :
    s.range.lo ≤ s.zigEnd ∧ s.zigEnd ≤ s.range.hi  := by
  first
  | (omega; done)
  | trace "未关 31 omega"; sorry

example  (s : Seg P) :
    s.range.lo ≤ s.zigEnd ∧ s.zigEnd ≤ s.range.hi  := by
  first
  | (grind; done)
  | trace "未关 31 grind"; sorry

example  (s : Seg P) :
    s.range.lo ≤ s.zigEnd ∧ s.zigEnd ≤ s.range.hi  := by
  first
  | (aesop; done)
  | trace "未关 31 aesop"; sorry

example  (z : Zigzag P) {i : Nat} {a b : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b) :
    overlaps a.range b.range  := by
  first
  | (rfl; done)
  | trace "未关 32 rfl"; sorry

example  (z : Zigzag P) {i : Nat} {a b : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b) :
    overlaps a.range b.range  := by
  first
  | (decide; done)
  | trace "未关 32 decide"; sorry

example  (z : Zigzag P) {i : Nat} {a b : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b) :
    overlaps a.range b.range  := by
  first
  | (simp; done)
  | trace "未关 32 simp"; sorry

example  (z : Zigzag P) {i : Nat} {a b : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b) :
    overlaps a.range b.range  := by
  first
  | (omega; done)
  | trace "未关 32 omega"; sorry

example  (z : Zigzag P) {i : Nat} {a b : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b) :
    overlaps a.range b.range  := by
  first
  | (grind; done)
  | trace "未关 32 grind"; sorry

example  (z : Zigzag P) {i : Nat} {a b : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b) :
    overlaps a.range b.range  := by
  first
  | (aesop; done)
  | trace "未关 32 aesop"; sorry

example  (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) :
    max (max a.range.lo b.range.lo) c.range.lo = max a.range.lo c.range.lo ∧
      min (min a.range.hi b.range.hi) c.range.hi = min a.range.hi c.range.hi  := by
  first
  | (rfl; done)
  | trace "未关 33 rfl"; sorry

example  (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) :
    max (max a.range.lo b.range.lo) c.range.lo = max a.range.lo c.range.lo ∧
      min (min a.range.hi b.range.hi) c.range.hi = min a.range.hi c.range.hi  := by
  first
  | (decide; done)
  | trace "未关 33 decide"; sorry

example  (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) :
    max (max a.range.lo b.range.lo) c.range.lo = max a.range.lo c.range.lo ∧
      min (min a.range.hi b.range.hi) c.range.hi = min a.range.hi c.range.hi  := by
  first
  | (simp; done)
  | trace "未关 33 simp"; sorry

example  (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) :
    max (max a.range.lo b.range.lo) c.range.lo = max a.range.lo c.range.lo ∧
      min (min a.range.hi b.range.hi) c.range.hi = min a.range.hi c.range.hi  := by
  first
  | (omega; done)
  | trace "未关 33 omega"; sorry

example  (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) :
    max (max a.range.lo b.range.lo) c.range.lo = max a.range.lo c.range.lo ∧
      min (min a.range.hi b.range.hi) c.range.hi = min a.range.hi c.range.hi  := by
  first
  | (grind; done)
  | trace "未关 33 grind"; sorry

example  (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) :
    max (max a.range.lo b.range.lo) c.range.lo = max a.range.lo c.range.lo ∧
      min (min a.range.hi b.range.hi) c.range.hi = min a.range.hi c.range.hi  := by
  first
  | (aesop; done)
  | trace "未关 33 aesop"; sorry

example  (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) :
    overlapsList a.range [b.range, c.range] ↔ overlaps a.range c.range  := by
  first
  | (rfl; done)
  | trace "未关 34 rfl"; sorry

example  (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) :
    overlapsList a.range [b.range, c.range] ↔ overlaps a.range c.range  := by
  first
  | (decide; done)
  | trace "未关 34 decide"; sorry

example  (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) :
    overlapsList a.range [b.range, c.range] ↔ overlaps a.range c.range  := by
  first
  | (simp; done)
  | trace "未关 34 simp"; sorry

example  (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) :
    overlapsList a.range [b.range, c.range] ↔ overlaps a.range c.range  := by
  first
  | (omega; done)
  | trace "未关 34 omega"; sorry

example  (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) :
    overlapsList a.range [b.range, c.range] ↔ overlaps a.range c.range  := by
  first
  | (grind; done)
  | trace "未关 34 grind"; sorry

example  (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) :
    overlapsList a.range [b.range, c.range] ↔ overlaps a.range c.range  := by
  first
  | (aesop; done)
  | trace "未关 34 aesop"; sorry

example  (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) (hup : a.dir = .up) :
    overlapsList a.range [b.range, c.range] ↔ a.range.lo ≤ c.range.hi  := by
  first
  | (rfl; done)
  | trace "未关 35 rfl"; sorry

example  (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) (hup : a.dir = .up) :
    overlapsList a.range [b.range, c.range] ↔ a.range.lo ≤ c.range.hi  := by
  first
  | (decide; done)
  | trace "未关 35 decide"; sorry

example  (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) (hup : a.dir = .up) :
    overlapsList a.range [b.range, c.range] ↔ a.range.lo ≤ c.range.hi  := by
  first
  | (simp; done)
  | trace "未关 35 simp"; sorry

example  (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) (hup : a.dir = .up) :
    overlapsList a.range [b.range, c.range] ↔ a.range.lo ≤ c.range.hi  := by
  first
  | (omega; done)
  | trace "未关 35 omega"; sorry

example  (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) (hup : a.dir = .up) :
    overlapsList a.range [b.range, c.range] ↔ a.range.lo ≤ c.range.hi  := by
  first
  | (grind; done)
  | trace "未关 35 grind"; sorry

example  (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) (hup : a.dir = .up) :
    overlapsList a.range [b.range, c.range] ↔ a.range.lo ≤ c.range.hi  := by
  first
  | (aesop; done)
  | trace "未关 35 aesop"; sorry

example  (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) (hdown : a.dir = .down) :
    overlapsList a.range [b.range, c.range] ↔ c.range.lo ≤ a.range.hi  := by
  first
  | (rfl; done)
  | trace "未关 36 rfl"; sorry

example  (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) (hdown : a.dir = .down) :
    overlapsList a.range [b.range, c.range] ↔ c.range.lo ≤ a.range.hi  := by
  first
  | (decide; done)
  | trace "未关 36 decide"; sorry

example  (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) (hdown : a.dir = .down) :
    overlapsList a.range [b.range, c.range] ↔ c.range.lo ≤ a.range.hi  := by
  first
  | (simp; done)
  | trace "未关 36 simp"; sorry

example  (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) (hdown : a.dir = .down) :
    overlapsList a.range [b.range, c.range] ↔ c.range.lo ≤ a.range.hi  := by
  first
  | (omega; done)
  | trace "未关 36 omega"; sorry

example  (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) (hdown : a.dir = .down) :
    overlapsList a.range [b.range, c.range] ↔ c.range.lo ≤ a.range.hi  := by
  first
  | (grind; done)
  | trace "未关 36 grind"; sorry

example  (z : Zigzag P) {i : Nat} {a b c : Seg P}
    (ha : z.val.items[i]? = some a) (hb : z.val.items[i + 1]? = some b)
    (hc : z.val.items[i + 2]? = some c) (hdown : a.dir = .down) :
    overlapsList a.range [b.range, c.range] ↔ c.range.lo ≤ a.range.hi  := by
  first
  | (aesop; done)
  | trace "未关 36 aesop"; sorry

example  :
    ∃ s : AltSeq Nat, ∃ a b c : Seg Nat, s.items = [a, b, c] ∧ a.dir = .up ∧
      a.range.lo ≤ c.range.hi ∧ ¬ overlapsList a.range [b.range, c.range]  := by
  first
  | (rfl; done)
  | trace "未关 37 rfl"; sorry

example  :
    ∃ s : AltSeq Nat, ∃ a b c : Seg Nat, s.items = [a, b, c] ∧ a.dir = .up ∧
      a.range.lo ≤ c.range.hi ∧ ¬ overlapsList a.range [b.range, c.range]  := by
  first
  | (decide; done)
  | trace "未关 37 decide"; sorry

example  :
    ∃ s : AltSeq Nat, ∃ a b c : Seg Nat, s.items = [a, b, c] ∧ a.dir = .up ∧
      a.range.lo ≤ c.range.hi ∧ ¬ overlapsList a.range [b.range, c.range]  := by
  first
  | (simp; done)
  | trace "未关 37 simp"; sorry

example  :
    ∃ s : AltSeq Nat, ∃ a b c : Seg Nat, s.items = [a, b, c] ∧ a.dir = .up ∧
      a.range.lo ≤ c.range.hi ∧ ¬ overlapsList a.range [b.range, c.range]  := by
  first
  | (omega; done)
  | trace "未关 37 omega"; sorry

example  :
    ∃ s : AltSeq Nat, ∃ a b c : Seg Nat, s.items = [a, b, c] ∧ a.dir = .up ∧
      a.range.lo ≤ c.range.hi ∧ ¬ overlapsList a.range [b.range, c.range]  := by
  first
  | (grind; done)
  | trace "未关 37 grind"; sorry

example  :
    ∃ s : AltSeq Nat, ∃ a b c : Seg Nat, s.items = [a, b, c] ∧ a.dir = .up ∧
      a.range.lo ≤ c.range.hi ∧ ¬ overlapsList a.range [b.range, c.range]  := by
  first
  | (aesop; done)
  | trace "未关 37 aesop"; sorry
end Chan.Proofs.AltBasics
#check True
