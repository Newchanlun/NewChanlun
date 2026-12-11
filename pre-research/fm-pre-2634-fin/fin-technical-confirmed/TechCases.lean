module
public import TechFrame
namespace FinTechnical.Cases
open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level Chan.Defs.Base Chan.Defs.Dynamics
open Chan.Defs.Signal
@[expose] public section

def line (a b : ℚ) (n : Nat) := (List.range n).map fun i => a+(b-a)*i/n
def leg (a b : ℚ) :=
  let δ : ℚ := if a<b then 1/16 else -1/16
  line a (b-2*δ) 4 ++ line (b-2*δ) (b-3*δ) 4 ++ line (b-3*δ) b 4

/-- 原料是逐拍点 K；控制价只供生成，不是段表。 -/
def controls : List ℚ := [150,160,151,158,148,149,128,130,116,123,100]
def quotes := [151] ++ line 151 150 3 ++ (controls.zip controls.tail).flatMap (fun (a,b) => leg a b) ++ [100,100+1/16]

/-- FM33 内部极值例的笔端形状，均匀插值送原 K 管线。 -/
def innerControls : List ℚ := [9,5,8,4,12,5,9,7,11,4,6,1,5,2,7,3,8]
def inside := [8] ++ (innerControls.zip innerControls.tail).flatMap (fun (a,b) => line a b 4) ++ [8,7]
def segRow (z : Segment ℚ) :=
  let s := z.toSeg
  let term := match z.endedBy with | none => "open" | some .noGap => "noGap" | some .secondFractal => "secondFractal"
  (z.firstPen,3+z.more.length,term,s.source.first,s.source.last,s.entry,s.exit,s.range.lo,s.range.hi)
def fromRaw (h : List ℚ) := ((pensOf (barsOf h)).length,(traceOf (barsOf h)).map segRow)

structure Bill where
  marks : List Nat
  opened : Option Nat
  zones : List (Nat × Nat × ℚ × ℚ × ℚ × ℚ)
  trendSide : Bool
  b : Nat × Nat × ℚ × ℚ
  c : Nat × Nat × ℚ × ℚ
  gates : Bool × Bool × Bool × Bool
  deriving Repr, DecidableEq

def bill (h : List ℚ) (since : Nat) (side : Dir) : Option Bill :=
  match frame? h with
  | none => none
  | some f => do
    let zs := DivGeometry.sameScope f.stage since h.length
    let z::p::_ := zs.reverse | none
    let j ← f.opened
    let c ← DivGeometry.span? ((f.stage.steps[z.stop]?.map (·.source.first)).getD j) (h.length-1)
    let w ← DivGeometry.trendWindowOfDecomp? f.stage p z c
    let b := w.earlier
    let now ← h.getLast?
    return ⟨f.stage.marks,f.opened,zs.map (fun a => (a.start,a.stop,a.core.lo,a.core.hi,a.zZone.hull.lo,a.zZone.hull.hi)),
      DivGeometry.trendSide side zs,(b.first,b.last,← h[b.first]?,← h[b.last]?),
      (c.first,c.last,← h[c.first]?,← h[c.last]?),
      (DivGeometry.progresses h b side,DivGeometry.progresses h c side,ahead side now (edge side z.core),
      (DivGeometry.trendWindow? f since side).isSome)⟩

end
end FinTechnical.Cases
