import ChanTest.Table2474Input
import ChanTest.ComboExtremaWitness
open Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Order
open FM33.Table2474 FM33.Absorb FM33.Combo
namespace AuditWindows

def gapAtTurn (d : Dir) (l : FeatureElem Int) (tip : Int) (i : Nat)
    (u : List (FeatureElem Int)) : List (Pen Int) → Option (Int × Int × Bool)
  | [] => none
  | p :: ps =>
    let v := if p.dir ≠ d then pushFeature d (FM33.elem p i) u else u
    match v.reverse with
    | m :: r :: _ =>
      if (if d = .up then m.range.strictDown r.range else m.range.strictUp r.range) then
        some (m.range.lo, m.range.hi, decide (hasFeatureGap l m))
      else if advances d tip p.stop.pivot.extreme then none else gapAtTurn d l tip (i+1) v ps
    | _ => if advances d tip p.stop.pivot.extreme then none else gapAtTurn d l tip (i+1) v ps

def probe (d : Dir) (pre after : List (Pen Int)) :
    Option ((Int × Int) × (Int × Int) × Bool × Option (Int × Int × Bool)) := do
  let l ← (stdFeatureSeq d (featureSeq d pre)).getLast?
  let f :: s :: t :: rest := after | none
  if f.dir = d || s.dir ≠ d || t.dir = d || !decide (overlapsList f.range [s.range,t.range]) then none
  else if !advances d (FM33.near d l.range) f.start.pivot.extreme then none
  else
    let m := FM33.elem f pre.length
    some ((l.range.lo,l.range.hi),(f.range.lo,f.range.hi),decide (hasFeatureGap l m),
      gapAtTurn d l f.start.pivot.extreme (pre.length+1) [m] (s::t::rest))

def across (ps : List (Pen Int)) : Nat → List (Bool × Bool)
  | 0 => []
  | f+1 => Id.run do
    let mut out := []
    for pre in ps.inits do
      if let some a := pre.head? then
        for n in sizes pre.length do
          if let some (_,_,old,some (_,_,newV)) := probe a.dir (pre.take n) (pre.drop n) then
            out := (old,newV)::out
    let some w := winner81 0 0 ps | return out
    let k := w.row.confirmIdx.getD 0
    return out ++ across (FM33.Absorb.B.reduceB w.cut w.row.seg.endedBy k (ps.drop (w.size+1))).1 f

def observe79 : IO Unit := do
  for (name,dir,xs,_) in allCases.take 5 do
    let ps := FM33.Eval.fromDir dir xs
    let tested := across ps ps.length
    IO.println s!"{name} 分界3 (12,34,原始缺口,并入中心及缺口) {repr (probe dir (ps.take 3) (ps.drop 3))}；有效窗口 {tested.length}，两法有别 {(tested.filter fun (a,b) => a != b).length}"
  for xs in [[0,2,1,4,2,3,1,5,0,2,1,3],[4,2,3,1,5,2,3,2,4,1,2,0]] do
    let ps := FM33.Eval.pens xs
    IO.println s!"测试见证 {xs}: {repr ((runC7 ps 0).map fun (a,b,k) => (a,b,k.isSome))}"
end AuditWindows
#eval AuditWindows.observe79
