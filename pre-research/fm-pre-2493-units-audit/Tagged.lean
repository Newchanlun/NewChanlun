import ChanExplore.Units2493.WitnessEval
open Chan.Defs Chan.Defs.Alt Chan.Defs.Order Chan.Defs.Level
open ChanExplore.Units2493 ChanExplore.Units2493.Design1 ChanExplore.Units2493.Design2
open ChanExplore.Units2493.ShapeAndRelation ChanExplore.Units2493.WitnessEval
namespace UnitsAudit.Tags
inductive Gate where | overlap | two | three | outer deriving DecidableEq
def accepts (g : Gate) (ks : List UnitKind) : Bool :=
  match ks with
  | [a,b,c] =>
    match g with
    | .overlap => true
    | .two => (ks.filter (· == .center)).length ≥ 2
    | .three => ks.all (· == .center)
    | .outer => a == .center && c == .center && (b == .conn || b == .center)
  | _ => false
def windows (g : Gate) (es : List UnitEdge) (ys : List (Seg Nat)) : List (Nat × Nat × Nat) :=
  (List.range (ys.length - 2)).filterMap fun i => do
    if !accepts g ((es.extract i (i+3)).map UnitEdge.kind) then none else
      let z ← Chan.Defs.Center.window? ys i (i+3)
      return (i,z.core.lo,z.core.hi)
def inputs : List (String × AltSeq Nat) := [
 ("dExpOnly7",dExpOnly7),("dPath2FailGe9",dPath2FailGe9),("exp9Doctrine",exp9Doctrine),
 ("exp10Strict",exp10Strict),("lead1Witness",lead1Witness),("lead1Closed6",lead1Closed6),
 ("twoConnZigzag10",twoConnZigzag10),("lead2RevAlt5",lead2RevAlt5),("lead2ClosedAlt7",lead2ClosedAlt7),
 ("k6Pure9",k6Pure9),("k6LastFail9",k6LastFail9),("notJoined6",notJoined6),
 ("d1BadShape5",d1BadShape5),("d2BadShape6",d2BadShape6),("d1NoCapNonAlt6",d1NoCapNonAlt6),
 ("d1NoCapMergeDiverge9",d1NoCapMergeDiverge9),("noCenter3Base",noCenter3Base)]
def rules : List (String × Bool × UnitRule.{0}) := [
 ("一同",false,d1SameLevelRule 0 d1CarryRule),("一九",false,d1CarryRule),("一无",false,d1NoCapRule),
 ("二同",true,d2SameLevelRule 0 d2CarryRule),("二九",true,d2CarryRule),("二无",true,d2NoCapRule)]
def br (e : UnitEdge) := s!"{e.start}:{e.stop}:{if e.kind == .center then "C" else "L"}"
def sr (s : Seg Nat) := s!"{s.range.lo}:{s.range.hi}:{if s.dir == .up then "↑" else "↓"}"
def csv {α} (fmt : α → String) (xs : List α) := String.intercalate "," (xs.map fmt)
def wr (p : Nat × Nat × Nat) := s!"{p.1}:{p.2.1}:{p.2.2}"
def run : IO Unit := do
  for (nm,a) in inputs do
    let m := evalMainTriple a
    IO.println (String.intercalate "|" [nm,"主",csv toString m.1,csv toString m.2.1,csv toString m.2.2])
    for (nr,two,r) in rules do
      let tower := if two then evalUnitTowerD2 r a else evalUnitTowerD1 r a
      let (edges, up) := tower.head?.getD ([],[])
      let row := (execWalkUnit r 0 a.items [] 0 (a.items.length+1)).getD []
      let nextEdges := (tower[1]?.map Prod.fst).getD []
      let alls := [Gate.overlap,.two,.three,.outer].map fun g => csv wr (windows g edges up)
      IO.println (String.intercalate "|" ([
        nm,nr,toString tower.length,csv br row,csv sr up,
        toString (alternatingBool up),toString (joinedBool up),toString (allUnitsNotReversedBool a.items edges),
        csv br nextEdges,
        csv (fun (p : UnitEdge × Nat) => toString (r.confirmed 0 a.items (row.take p.2).reverse p.1.start p.1.stop p.1.kind)) row.zipIdx,
        csv (fun (p : UnitEdge × Nat) => toString (r.confirmed 1 up (nextEdges.take p.2).reverse p.1.start p.1.stop p.1.kind)) nextEdges.zipIdx] ++ alls))
#eval run
end UnitsAudit.Tags
