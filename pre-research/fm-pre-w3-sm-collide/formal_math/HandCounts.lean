import Hands
namespace HandCounts
open Chan.Defs.Signal Chan.Defs.Alt HandCases
structure Stats where
  towers : Nat := 0
  stages : Nat := 0
  rejected : Nat := 0
  origins : Nat := 0
  positive : Nat := 0
  buy : Nat := 0
  sell : Nat := 0
  falseJudge : Nat := 0
  reads : Nat := 0
  diff : Nat := 0
  deriving Repr, Inhabited

def inspect {P : Type} [LinearOrder P] (d : Decomposition P) (s : Stats) : Stats := Id.run do
  let mut stat := { s with stages := s.stages+1 }
  for o in (List.range (d.steps.length+1)).attach do
    have bound : o.val ≤ d.steps.length := by have := List.mem_range.mp o.property; omega
    let dec := {d with ledger := {d.ledger with origin := o.val, originBounded := bound}}
    stat := {stat with origins := stat.origins+1}
    let mut pos := false
    for b in [false,true] do
      let j : StrengthJudge P := fun _ _ _ _ => b
      let u := firstPoint dec j .up o.val
      let v := firstPoint dec j .down o.val
      pos := pos || u || v
      stat := {stat with
        buy := stat.buy + u.toNat
        sell := stat.sell + v.toNat
        falseJudge := stat.falseJudge + ((!b && (u || v)).toNat)}
      for k in [:d.steps.length+2] do
        let bad := ((F.rhythmAt? dec j k).map Collision.rhF != N.rhythmAt? dec j k) ||
          [Dir.up,.down].any fun side =>
            ((F.constructionOutcome? dec j side k).map Collision.outF != N.constructionOutcome? dec j side k) ||
            (F.inConstruction dec j side k != N.inConstruction dec j side k)
        stat := {stat with reads := stat.reads+1, diff := stat.diff+bad.toNat}
    stat := {stat with positive := stat.positive + pos.toNat}
  return stat

end HandCounts
def main : IO Unit := do
  let ds := [HandCases.buyFail, HandCases.buyDone, HandCases.sellFail, HandCases.sellDone]
  let stats := ds.foldl (fun s d => HandCounts.inspect d s) {}
  IO.println s!"人工四例 {repr stats}"
