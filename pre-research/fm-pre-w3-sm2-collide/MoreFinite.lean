import Fixtures
open W ChanTest.RhythmWitnesses
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

def allPairs := [(0,0),(0,1),(0,3),(1,1),(1,2),(1,3),(2,1),(2,2),(2,3),(3,1),(3,2),(3,3)]
def adjacent (j : Chan.Defs.Signal.StrengthJudge Nat) := ds.flatMap fun d => let rs := rows d j; rs.zip rs.tail
def exactSet (xs ys : List (Nat × Nat)) := xs.all ys.contains && ys.all xs.contains
example : exactSet allPairs (adjacent j) = true ∧
    exactSet [(0,0)] (adjacent fun _ _ _ _ => false) = true := by decide +kernel
def crossCount (a b : Nat) := ds.countP fun d =>
  let s := stats d j
  s[a]?.getD false && s[b]?.getD false
example : [crossCount 1 3,crossCount 2 3,crossCount 1 4,crossCount 2 4] = [4,4,4,4] := by decide +kernel
