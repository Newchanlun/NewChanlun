module
public import SealAux
public import ChanTest.RhythmTimelineWitnesses
@[expose] public section
namespace AuditPolicy
open Chan.Defs.Signal Chan.Defs.Alt Chan.Proofs.RhythmTimelineBasics
variable {P : Type _} [LinearOrder P]
def events (d : Decomposition P) (v : StrengthJudge P) (c : Nat) : List (Nat × Dir) :=
  (List.range (c+1)).flatMap fun k =>
    [Dir.up,.down].filterMap fun s => if firstPointAt d v s k then some (k,s) else none
def active (d : Decomposition P) (v : StrengthJudge P) (c : Nat) (p : Nat × Dir) :=
  (d.reorigin? p.1).any fun e => inConstruction e v p.2 c
def fixed (d : Decomposition P) (v : StrengthJudge P) (c : Nat) (p : Nat × Dir) :=
  (d.reorigin? p.1).bind fun e => rhythmAt? e v c
inductive Pol where | earliest | unionLatest | unionOldCenter
  deriving DecidableEq
def choose (pol : Pol) (d : Decomposition P) (v : StrengthJudge P) (c : Nat) : Option (Nat × Dir) := do
  if d.steps.length < c then none else
    let es := events d v c
    let last ← es.getLast?
    let live := es.filter (active d v c)
    match pol with
    | .earliest => return live.head?.getD last
    | .unionLatest | .unionOldCenter =>
      let buy := live.any (fun p => p.2 == .up)
      let sell := live.any (fun p => p.2 == .down)
      let pref := if buy && sell then
          if pol == .unionOldCenter && last.1 != c then
            (live.reverse.find? (fun p => (d.recent p.1 c).isSome)).getD last
          else last
        else last
      let side := if buy && !sell then Dir.up else if sell && !buy then Dir.down else pref.2
      return (live.reverse.find? (fun p => p.2 == side)).getD last
def readP (pol : Pol) (d : Decomposition P) (v : StrengthJudge P) (c : Nat) :=
  (choose pol d v c).bind (fixed d v c)

open ChanTest.RhythmTimelineWitnesses ChanTest.RhythmWitnesses
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
theorem split19 : readP .earliest extended j 19 = some .bottom ∧
    readP .unionLatest extended j 19 = some .top ∧ readP .unionOldCenter extended j 19 = some .top := by decide +kernel
theorem split20 : readP .unionLatest extended j 20 = some .top ∧
    readP .unionOldCenter extended j 20 = some .bottom := by decide +kernel
theorem split24 : readP .earliest extended j 24 = some .bottom ∧
    readP .unionLatest extended j 24 = some .bottom ∧ readP .unionOldCenter extended j 24 = some .bottom ∧
    constructionActive extended j .up 24 = true ∧ constructionActive extended j .down 24 = false ∧
    rhythmTimeline? extended j 24 = some .middle := by decide +kernel
theorem outOfRange : firstPointAt extended j .up 8 = true ∧
    constructionActive extended j .up 25 = false ∧ constructionActive extended j .down 25 = false ∧
    rhythmAnchor? extended j 25 = none := by decide +kernel
end AuditPolicy
