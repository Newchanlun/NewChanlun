import Policy
import SealFixtures
open Chan.Defs.Signal Chan.Defs.Alt Chan.Proofs.RhythmBasics Chan.Proofs.RhythmTimelineBasics
open ChanTest.RhythmTimelineWitnesses ChanTest.RhythmWitnesses AuditPolicy
namespace Sweep
def loose (flag : Bool) : Decomposition Nat :=
  { sellDone with
    closingDir? := fun i => if flag && i % 2 == 1 then some .up else none
    closingAtBase := fun h => False.elim ((by decide : sellDone.depth ≠ 0) h) }
def varying : StrengthJudge Nat := fun d _ _ k => (d.prices? k).any fun p => decide (p.2 ≤ 25)
def judges : List (StrengthJudge Nat) := [j,fun _ _ _ _ => false,varying]
def data := W.ds ++ [extended,loose false,loose true]
def sides := [Dir.up, .down]
def vals := [none,some Rhythm.bottom,some .middle,some .top]
def faithfulB (d : Decomposition Nat) (v : StrengthJudge Nat) (c : Nat) (r : Option Rhythm) :
    Decidable (FaithfulAt d v c r) := by unfold FaithfulAt; infer_instance
def noB (d : Decomposition Nat) (v : StrengthJudge Nat) (c : Nat) :=
  let es := events d v c
  es.all fun a => es.all fun b => !(a.1 < b.1) || !(active d v b.1 a)
def obs (d : Decomposition Nat) (ks : List Nat) :=
  (d.origin,d.depth,d.marks,d.steps,d.ledger.centers,ks.map d.closingDir?,ks.map d.prices?)
def checks (d : Decomposition Nat) (v : StrengthJudge Nat) (c : Nat) : List Bool := Id.run do
  let n := d.steps.length
  let ks := List.range (n+2)
  let es := events d v c
  let total := events d v n
  let hit := fun k => firstPointAt d v .up k || firstPointAt d v .down k
  let a := rhythmAnchor? d v c
  let r := rhythmTimeline? d v c
  let u := constructionActive d v .up c
  let t := constructionActive d v .down c
  let no := noB d v c
  let faith := fun r => @decide _ (faithfulB d v c r)
  let rr := fun o => d.reorigin? o
  let allReset := fun (pred : Nat → Decomposition Nat → Bool) =>
    ks.all fun o => (rr o).all (pred o)
  return [
    ks.all (fun o => (rr o).isSome == decide (o ≤ n)),
    allReset (fun o e => e.origin == o && e.steps == d.steps && e.depth == d.depth && e.marks == d.marks &&
      e.ledger.centers == d.ledger.centers && ks.all (fun k => e.closingDir? k == d.closingDir? k)),
    allReset (fun _ e => (e.reorigin? c).map (obs · ks) == (rr c).map (obs · ks)),
    (rr d.origin).map (obs · ks) == some (obs d ks),
    allReset (fun _ e => sides.all (fun s => firstPointAt e v s c == firstPointAt d v s c)),
    sides.all (fun s => firstPointAt d v s d.origin == firstPoint d v s d.origin),
    !(firstPointAt d v .up c && firstPointAt d v .down c),
    !hit c || decide (c ≤ n),
    ks.all (fun o => (a == some o) == (decide (c ≤ n ∧ o ≤ c) && hit o &&
      ks.all (fun k => !decide (o < k ∧ k ≤ c) || !(hit k)))),
    a.isNone == (decide (n < c) || es.isEmpty),
    !hit c || a == some c,
    ks.all (fun b => !decide (b ≤ c) || (rhythmAnchor? d v b).all (fun o => a.all (fun p => decide (o ≤ p)))),
    allReset (fun _ e => rhythmAnchor? e v c == a),
    allReset (fun _ e => rhythmTimeline? e v c == r),
    a.all (fun o => (rr o).all (fun e => r == rhythmAt? e v c)),
    r.isSome == a.isSome,
    es.isEmpty || decide (n < c) || r.isSome,
    !firstPointAt d v .up c || r == some .bottom,
    !firstPointAt d v .down c || r == some .top,
    total.length != 1 || total.all (fun p => (rr p.1).all (fun e => r == rhythmAt? e v c)),
    judges.all (fun w => events d w c != es || r == rhythmTimeline? d w c),
    decide (n < c+1) || hit (c+1) || r.all (fun x => (rhythmTimeline? d v (c+1)).all (fun y => rhythmStep x y)),
    r != some .bottom || u,
    r != some .top || t,
    !no || !(u && t),
    !no || faith r,
    !no || vals.all (fun z => !faith z || z == r)]
def results (d : Decomposition Nat) :=
  let rows := judges.flatMap fun v => (List.range (d.steps.length+2)).map (checks d v)
  (List.range 27).map fun i => rows.all (fun row => row[i]?.getD false)
def summary := Id.run do
  let res := data.map results
  return (res.length, (List.range 27).map fun i => res.countP (fun row => row[i]?.getD false))
#eval summary
#eval data.map (fun d => (d.steps.length,(events d varying d.steps.length).length))
end Sweep
