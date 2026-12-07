import Short
import Compare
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
def data := W.ds ++ [extended,loose false,loose true,Four.path,Short.W17.path,Short.W29.path]
def sides := [Dir.up, .down]
def vals := [none,some Rhythm.bottom,some .middle,some .top]
def faithfulB (d : Decomposition Nat) (v : StrengthJudge Nat) (c : Nat) (r : Option Rhythm) :
    Decidable (FaithfulAt d v c r) := by unfold FaithfulAt; infer_instance
def noB (d : Decomposition Nat) (v : StrengthJudge Nat) (c : Nat) :=
  let es := events d v c
  es.all fun a => es.all fun b => !(a.1 < b.1) || !(active d v b.1 a)
def obs (d : Decomposition Nat) (ks : List Nat) :=
  (d.origin,d.depth,d.marks,d.steps,d.ledger.centers,ks.map d.closingDir?,ks.map d.prices?)

def checks (p : RhythmPolicy) (d : Decomposition Nat) (v : StrengthJudge Nat) (c : Nat) : List Bool := Id.run do
  let n := d.steps.length
  let ks := List.range (n+2)
  let es := events d v c
  let total := events d v n
  let pt := fun k => firstPointAt d v .up k || firstPointAt d v .down k
  let oa := fun k => originActive d v k c
  let a := rhythmAnchor? p d v c
  let r := rhythmTimeline? p d v c
  let al := rhythmAnchor? .latestPoint d v c
  let aa := rhythmAnchor? .latestActive d v c
  let rl := rhythmTimeline? .latestPoint d v c
  let ra := rhythmTimeline? .latestActive d v c
  let u := constructionActive d v .up c
  let t := constructionActive d v .down c
  let no := noB d v c
  let faith := fun z => @decide _ (faithfulB d v c z)
  let rr := fun o => d.reorigin? o
  let allReset := fun (pred : Nat → Decomposition Nat → Bool) =>
    ks.all fun o => (rr o).all (pred o)
  return [
    ks.all (fun o => (rr o).isSome == decide (o ≤ n)),
    allReset (fun o e => e.origin == o && e.steps == d.steps && e.depth == d.depth && e.marks == d.marks &&
      e.ledger.centers == d.ledger.centers && ks.all (fun k => e.closingDir? k == d.closingDir? k &&
        e.prices? k == d.prices? k) && ks.all (fun b => ks.all fun k =>
        e.rule.rank e.depth e.steps e.marks b k == d.rule.rank d.depth d.steps d.marks b k)),
    allReset (fun _ e => (e.reorigin? c).map (Sweep.obs · ks) == (rr c).map (Sweep.obs · ks)),
    (rr d.origin).map (Sweep.obs · ks) == some (obs d ks),
    allReset (fun _ e => sides.all (fun s => firstPointAt e v s c == firstPointAt d v s c)),
    sides.all (fun s => firstPointAt d v s d.origin == firstPoint d v s d.origin),
    !(firstPointAt d v .up c && firstPointAt d v .down c),
    !pt c || decide (c ≤ n),
    a.all (fun o => decide (o ≤ c ∧ c ≤ n) && pt o),
    ks.all (fun o => (al == some o) == (decide (c ≤ n ∧ o ≤ c) && pt o &&
      ks.all (fun k => !decide (o < k ∧ k ≤ c) || !pt k))),
    ks.all (fun o => (aa == some o) == (decide (c ≤ n ∧ o ≤ c) &&
      ((oa o && ks.all (fun k => !decide (o < k ∧ k ≤ c) || !oa k)) ||
      ((ks.all (fun k => !(k ≤ c) || !oa k)) && al == some o)))),
    ks.all (fun o => !oa o || (o ≤ c && pt o)),
    a.isNone == (decide (n < c) || es.isEmpty),
    !pt c || a == some c,
    ks.all (fun b => !decide (b ≤ c) || (rhythmAnchor? .latestPoint d v b).all (fun o => al.all (fun q => decide (o ≤ q)))),
    allReset (fun _ e => rhythmAnchor? p e v c == a),
    allReset (fun _ e => rhythmTimeline? p e v c == r),
    a.all (fun o => (rr o).all (fun e => r == rhythmAt? e v c)),
    r.isSome == a.isSome,
    es.isEmpty || decide (n < c) || r.isSome,
    !firstPointAt d v .up c || r == some .bottom,
    !firstPointAt d v .down c || r == some .top,
    total.length != 1 || total.all (fun q => (rr q.1).all (fun e => r == rhythmAt? e v c)),
    judges.all (fun w => events d w c != es || r == rhythmTimeline? p d w c),
    decide (n < c+1) || a.isNone || a != rhythmAnchor? p d v (c+1) || r.all (fun x => (rhythmTimeline? p d v (c+1)).all (fun y => rhythmStep x y)),
    decide (n < c+1) || pt (c+1) || rl.all (fun x => (rhythmTimeline? .latestPoint d v (c+1)).all (fun y => rhythmStep x y)),
    r != some .bottom || u, r != some .top || t,
    (ra == some .middle) == (al.isSome && !u && !t),faith ra,
    (u && t) || vals.all (fun z => !faith z || z == ra),
    !no || !(u && t),!no || al == aa,!no || rl == ra,!no || faith rl]
def results := Id.run do
  let mut counts := Array.replicate 35 0
  let mut rows := 0
  let mut splits := []
  let mut collision := 0
  for (d,i) in data.zipIdx do
    for (v,jidx) in judges.zipIdx do
      for c in List.range (d.steps.length+2) do
        for p in [RhythmPolicy.latestPoint,.latestActive] do
          let obs := checks p d v c
          for (b,k) in obs.zipIdx do
            if !b then counts := counts.modify k (·+1)
          rows := rows+1
          let an := Chan.Defs.Signal.N.rhythmAnchor? (Compare.toN p) d v c
          let rn := Chan.Defs.Signal.N.rhythmTimeline? (Compare.toN p) d v c
          let pn := sides.all fun s => firstPointAt d v s c == Chan.Defs.Signal.N.firstPointAt d v s c
          let ks := List.range (d.steps.length+2)
          let dn := ((d.reorigin? c).map (Sweep.obs · ks)) == ((Chan.Defs.Signal.N.Decomposition.reorigin? d c).map (Sweep.obs · ks))
          if !(pn && dn) || rhythmAnchor? p d v c != an || rhythmTimeline? p d v c != rn then collision := collision+1
        let a := rhythmTimeline? .latestActive d v c
        let u := readP .unionLatest d v c
        let w := readP .unionOldCenter d v c
        if a != u || a != w || u != w then
          splits := (i,jidx,c,W.code a,W.code u,W.code w)::splits
  return (data.length,rows,counts.toList,collision,splits.reverse)
#eval results
end Sweep
