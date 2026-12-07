import Search
open Chan.Defs.Alt Chan.Defs.Signal ChanTest.RhythmWitnesses AuditPolicy Sweep
namespace PC
def checks (po : Option Pol) (d : Decomposition Nat) (v : StrengthJudge Nat) (c : Nat) :=
  let rd := fun (d : Decomposition Nat) (v : StrengthJudge Nat) c => match po with
    | none => rhythmTimeline? d v c | some p => readP p d v c
  let es := events d v c
  let r := rd d v c
  let a := match po with
    | none => rhythmAnchor? d v c
    | some p => (choose p d v c).map Prod.fst
  let u := Chan.Proofs.RhythmTimelineBasics.constructionActive d v .up c
  let t := Chan.Proofs.RhythmTimelineBasics.constructionActive d v .down c
  let n := d.steps.length
  let allpts := events d v n
  [(!firstPointAt d v .up c || r == some .bottom) && (!firstPointAt d v .down c || r == some .top),
   (r != some .bottom || u) && (r != some .top || t),
   r != some .middle || !(u || t),
   (!u || t || r == some .bottom) && (!t || u || r == some .top),
   !noB d v c || r == rhythmTimeline? d v c,
   (List.range (n+1)).all (fun o => (d.reorigin? o).all (fun e => rd e v c == r)),
   a.all (fun o => (d.reorigin? o).any (fun e => rhythmAt? e v c == r)),
   judges.all (fun w => events d w c != es || r == rd d w c),
   es.isEmpty || decide (n < c) || r.isSome,
   allpts.length != 1 || allpts.all (fun p => (d.reorigin? p.1).all (fun e => rhythmAt? e v c == r))]
def sums (po : Option Pol) := Id.run do
  let rows := data.flatMap fun d => judges.flatMap fun v =>
    (List.range (d.steps.length+2)).map (checks po d v)
  return (rows.length, (List.range 10).map fun i => rows.countP (fun a => !(a[i]?.getD false)))
#eval [none,some .earliest,some .unionLatest,some .unionOldCenter].map sums
end PC
