from pathlib import Path
O=Path('../fm-pre-w3-sm3-review/formal_math'); D=Path('formal_math')
s=(O/'Sweep.lean').read_text().replace('import Short','import ChanTest.RhythmTimelineWitnesses').replace('Short.W','W')
a,b=s.split('def checks')
a=a.replace('import Compare','').replace('import Policy','public import Policy').replace('namespace Sweep','@[expose] public section\nnamespace Sweep')
a='module\n'+a.replace('import ChanTest.RhythmTimelineWitnesses','public import ChanTest.RhythmTimelineWitnesses').replace('import SealFixtures','public import SealFixtures')
a+="""
abbrev F := Decomposition Nat → StrengthJudge Nat → Nat → Option Nat
def oracle (pol : Pol) : F := fun d w c => (choose pol d w c).map Prod.fst
def constF (o : Nat) : F := fun _ _ _ => some o
def readOrigin : F := fun d _ _ => if d.origin == 0 then some 8 else some 16
def readJudge : F := fun d w _ => if d.ledger.centers.any (fun z => w d z 0 0) then some 8 else some 16
def oscillate : F := fun _ _ c => some (if c % 2 == 0 then 8 else 16)
def fs : List F := [fun _ _ _ => none, constF 0,constF 1,constF 8,constF 16,constF 19,
    constF 24,constF 1000,readOrigin,readJudge,oscillate,oracle .unionLatest,oracle .unionOldCenter]
def policies : List (RhythmPolicy Nat) := .latestPoint :: fs.map RhythmPolicy.active
def agreeUV (d : Decomposition Nat) (w : StrengthJudge Nat) (c : Nat) := [Pol.unionLatest,.unionOldCenter].all fun q =>
  rhythmAnchor? (.active (oracle q)) d w c == (choose q d w c).map Prod.fst &&
  rhythmTimeline? (.active (oracle q)) d w c == readP q d w c
def represent (z : Option Rhythm) : F := fun d w c =>
  (List.range (c+1)).find? fun k => (d.reorigin? k).any fun e =>
    match z with
    | some .bottom => inConstruction e w .up c
    | some .top => inConstruction e w .down c
    | _ => false
end Sweep
"""
(D/'Sample.lean').write_text(a)
b='def checks'+b
b=b.replace('(p : RhythmPolicy)', '(p : RhythmPolicy Nat)').replace('  return [','''  let f : F := match p with | .latestPoint => fun _ _ _ => none | .active f => f
  let ac := rhythmAnchor? (.active f) d v c
  let rc := rhythmTimeline? (.active f) d v c
  let geom := fun (g : Decomposition Nat) => d.steps == g.steps && d.ledger.centers == g.ledger.centers &&
    d.depth == g.depth && ks.all fun i => d.prices? i == g.prices? i
  let congrB := fun (pol : RhythmPolicy Nat) => data.all fun g => !geom g || judges.all fun z =>
    events g z c != es || rhythmTimeline? pol g z c == rhythmTimeline? pol d v c
  return [''')
b=b.replace('    a.isNone ==','''    !(ks.any oa) || ac.all oa,
    pt c || decide (n < c) || (rr 0).all (fun e => (f e v c).all fun o => !(o ≤ c && oa o) || ac == some o),
    a.isNone ==''')
b=b.replace('judges.all (fun w => events d w c != es || r == rhythmTimeline? p d w c)','congrB .latestPoint, congrB .latestActive')
b=b.replace('(ra == some .middle)','(rc == some .middle)').replace(',faith ra,',',faith rc,\n    !(u && t) || rc == some .bottom || rc == some .top,\n    !(u && t) || vals.all faith,')
b=b.replace('z == ra),','''z == rc),
    vals.all (fun z => !faith z || (firstPointAt d v .up c && z != some .bottom) ||
      (firstPointAt d v .down c && z != some .top) || (u && t && z != some .bottom && z != some .top) ||
      rhythmTimeline? (.active (represent z)) d v c == z),''')
b=b.replace('!no || al == aa,!no || rl == ra','!no || al == ac,!no || rl == rc')
b=b.replace('Array.replicate 35','Array.replicate 41').replace('for p in [RhythmPolicy.latestPoint,.latestActive]','for p in policies')
b=b.replace('        let a := rhythmTimeline?', '''        if !agreeUV d v c then splits := (i,jidx,c,99,99,99)::splits
        let a := rhythmTimeline?''')
(D/'Sweep.lean').write_text('import Sample\nimport Compare\nopen Chan.Defs.Signal Chan.Defs.Alt Chan.Proofs.RhythmBasics Chan.Proofs.RhythmTimelineBasics\nopen ChanTest.RhythmTimelineWitnesses ChanTest.RhythmWitnesses AuditPolicy\nnamespace Sweep\n'+b)

