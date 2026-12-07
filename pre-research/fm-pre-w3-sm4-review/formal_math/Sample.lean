module
public import ChanTest.RhythmTimelineWitnesses

public import Policy
public import SealFixtures
open Chan.Defs.Signal Chan.Defs.Alt Chan.Proofs.RhythmBasics Chan.Proofs.RhythmTimelineBasics
open ChanTest.RhythmTimelineWitnesses ChanTest.RhythmWitnesses AuditPolicy
@[expose] public section
namespace Sweep
def loose (flag : Bool) : Decomposition Nat :=
  { sellDone with
    closingDir? := fun i => if flag && i % 2 == 1 then some .up else none
    closingAtBase := fun h => False.elim ((by decide : sellDone.depth ≠ 0) h) }
def varying : StrengthJudge Nat := fun d _ _ k => (d.prices? k).any fun p => decide (p.2 ≤ 25)
def judges : List (StrengthJudge Nat) := [j,fun _ _ _ _ => false,varying]
def data := W.ds ++ [extended,loose false,loose true,Four.path,W17.path,W29.path]
def sides := [Dir.up, .down]
def vals := [none,some Rhythm.bottom,some .middle,some .top]
def faithfulB (d : Decomposition Nat) (v : StrengthJudge Nat) (c : Nat) (r : Option Rhythm) :
    Decidable (FaithfulAt d v c r) := by unfold FaithfulAt; infer_instance
def noB (d : Decomposition Nat) (v : StrengthJudge Nat) (c : Nat) :=
  let es := events d v c
  es.all fun a => es.all fun b => !(a.1 < b.1) || !(active d v b.1 a)
def obs (d : Decomposition Nat) (ks : List Nat) :=
  (d.origin,d.depth,d.marks,d.steps,d.ledger.centers,ks.map d.closingDir?,ks.map d.prices?)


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
