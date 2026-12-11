import Bounds
open TO43 R2.TopCase Chan.Exec Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal ChanLab.Signal
namespace Readout
def atBase (base : AltSeq Int) (k : Nat) :=
  (tryTower rC (cfg rC).dir base (execTower rC (cfg rC).dir base)).bind
    (fun t => Decomposition.ofTowerStage? t k (certifyStage .maxExt rC k 0))
theorem raw (xs : H) (k : Nat) : atBase (Policies.baseOf (Engine.run xs)) k =
    execDecomposition? (cfg rC) xs k (certifyStage .maxExt rC k 0) := by
  unfold atBase Policies.baseOf execDecomposition? execLevelTower?
  dsimp only [Machine.eval,execMachine,cfg]
  rfl
def dirCode : Option Dir → Int
| some .up => 1 | some .down => -1 | none => 0
def formals (d : Decomposition Int) (c : Nat) : List Nat :=
  [Policies.test1 d ampStrengthInt c,Policies.test2 d ampStrengthInt c,isThirdSell d c,
   Policies.test1 d Policies.anyForce c,Policies.test2 d Policies.anyForce c,
   (List.range (d.steps.length+1)).any (fun o => (withOrigin? d o).any (fun v => isThirdSell v c))].map Bool.toNat
def pack (d : Decomposition Int) : List (List Int) :=
  d.steps.zipIdx |>.map fun (s,i) => [s.entry,s.exit,s.range.lo,s.range.hi,s.source.first,s.source.last,
    dirCode (some s.dir),dirCode (d.closingDir? i)]
def blocks (d : Decomposition Int) : List (List Nat) := d.ledger.completed.map fun b =>
  [b.first,b.stop,b.centers.length,match classifyTrend b with | some .consolidation => 1 | some .uptrend => 2 | some .downtrend => 3 | none => 0]
def inspect (b : AltSeq Int) : Option String :=
  match atBase b 0, atBase b 1 with
  | some l, some u => Id.run do
    let ks := List.range (u.steps.length+1)
    unless (l.marks.length == ks.length && u.steps.zipIdx.all (fun (s,i) =>
    ((l.steps[l.marks[i]?.getD l.steps.length]?).any (fun a => a.source.first == s.source.first)) &&
    ((l.steps[(l.marks[i+1]?.getD 0)-1]?).any (fun a => a.source.last == s.source.last)))) do return none
    let zs := l.ledger.centers.map (fun z => [z.start,z.stop])
    return some s!"{pack u}|{l.marks}|{blocks l}|{zs}|{ks.map (fun i => formals l (l.marks[i]?.getD 0))}|{ks.map (formals u)}|{u.marks}|{u.ledger.centers.map (fun z => [z.start,z.stop])}|{pack l}"
  | _, _ => none
def scan (lo hi : Nat) : IO Unit := do
  let mut st := Engine.run (tape.take (lo-1))
  let mut prev : Option (AltSeq Int) := none
  for (bar,i) in ((tape.drop (lo-1)).take (hi-lo+1)).zipIdx do
    st := Engine.step st bar
    let b := Policies.baseOf st
    let same := prev.any (fun p => p.items == b.items)
    if same then IO.println s!"{lo+i}|{bar.lo}|="
    else
      let some row := inspect b | throw (IO.userError s!"unaligned or missing level at {lo+i}")
      IO.println s!"{lo+i}|{bar.lo}|{row}"
      prev := some b
end Readout
