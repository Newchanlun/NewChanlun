import Layer
import Chan.Defs.Dynamics.Divergence
import Lean.Data.Json
open TO43 R2.TopCase Chan.Exec Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal ChanLab.Signal
open Chan.Defs.Dynamics Chan.Defs.Dynamics.DivGeometry
namespace WindowProbe
def mkSeg (xs : List Int) : Option (Seg ℚ) :=
  match xs with
  | [a,b,lo,hi,p,q,dir,cl] =>
    let a' : ℚ := a
    let b' : ℚ := b
    let lo' : ℚ := lo
    let hi' : ℚ := hi
    if h : lo' ≤ a' ∧ a' ≤ hi' ∧ lo' ≤ b' ∧ b' ≤ hi' ∧ 0 ≤ p ∧ p.toNat ≤ q.toNat ∧ 0 ≤ q ∧ (dir=1 ∨ dir= -1) ∧ cl=dir then
      some ⟨if dir=1 then .up else .down,⟨lo',hi',le_trans h.1 h.2.1⟩,⟨p.toNat,q.toNat,h.2.2.2.2.2.1⟩,
        a',b',⟨h.1,h.2.1⟩,⟨h.2.2.1,h.2.2.2.1⟩⟩
    else none
  | _ => none
def mkFrame (d : Decomposition ℚ) (h : List ℚ) (j : Nat) : Option (DivFrame d.rule d.depth h) :=
  if ho : ∀ i : Fin d.steps.length, let s := d.steps[i.val]
        s.source.last < h.length ∧ bounds? h s.source = some (s.range.lo,s.range.hi) ∧
        h[s.source.first]? = some (d.ledger.price i).entry ∧ h[s.source.last]? = some (d.ledger.price i).exit then
    if hc : d.steps.Pairwise (fun a b => a.source.last ≤ b.source.first) then
      match he : d.steps.getLast? with
      | none => none
      | some s =>
        if hb : j < h.length ∧ (s.source.last = j ∨ s.source.last+1 = j) then
          some ⟨d,rfl,rfl,ho,hc,some j,by intro k hk; cases hk; simpa only [he] using hb⟩
        else none
    else none
  else none

structure Case where
  steps : List (List Int)
  marks : List Nat
  centers : List (List Nat)
  ns : List Nat
  deriving Lean.FromJson

def runCase (c : Case) : IO Unit := do
  let some xs := c.steps.mapM mkSeg | throw (IO.userError "invalid source segment")
  let some d := decompAtDepth0? .maxExt rC 0 xs | throw (IO.userError "rationals not certified")
  unless d.marks==c.marks && d.steps==xs && d.ledger.centers.map (fun z=>[z.start,z.stop])==c.centers do
    throw (IO.userError "different rational geometry")
  let some since := d.marks[7]? | throw (IO.userError "no D")
  let some tail := d.steps.getLast? | throw (IO.userError "empty")
  for n in c.ns do
    let h := (tape.take n).map fun b => (b.lo:ℚ)
    for j in [tail.source.last,tail.source.last+1] do
      if j≥n then continue
      let some f := mkFrame d h j | throw (IO.userError s!"no valid DivFrame n={n} open={j}")
      let zs := sameScope d since n
      let trend := trendWindow? f since .up
      let (a,b) := consolWindowPair f since .up
      let mut k := 0
      for w in [trend,a,b] do
        if let some x := w then
          let extreme := MakesNewExtreme h .up x.earlier x.later
          IO.println s!"window n={n} since={since} open={j} branch={k} a={x.earlier.first}:{x.earlier.last} c={x.later.first}:{x.later.last} bounds={bounds? h x.earlier}/{bounds? h x.later} extreme={extreme}"
          if extreme then throw (IO.userError "one window does need a force reading")
        k := k+1
      IO.println s!"checked {n} {since} {j} {zs.length}"
def run (file : String) : IO Unit := do
  for line in (← IO.FS.readFile file).splitOn "\n" do
    unless line.isEmpty do
      let data ← IO.ofExcept (Lean.Json.parse line)
      let c : Case ← IO.ofExcept (Lean.fromJson? data)
      runCase c
end WindowProbe
def main (args : List String) : IO Unit := do
  let [f] := args | throw (IO.userError "window-input.jsonl")
  WindowProbe.run f
