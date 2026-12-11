import Layer
open TO43 R2.TopCase Chan.Exec Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Signal ChanLab.Signal
open ChanLab.Fin.FundPriceExit
namespace Orders
inductive Mode | net | firstStroke deriving Repr, DecidableEq
def direction (m : Mode) (s : Seg Int) := match m with
  | .net => s.priceDir? | .firstStroke => some s.dir
def triple (d : Decomposition Int) (i : Nat) (m : Mode) : Bool := Id.run do
  let some a := d.steps[i]? | return false
  let some b := d.steps[i+1]? | return false
  let some c := d.steps[i+2]? | return false
  return direction m a == some .up && direction m b == some .down && direction m c == some .up &&
    a.source.last == b.source.first && b.source.last == c.source.first &&
    a.exit == b.entry && b.exit == c.entry && c.range.hi ≤ a.range.hi
def signal (e : Entry) (d : Decomposition Int) (m : Mode) :=
  (d.depth == e.sig.level) && isThirdBuy d e.sig.cut &&
  (d.recent d.origin e.sig.cut).any (fun z => e.sig.key == X46.key z) &&
  (List.range d.steps.length).any (fun i => e.sig.cut ≤ i && triple d i m)
structure Authority where
  owner : String
  mode : Mode
def place (e : Entry) (a : Option Authority) (f : Frame) (d : Decomposition Int) : Option Match := do
  let p ← a
  guard (e.n < f.n ∧ p.owner = e.pos.name ∧ signal e d p.mode = true)
  return sale unitVenue e.pos.purchase.account 0 f.quote
theorem source {e : Entry} {p : Authority} {f : Frame} {d : Decomposition Int} {m : Match}
    (h : place e (some p) f d = some m) : e.n < f.n ∧ p.owner = e.pos.name ∧
    signal e d p.mode = true ∧ m = sale unitVenue e.pos.purchase.account 0 f.quote := by
  by_cases ok : e.n < f.n ∧ p.owner = e.pos.name ∧ signal e d p.mode = true
  · simp [place,ok,guard] at h
    exact ⟨ok.1,ok.2.1,ok.2.2,h.symm⟩
  · simp [place,ok,guard] at h

def atSrc (d : Decomposition Int) (src : Nat) :=
  ((List.range d.steps.length).filter (fun i => (d.steps[i]?).any (fun s => s.source.last+1==src))).map
    (fun i => (i+1,Readout.formals d (i+1)))
def read (e : Entry) (n : Nat) : IO Unit := do
  let h := tape.take n
  let some b := h.getLast? | throw (IO.userError "missing quote")
  let f := Policies.baseOf (Engine.run h)
  let some d := Readout.atBase f 1 | throw (IO.userError "missing 1")
  let some l := Readout.atBase f 0 | throw (IO.userError "missing 0")
  let frame : Frame := ⟨n,b,summarize d⟩
  IO.println s!"N={n} quote={frame.quote.px} depth={frame.quote.depth} | point at source 1855: sub={atSrc l 1855} op={atSrc d 1855}"
  for mode in [Mode.net,.firstStroke] do
    let m := place e (some ⟨e.pos.name,mode⟩) frame d
    unless (place e none frame d).isNone && (place e (some ⟨"乙",mode⟩) frame d).isNone do throw (IO.userError "wrong permit")
    match m with
    | none => IO.println s!"  {repr mode}: no order"
    | some v =>
      unless v.qty==1 && v.account.shares==0 && v.account.fees==0 && v.account.received==frame.quote.px &&
        v.account.cash==e.pos.purchase.account.cash+v.account.received do throw (IO.userError "not filled")
      IO.println s!"  {repr mode}: sold={v.qty} received={v.account.received} cash={v.account.cash} realized={v.account.received-e.pos.purchase.account.bought}"
end Orders
def main (args : List String) : IO Unit := do
  let some e := Policies.entryAt tape 1196 | throw (IO.userError "missing original buy")
  unless (e.sig.level,e.sig.cut,e.pos.purchase.qty,e.pos.purchase.account.bought,e.pos.purchase.account.cash) == (1,5,1,22152,37848) do throw (IO.userError "buy")
  for a in args do
    let some n := a.toNat? | throw (IO.userError "prefix")
    Orders.read e n
