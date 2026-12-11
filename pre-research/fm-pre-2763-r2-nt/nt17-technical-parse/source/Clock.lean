module
public import Market

@[expose] public section
namespace Technical.Clock
open Chan.Defs Chan.Defs.Base Chan.Defs.Alt Chan.Defs.Level ChanLab.Tower
open ChanLab.Signal.NT17Reversal (rule coarseDir)
def fromPens (ps : List (Pen ℚ)) : AltSeq ℚ :=
  let full := parseSegments .main ps 0
  let n := ((segmentTrace .main ps 0).takeWhile (·.endedBy.isSome)).length
  ⟨full.items.take n,full.alternating.prefix (List.take_prefix _ _)⟩

theorem fromPens_correct (q : List ℚ) : fromPens (pens q) = closed q := rfl
def row (ps : List (Pen ℚ)) : Nat × Option (List Nat) :=
  let b := fromPens ps
  (b.items.length,(confirmedCuts rule coarseDir b)[1]?)
def scan (lo hi : Nat) : IO Unit := do
  let mut prior : Option (List (Pen ℚ) × (Nat × Option (List Nat))) := none
  let q := quotes
  for i in [lo:hi] do
    let ps := pens (q.take (i+1))
    let r := match prior with
      | some (old, v) => if old = ps then v else row ps
      | none => row ps
    prior := some (ps,r)
    let cuts := String.intercalate "," ((r.2.getD []).map toString)
    IO.println s!"{i}\t{ps.length}\t{r.1}\t{cuts}"
end Technical.Clock
end

