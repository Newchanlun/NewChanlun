import ChanExplore.SplitNineLaws
open Chan.Defs Chan.Defs.Alt Chan.Defs.Level Chan.Defs.Center
open ChanExplore.Nine ChanExplore.NineK6 ChanExplore.Regroup ChanExplore.SplitNine
namespace Audit
abbrev X := List (Seg Nat)
-- A fact is a confirmed winning block together with its exact reverse history and score.
abbrev Fact := List Nat × Nat × Nat × Nat
structure Row where
  marks : List Nat := [0]
  facts : List Fact := []
  legal : Nat := 0
  lostSeed : Nat := 0
  notThird : Nat := 0
  ties : Nat := 0
  deriving Inhabited

def walk (r : BlockRule.{0}) (inspect : Bool) (k : Nat) (xs : X) : Row := Id.run do
  let mut past := []
  let mut i := 0
  let mut o : Row := {}
  for _ in [:xs.length+1] do
    -- MinThree of both rules makes the two remaining positions (or fewer) vacuous.
    if i+3 > xs.length then break
    let es := r.ends k xs past i
    if es.isEmpty then break
    let best := es.foldl (fun a e => max a e.2) 0
    let ws := es.filter (fun e => e.2 == best)
    if ws.length != 1 then return { o with ties := 1 }
    let j := ws[0]!.1
    if inspect then
      for (t,_) in es do
        let bad := !hasSeedIn xs i t
        let third := if !bad then false else
          match evalSplitNineState xs past i with
          | .last e => e == t
          | _ => false
        o := { o with legal := o.legal+1, lostSeed := o.lostSeed+bad.toNat,
                      notThird := o.notThird+(bad && !third).toNat }
      if r.confirmed k xs past i j then
        o := { o with facts := (past,i,j,best)::o.facts }
    past := i::past
    i := j
  return {o with marks := (i::past).reverse}

structure Tower where
  rows : List (List Nat) := []
  seed1 : Bool := false
  bottom : Row := {}
  ties : Nat := 0
  deriving Inhabited

def tower (r : BlockRule.{0}) (inspect : Bool) (xs : X) : Tower := Id.run do
  let mut stg : Stage Nat := ⟨xs,List.range (xs.length+1)⟩
  let mut acc : Tower := {}
  for k in [:xs.length+1] do
    let w := walk r (inspect && k == 0) k stg.items
    acc := { acc with ties := acc.ties + w.ties }
    if k == 0 then acc := { acc with bottom := w }
    if w.marks.length < 2 then break
    let row := w.marks.map (fun j => stg.raw[j]!)
    let some (_,up) := stg.ascend .firstSegment row | return {acc with ties := acc.ties+1}
    acc := { acc with rows := acc.rows ++ [row] }
    if k == 0 then acc := { acc with seed1 := hasSeedIn up.items 0 up.items.length }
    stg := up
  return acc

-- Return comparisons, fixed-context failure, and loss from the newly computed canonical row.
def priorTest (xs : X) (old now : List Fact) : Nat × Nat × Nat := Id.run do
  let mut fail := 0
  let mut dropped := 0
  for (past,i,j,sc) in old do
    if !now.contains (past,i,j,sc) then
      dropped := dropped+1
      let r := splitNineRule
      if r.rank 0 xs past i j != some sc || !r.preferred 0 xs past i j ||
         !r.confirmed 0 xs past i j then fail := fail+1
  return (old.length,fail,dropped)

def counters (xs : X) (c s : Tower) (p : Nat × Nat × Nat) : Array Nat := Id.run do
  let lc := c.rows[0]?.getD []
  let ls := s.rows[0]?.getD []
  let hc := c.rows[1]?
  let hs := s.rows[1]?
  let extra := s.seed1 && !c.seed1
  return #[1,(c.rows.length == 0).toNat,(c.rows.length == 1).toNat,(c.rows.length ≥ 2 : Bool).toNat,
             (s.rows.length == 0).toNat,(s.rows.length == 1).toNat,(s.rows.length ≥ 2 : Bool).toNat,
             c.seed1.toNat,s.seed1.toNat,extra.toNat,(c.seed1 && !s.seed1).toNat,
             (extra && s.bottom.lostSeed > 0).toNat,
             (collapseNineSplits xs ls != lc).toNat,(expandNineSplits xs lc != ls).toNat,
             hc.isSome.toNat,hs.isSome.toNat,(hc != hs).toNat,
             s.bottom.legal,s.bottom.lostSeed,s.bottom.notThird,
             p.1,p.2.1,p.2.2,c.ties+s.ties]

def dfs (v stop : Nat) (ps : List Nat) (dir : Bool) (n : Nat)
    (old : List Fact) (out : Array (Array Nat)) : Nat → Array (Array Nat)
  | 0 => out
  | fuel+1 => Id.run do
    let xs := segsOfPrices ps.reverse
    let s := tower splitNineRule true xs
    let mut result := out
    if n ≥ 9 then
      let c := tower carryDef false xs
      let p := priorTest xs old s.bottom.facts
      let row := counters xs c s p
      result := result.modify n (fun a => a.zipWith (·+·) row)
    if n < stop then
      let old' := old ++ s.bottom.facts
      for x in [:v+1] do
        if (dir && x < ps.head!) || (!dir && x > ps.head!) then
          result := dfs v stop (x::ps) (!dir) (n+1) old' result fuel
    return result

def run : IO Unit := do
  let arg (k : String) (d : Nat) : IO Nat := do return (← IO.getEnv k).bind String.toNat? |>.getD d
  let v ← arg "V" 4
  let stop ← arg "STOP" 9
  let a ← arg "A" 0
  let b ← arg "B" 1
  let d ← arg "D" 0
  if !(a < b && d < b || a > b && d > b) then throw (IO.userError "not a zigzag")
  let t ← IO.monoMsNow
  -- At 0 or 1 segments MinThree rules out all prefix facts.
  let out := dfs v stop [d,b,a] (b < d) 2 [] (Array.replicate (stop+1) (Array.replicate 24 0)) stop
  for n in [9:stop+1] do IO.println s!"ROW {v} {a} {b} {d} {n} {out[n]!}"
  IO.println s!"MS { (← IO.monoMsNow)-t }"
end Audit
